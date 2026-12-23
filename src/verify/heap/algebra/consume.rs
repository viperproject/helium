//! Consuming a single location: the ladder that decides which holders a demand is
//! taken from (the chunk on ground, the chunks the pc makes alias, every chunk that
//! may alias, the chunk sets). The take itself is [`Shares::take`].
//!
//! A consume is handed an address and an amount, never a value: it hands back the
//! value of what it took, resolved from the holders it took from (see
//! `view::Shares::value`). Reading a value before the consume — off whichever
//! chunk happens to match on ground — took it from a chunk that may hold nothing
//! on this path, and binding it to the holders equated a stale value with the
//! location's (`failing/value_from_chunk_without_permission/`).

use super::*;
use crate::verify::egraph::Id;
use crate::verify::{
    context::{Effort, VerifyContext},
    error::VerifyError,
    heap::interface::Value,
    heap::view::Shares,
    heap::{Chunk, ChunkPerm, Heap, LocationKind, Shape},
};
use crate::vmir::Polarity;

/// The value of a consume that took nothing: it states nothing.
fn nothing_taken(ctx: &mut VerifyContext<'_>, kind: &LocationKind) -> Value {
    Value::plain(ctx.fresh_symbolic_value(kind.value.clone()))
}

/// What kind of permission a consume demands, which selects the rule
/// ([`debit_wildcard`] vs [`prove_sufficient`]).
///
/// Carried from the permission's **provenance** rather than recognised in the
/// e-graph: `ChunkPerm::Leaf`'s `wild` flag records that a leaf came from a
/// `wildcard`, set where the permission was evaluated (`eval_perm_structural`,
/// `build_perm`) from the IR's own `PermVal::Wildcard`. Asking the e-graph instead
/// means asking about an **e-class**, which
/// congruence can put other nodes into -- the same lesson the produce side learned
/// when positivity had to be read off operand trees rather than off the fused leaf.
///
/// The produce side ([`perm_add`]) goes by the same flag.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::verify::heap) enum Demand {
    /// A fixed amount: prove `held >= needed`.
    Concrete,
    /// Mentions a `wildcard`, bare or under gating/scaling: prove `0 < held` and
    /// hand back a fresh smaller share.
    Wildcard,
}

/// Take `needed` at `addr` (of kind `kind`) from the single chunks of `h1`: the
/// heap after, and the value of what was taken.
///
/// The body is a **ladder, cheapest rung first**:
///
/// 1. `find_chunk_consolidated` — ground e-class match on the address, and once more
///    after a full saturation.
/// 2. **no chunk**: a zero demand takes nothing (a conditional footprint slot whose
///    guard is false); any other goes to the summarized fallbacks.
/// 3. **wildcard** demand — [`debit_wildcard`], a different rule entirely (hold
///    *some* share rather than `held ≥ needed`).
/// 4. **the chunk alone** — [`Shares::exact`], the hot path.
/// 5. **not enough** — [`heap_subtract_summarized_fallbacks`]: pc-implied aliasing,
///    then the whole-group Σ-ite summary.
///
/// Every rung that takes goes through [`Shares::take`]; the rungs only differ in
/// which holders they take from.
///
/// The saturation in rung 1 is there for the address of a `&mut` reborrow passed to a
/// call: it meets the held chunk's address only after the full rule set runs, and
/// `find_chunk_consolidated`'s own retry runs the terminating reductions only.
pub(in crate::verify::heap) fn heap_subtract(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    kind: &LocationKind,
    addr: Id,
    needed: ChunkPerm,
    pc_lits: &[(Id, Polarity)],
    demand: Demand,
) -> Result<(Heap, Value), VerifyError> {
    // Built first, so that the saturation below simplifies it too.
    let chunk2_perm = needed.to_id(ctx);
    let (mut out, mut existing) = find_chunk_consolidated(ctx, h1, kind, addr, true);
    if existing.is_none() {
        ctx.saturate();
        (out, existing) = find_chunk_consolidated(ctx, h1, kind, addr, true);
    }
    // Every rung below pairs `addr` with the group's chunks by class, so it reads
    // the group as consolidated (one chunk per class), not as it came in.
    let held = &out.clone();
    // In the form the consume works on: presence kept flat when the pc entails it,
    // folded into the amount otherwise (see `Chunk::normalized_for`).
    let existing = existing.map(|c| c.normalized_for(ctx, pc_lits));
    let Some(existing) = existing else {
        // Taking nothing is fine where nothing is held, for example the slot of a nested
        // predicate `b ==> P(..)` with `b` false. Asked before the fallbacks: they
        // restructure the group even for a zero amount, and a later consume can then fail
        // (`m_pair_guarded_here` in `benchmarks/rust/vpr/borrow_fields.vpr`).
        if demands_nothing(ctx, chunk2_perm, pc_lits, Effort::Probe)
            // Each arm may be zero for a reason of its own: `b ==> acc(x.f, p)` where
            // `b ==> p == none`.
            || matches!(needed.shape(), Shape::Branch { .. })
                && prove_sufficient_aligned(
                    ctx,
                    &PermSum(Vec::new()),
                    &needed,
                    WildcardAsks::ItsAmount,
                    pc_lits,
                    Effort::Probe,
                )
        {
            return Ok((out, nothing_taken(ctx, kind)));
        }
        // Nothing on ground: the demanded address may still match a held chunk under
        // the pc (a `&mut` reborrow inside a branch arm, whose address equality is a
        // pc-guarded fact ground e-class matching cannot see), or under an equality
        // the pc does not mention.
        return heap_subtract_summarized_fallbacks(
            ctx, held, out, kind, None, addr, &needed, pc_lits, demand,
        );
    };

    if demand == Demand::Wildcard {
        return debit_wildcard(ctx, out, kind, &existing, &needed, pc_lits);
    }

    // The chunk on ground alone: `held ≥ needed`, proven per leaf over the
    // (possibly branch-structured) held perm — the `Select` never enters the graph.
    //
    // Probed first, without Z3: most misses here are a chunk that really does not
    // hold enough by itself (the rest sits with a pc alias), which Z3 cannot
    // refute once the program's quantifiers are in — it answers `unknown`, at full
    // rlimit.
    //
    // Then Z3 without the quantifiers, before the fallbacks. The probe also misses
    // arithmetic the e-graph cannot do (`p - 4·(p/k) ≥ p/k`, every Prusti
    // `lft_tok_sep_take`), where the chunk alone does hold enough. The pc-alias
    // fallback still succeeds there, but its greedy, guarded split leaves an
    // ite-structured residue in the held perm instead of `p - p/k`; over a dozen
    // consumes it compounds until Z3 cannot decide it (`function_calls.rs_m_f2`
    // failed its 14th take that way). The quantifier-free query is the cheap one
    // (~500 rlimit units); the quantified retry is what runs to `unknown`.
    //
    // The chunk alone with full Z3 is asked only after the fallbacks failed too.
    let exact = Shares::exact(ctx, kind, &existing, pc_lits);
    let mut direct = exact.take_with(ctx, out.clone(), addr, &needed, Effort::Probe);
    if let Err(VerifyError::InsufficientPermission) = direct {
        direct = exact.take_with(ctx, out.clone(), addr, &needed, Effort::QuantifierFree);
    }
    if let Err(VerifyError::InsufficientPermission) = direct {
        // Invariant 7 — consume under **pc-implied aliasing**. `acc(x.f,1/2)` and
        // `acc(y.f,1/2)` are distinct chunks on ground, but under an in-branch
        // `x == y` they are one location holding `1/1`. Sum the demanded chunk with
        // its pc-alias partners and re-prove; the debit stays guarded (below), so
        // ground never consolidates two chunks that are only conditionally equal.
        //
        // Tried only after the plain proof fails: no unaliased consume pays the probe.
        //
        // NOT retried under merge guards here, unlike the summarized `Shares::take` and
        // the `frame_wildcard_slot` framing check. This is the hot path — every
        // `- acc` reaches it — and measurement says the retry buys nothing on it:
        // where a single chunk's sufficiency is arm-dependent the deciding guard sits
        // below the depth bound, in give-back residue, and a bound wide enough to
        // reach it took `shape_area` from 1s to over ten minutes. The two members
        // that need it are recorded in `expected_failures.txt`.
        let summarized = heap_subtract_summarized_fallbacks(
            ctx,
            held,
            out.clone(),
            kind,
            Some(&existing),
            addr,
            &needed,
            pc_lits,
            demand,
        );
        if let Err(VerifyError::InsufficientPermission) = summarized {
            // Last: the chunk alone again, this time with Z3.
            return exact.take(ctx, out, addr, &needed);
        }
        return summarized;
    }
    direct
}

/// Wildcard exhale. Instead of proving `held ≥ needed` (a wildcard has no fixed
/// value), require the location hold *some* permission (`held > 0`) and hand back a
/// **fresh remainder** assumed strictly smaller (`r < held`) under the pc —
/// Silicon's constrainable-ARP rule. The demanded amount never enters the result:
/// what leaves is only known to be positive and smaller, which is all a wildcard
/// ever says.
///
/// The value handed back is the chunk's: on every arm where anything is demanded
/// `held > 0` was just proven, so there it is the location's; where nothing is
/// demanded nothing was taken.
fn debit_wildcard(
    ctx: &mut VerifyContext<'_>,
    out: Heap,
    kind: &LocationKind,
    existing: &Chunk,
    needed: &ChunkPerm,
    pc_lits: &[(Id, Polarity)],
) -> Result<(Heap, Value), VerifyError> {
    // Walk the DEMAND's branch structure: a gated `exhale b ==> acc(x.f, wildcard)`
    // takes a share only where `b` holds, and states nothing where it does not.
    // Flat, the rule constrained the remainder `r < held` on both arms —
    // including the arm where nothing was demanded, which
    // is imprecise rather than unsound but throws away permission the program kept.
    let mut err = None;
    let rest = existing.map_perm(|held| {
        let (perm, e) = debit_wildcard_walk(ctx, held, needed, pc_lits);
        err = e;
        perm
    });
    if let Some(e) = err {
        return Err(e);
    }
    let value = existing.value().clone();
    Ok((out.with_chunk(kind, rest), value))
}

/// One arm of a wildcard consume, recursing on the demand.
///
/// At a demand **leaf**:
/// - a provably-zero demand is a no-op — the held permission is returned untouched,
///   with no `held > 0` obligation and no fact about a fresh share. This is the arm
///   a gate switches off. Where it is open whether anything is demanded, this is
///   the rule on the paths where nothing is;
/// - otherwise the wildcard rule: require the location hold *some* permission
///   (`held > 0`) — a wildcard has no fixed value to compare against — and hand back
///   a **fresh remainder** assumed strictly smaller (`r < held`) under the pc,
///   Silicon's constrainable-ARP rule. The demanded amount never enters the result:
///   what leaves is only known positive and smaller, which is all a wildcard says.
///
/// A fresh `r` rather than a `held − w` node, because with no real-order arithmetic
/// neither `0 < held − w` nor `held − w < held` follows from such a term, so both
/// would have to be assumed about a tree that keeps growing. `r` states them once,
/// and `r < held` is what makes `assert perm(x.f) < 1/2` provable after a wildcard
/// exhale. Positivity is also why there is no drop-if-zero case: the remainder is a
/// wildcard, so the chunk is never emptied.
///
/// The error is returned rather than propagated with `?` so a failing arm does not
/// abandon the walk mid-way through mutating the graph.
fn debit_wildcard_walk(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    needed: &ChunkPerm,
    pc_lits: &[(Id, Polarity)],
) -> (ChunkPerm, Option<VerifyError>) {
    match needed.shape() {
        // Nothing demanded on this arm: no obligation, no fact, no debit.
        Shape::Zero => (held.clone(), None),
        Shape::Leaf { id, .. } => {
            if known_positive(ctx, id, pc_lits) {
                return debit_share(ctx, held, pc_lits);
            }
            // Whether anything is demanded may be open: a slot `acc(x.f, p)` scaled by
            // a wildcard demands `w * p`, which is nothing where `p` is.
            let decides = deciding_factor(ctx, id, pc_lits);
            // A probe: on `false` something must be held where `decides` is positive.
            if demands_nothing(ctx, decides, pc_lits, Effort::Probe) {
                return (held.clone(), None);
            }
            debit_share_where(ctx, held, decides, pc_lits)
        }
        Shape::Branch { cond, then, els } => {
            let ht = ChunkPerm::restrict(ctx, cond, held.clone(), true);
            let mut pc_t = pc_lits.to_vec();
            pc_t.push((cond, Polarity::Positive));
            let (t, e1) = debit_wildcard_walk(ctx, &ht, &then, &pc_t);
            let he = ChunkPerm::restrict(ctx, cond, held.clone(), false);
            let mut pc_e = pc_lits.to_vec();
            pc_e.push((cond, Polarity::Negative));
            let (e, e2) = debit_wildcard_walk(ctx, &he, &els, &pc_e);
            (ChunkPerm::select(ctx, cond, t, e), e1.or(e2))
        }
    }
}

/// The wildcard rule where a share is demanded, see [`debit_wildcard_walk`]: `held`
/// is positive, and what stays is a fresh `r < held`.
fn debit_share(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    pc_lits: &[(Id, Polarity)],
) -> (ChunkPerm, Option<VerifyError>) {
    if !holds_a_share(ctx, held, pc_lits) {
        return (held.clone(), Some(VerifyError::InsufficientPermission));
    }
    let held_id = held.to_id(ctx);
    let remainder = ctx.fresh_wildcard();
    let lt = expr!(ctx, { remainder } < r { held_id });
    ctx.assume_all_guarded([lt], pc_lits);
    (ChunkPerm::wild_leaf(remainder), None)
}

/// [`debit_share`] where it is open whether a share is demanded: it is where `decides`
/// is positive, and elsewhere all of `held` stays.
///
/// What stays is one fresh `r` in both cases. A branch would have `held` in the other
/// arm, so each take would copy what the ones before it left.
fn debit_share_where(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    decides: Id,
    pc_lits: &[(Id, Polarity)],
) -> (ChunkPerm, Option<VerifyError>) {
    let pos = expr!(ctx, (0 / 1) < r { decides });
    let mut demanded = pc_lits.to_vec();
    demanded.push((pos, Polarity::Positive));
    if !holds_a_share(ctx, held, &demanded) {
        return (held.clone(), Some(VerifyError::InsufficientPermission));
    }
    let held_id = held.to_id(ctx);
    // Something stays wherever something was held. That is a fact of its own unless
    // `held` is known to be positive everywhere.
    let r = if known_positive(ctx, held_id, pc_lits) {
        ctx.fresh_wildcard()
    } else {
        let r = ctx.fresh_symbolic_value(crate::vmir::Type::Real);
        let some_held = expr!(ctx, (0 / 1) < r { held_id });
        let some_stays = expr!(ctx, (0 / 1) < r { r });
        let not_negative = expr!(ctx, not({ r } < r(0 / 1)));
        ctx.assume_all_guarded([not_negative], pc_lits);
        let mut there = pc_lits.to_vec();
        there.push((some_held, Polarity::Positive));
        ctx.assume_all_guarded([some_stays], &there);
        r
    };
    let less = expr!(ctx, { r } < r { held_id });
    ctx.assume_all_guarded([less], &demanded);
    let all = expr!(ctx, { r } == { held_id });
    let mut elsewhere = pc_lits.to_vec();
    elsewhere.push((pos, Polarity::Negative));
    ctx.assume_all_guarded([all], &elsewhere);
    // Follows by cases on `pos`, which only Z3 splits.
    let no_more = expr!(ctx, not({ held_id } < r { r }));
    ctx.assume_all_guarded([no_more], pc_lits);
    (ChunkPerm::wild_leaf(r), None)
}

/// `0 < held`, split over `held`'s own branch structure: an arm the pc refutes is
/// skipped, and a wildcard leaf is positive by construction.
fn holds_a_share(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    pc_lits: &[(Id, Polarity)],
) -> bool {
    prove_perm_positive(
        ctx,
        &PermSum::of(held),
        pc_lits,
        Effort::Obligation,
        crate::verify::origin::Obligation::PermHeld,
    )
}

/// The two **summarized** resolutions of a consume that the direct path could not
/// settle, tried in order. Shared by both callers in [`heap_subtract`] — the
/// no-chunk-at-all case and the chunk-found-but-insufficient case — which ran two
/// near-copies of this ladder before.
///
/// In order, cheapest first:
/// 1. **pc-implied aliasing** ([`VerifyContext::pc_alias_partners`]) — the demanded
///    address coincides with held chunks only under the path condition. Needs a
///    probe, so it is tried only once the direct path has failed.
/// 2. **whole-group Σ-ite summary** (`View::point_shares`) — a chunk may still sit
///    at this address under an equality the pc does not mention. Strictly the last
///    resort: it walks every chunk of the group.
///
/// `existing` is the chunk that matched on ground, if any, and does double duty:
/// - it **seeds** the pc-alias set, so the ground match's own fraction joins the sum;
/// - it sets the **bar** for the group summary. With nothing matched, any non-empty
///   summary is new information. With a chunk already tried and found insufficient, a
///   one-member summary is that same chunk again — only a genuinely larger set is
///   worth the attempt.
///
/// The pc-alias branch **returns** rather than falling through when it produces a
/// set: its `Err` is the answer. (With `existing = Some`, the set always contains at
/// least that chunk, so this is exactly the pre-refactor control flow of both callers.)
#[allow(clippy::too_many_arguments)]
fn heap_subtract_summarized_fallbacks(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    out: Heap,
    kind: &LocationKind,
    existing: Option<&Chunk>,
    addr: Id,
    needed: &ChunkPerm,
    pc_lits: &[(Id, Polarity)],
    demand: Demand,
) -> Result<(Heap, Value), VerifyError> {
    // 1. pc-implied aliasing. The whole partner *set* is collected, not the first
    //    hit: several held chunks can coincide with the demand under the pc, and only
    //    their sum is the permission at that location. A first-hit lookup is
    //    order-dependent — it can land on a chunk an earlier consume already drained
    //    while the full permission sits in another.
    //
    //    Consuming through it goes down the invariant-7 path: sufficiency is proven
    //    under the pc and the debit is **gated** by the pc (without what holds
    //    wherever the chunk is read, see `Shares::take`), so off-path — where the
    //    addresses are unrelated — nothing is taken, and ground never consolidates
    //    two chunks that are only conditionally equal.
    let partners = pc_alias_partners(ctx, h1.chunks_of(kind), addr, pc_lits);
    if !partners.is_empty() {
        let members = pc_alias_members(h1, kind, existing, &partners);
        if !members.is_empty() {
            return Shares::pc_aliased(ctx, kind, &members, pc_lits)
                .take_demand(ctx, out, addr, needed, demand);
        }
    }
    // 2. Whole-group Σ-ite summary.
    let summary = h1.view(pc_lits).point_shares(ctx, kind, addr);
    if summary.len() > usize::from(existing.is_some())
        && let Ok(taken) = summary.take_demand(ctx, out.clone(), addr, needed, demand)
    {
        return Ok(taken);
    }
    subtract_miss_trace(ctx, h1, kind, existing, addr, needed);
    Err(VerifyError::InsufficientPermission)
}

/// Env-gated diagnostics for a consume that resolved nowhere. Two different
/// questions, so two different dumps: with no ground match the useful thing is the
/// demanded address against the held ones (`HELIUM_TRACE_MISS`); with a match
/// that proved insufficient it is the two permission terms
/// (`HELIUM_DUMP_PERM`).
fn subtract_miss_trace(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    kind: &LocationKind,
    existing: Option<&Chunk>,
    addr: Id,
    needed: &ChunkPerm,
) {
    let chunk2_perm = needed.to_id(ctx);
    match existing {
        Some(existing) => {
            if crate::verify::viz::dump_perm_enabled() {
                let existing_perm = existing.gated_perm(ctx).to_id(ctx);
                eprintln!(
                    "[perm-dump] insufficient at subtract in group {:?}\n\
                     held.perm:\n{}needed.perm:\n{}",
                    kind.group,
                    crate::verify::viz::dump_term(ctx, existing_perm, 64),
                    crate::verify::viz::dump_term(ctx, chunk2_perm, 64),
                );
            }
        }
        None => {
            if std::env::var_os("HELIUM_TRACE_MISS").is_some() {
                eprintln!(
                    "[miss] group {:?} demanded addr:\n{}held addrs ({}):",
                    kind.group,
                    crate::verify::viz::dump_term(ctx, addr, 40),
                    h1.chunks_of(kind).len(),
                );
                for c in h1.chunks_of(kind).to_vec() {
                    eprintln!("{}", crate::verify::viz::dump_term(ctx, c.addr, 40));
                }
            }
        }
    }
}

/// The pc-alias holders of a consume: `existing` (when a chunk did match on
/// ground) followed by the chunks at the pc-alias `partners` addresses.
///
/// `partners` are stored keys of `h1`'s chunks (`pc_alias_partners`), so each is
/// looked up by key: by class, two partners in one class both resolved to the
/// first of them, which was counted twice and the other never.
fn pc_alias_members(
    h1: &Heap,
    kind: &LocationKind,
    existing: Option<&Chunk>,
    partners: &[Id],
) -> Vec<Chunk> {
    existing
        .cloned()
        .into_iter()
        .chain(partners.iter().map(|&a| {
            h1.chunk(kind, a)
                .expect("a pc-alias partner is a chunk of the heap it was found in")
                .clone()
        }))
        .collect()
}

/// Take `needed` at `addr` from `heap`: from the single chunks ([`heap_subtract`])
/// when they hold it; otherwise from one chunk set that holds enough at the
/// address by itself; otherwise from everything that may hold it together, split
/// greedily ([`Shares::take`]). Hands back the heap after and the value of what
/// was taken.
///
/// A wildcard demand takes a fresh smaller share from one chunk set that holds
/// a positive amount by itself ([`Shares::take_wildcard`]).
///
/// Where nobody holds enough, the demand may still be for nothing. That is asked last,
/// with everything the prover has: to fail here rejects the program.
pub(in crate::verify::heap) fn subtract_location(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    addr: Id,
    needed: ChunkPerm,
    pc_lits: &[(Id, Polarity)],
    demand: Demand,
) -> Result<(Heap, Value), VerifyError> {
    let taken = subtract_from_holders(ctx, heap, kind, addr, needed.clone(), pc_lits, demand);
    if let Err(VerifyError::InsufficientPermission) = taken {
        let amount = needed.to_id(ctx);
        if demands_nothing(ctx, amount, pc_lits, Effort::Obligation) {
            return Ok((heap.clone(), nothing_taken(ctx, kind)));
        }
    }
    taken
}

fn subtract_from_holders(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    addr: Id,
    needed: ChunkPerm,
    pc_lits: &[(Id, Polarity)],
    demand: Demand,
) -> Result<(Heap, Value), VerifyError> {
    if heap.qp_chunks_of(kind).is_empty() {
        return heap_subtract(ctx, heap, kind, addr, needed, pc_lits, demand);
    }
    match heap_subtract(ctx, heap, kind, addr, needed.clone(), pc_lits, demand) {
        Err(VerifyError::InsufficientPermission) => {}
        done => return done,
    }
    let view = heap.view(pc_lits);
    if demand == Demand::Wildcard {
        // One set that holds a positive share by itself gives a fresh smaller
        // one; otherwise all holders together, split greedily
        // ([`Shares::take_wildcard`]).
        for i in 0..heap.qp_chunks_of(kind).len() {
            let one = view.set_shares(ctx, kind, i, addr)?;
            match one.take_wildcard(ctx, heap.clone(), addr, &needed) {
                Err(VerifyError::InsufficientPermission) => {}
                done => return done,
            }
        }
        return view
            .all_shares(ctx, kind, addr)?
            .take_wildcard(ctx, heap.clone(), addr, &needed);
    }
    // One set by itself first: it costs one `qp_perm_at` per set, where every
    // holder together costs an alias probe per chunk as well.
    for i in 0..heap.qp_chunks_of(kind).len() {
        let one = view.set_shares(ctx, kind, i, addr)?;
        if let Ok(taken) = one.take(ctx, heap.clone(), addr, &needed) {
            return Ok(taken);
        }
    }
    view.all_shares(ctx, kind, addr)?
        .take(ctx, heap.clone(), addr, &needed)
}
