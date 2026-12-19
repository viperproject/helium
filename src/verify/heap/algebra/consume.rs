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

/// Take `needed` at `addr` (of kind `kind`) from the single chunks of `h1`: the
/// heap after, and the value of what was taken.
pub(in crate::verify::heap) fn heap_subtract(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    kind: &LocationKind,
    addr: Id,
    needed: ChunkPerm,
    pc_lits: &[(Id, Polarity)],
    demand: Demand,
) -> Result<(Heap, Value), VerifyError> {
    heap_subtract_inner(
        ctx,
        h1,
        kind,
        addr,
        needed,
        pc_lits,
        demand,
        ConsumePass::First,
    )
}

/// The value of a consume that took nothing: it states nothing.
fn nothing_taken(ctx: &mut VerifyContext<'_>, kind: &LocationKind) -> Value {
    Value::plain(ctx.fresh_symbolic_value(kind.value.clone()))
}

/// Where a [`heap_subtract_inner`] call sits in the ground-miss retry cycle.
///
/// A miss first asks whether the demand is provably zero, then saturates and tries
/// the whole lookup once more. The second pass is what makes a recipe-rebuilt
/// address meet its chunk — but the *saturation* it depends on is the one
/// [`VerifyContext::prove_under_pc`] runs at its own `saturate` tier while failing
/// that zero-demand probe, not the explicit call on the retry line, which is
/// normally a no-op against an already-clean graph.
///
/// So the retry must still happen, while the zero-demand probe must not be re-asked
/// for nothing: an unchanged graph cannot give a different verdict, and a failed
/// probe is **not** memoized ([`VerifyContext::prove_under_pc`] records only
/// successes), so re-asking pays the full ladder — clone and all — a second time.
#[derive(Clone, Copy)]
enum ConsumePass {
    /// First attempt; the saturate-and-retry rung is still available.
    First,
    /// The retry. `zero_demand_settled` says the explicit saturate found the graph
    /// already at a fixpoint, so nothing moved since the first pass asked, and its
    /// `false` still stands. When the saturate *did* work the question is genuinely
    /// open again — a gate collapsing to `0` is exactly what the probe looks for —
    /// and it is re-asked.
    Retry { zero_demand_settled: bool },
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
/// The produce side keeps [`contains_wildcard`]: there the two summands come out
/// of the heap, and their provenance is genuinely gone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::verify::heap) enum Demand {
    /// A fixed amount: prove `held >= needed`.
    Concrete,
    /// Mentions a `wildcard`, bare or under gating/scaling: prove `0 < held` and
    /// hand back a fresh smaller share.
    Wildcard,
}

/// Consume `chunk2` from `h1`. The body is a **ladder, cheapest rung first**, and the
/// order is load-bearing for cost rather than for correctness — every rung below the
/// first is reached only by an obligation that would otherwise fail, so a consume
/// that succeeds outright never pays for the ones under it.
///
/// 1. `find_chunk_consolidated` — ground e-class match on the address.
/// 2. **no chunk**: a provably-zero demand is a no-op (a conditional footprint slot
///    whose guard is false); else one `saturate` retry; else the summarized
///    fallbacks.
/// 3. **wildcard** demand — [`debit_wildcard`], a different rule entirely (hold
///    *some* share rather than `held ≥ needed`).
/// 4. **the chunk alone** — [`Shares::exact`], the hot path.
/// 5. **not enough** — [`heap_subtract_summarized_fallbacks`]: pc-implied aliasing,
///    then the whole-group Σ-ite summary.
///
/// Every rung that takes goes through [`Shares::take`]; the rungs only differ in
/// which holders they take from.
///
/// `pass` gates rung 2's re-try under a **full saturation**
/// ([`VerifyContext::saturate_within`], only as far as it takes to find the chunk): the address of a `&mut` reborrow passed to a call
/// meets the held chunk's address only after the full rule set runs, and
/// `find_chunk_consolidated`'s own retry runs the terminating reductions only, which
/// is not enough for it. It sits *after* the provably-zero check, not inside the
/// lookup — retrying at every miss cost **36x** on `structs_enums` (1.48s → 53.5s),
/// since a legitimately absent chunk is common and the zero check closes it without
/// saturation.
#[allow(clippy::too_many_arguments)]
fn heap_subtract_inner(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    kind: &LocationKind,
    addr: Id,
    needed: ChunkPerm,
    pc_lits: &[(Id, Polarity)],
    demand: Demand,
    pass: ConsumePass,
) -> Result<(Heap, Value), VerifyError> {
    let (out, existing) = find_chunk_consolidated(ctx, h1, kind, addr, pc_lits, true);
    // Every rung below pairs `addr` with the group's chunks by class, so it reads
    // the group as consolidated (one chunk per class), not as it came in.
    let held = &out.clone();
    // In the form the consume works on: presence kept flat when the pc entails it,
    // folded into the amount otherwise (see `Chunk::normalized_for`).
    let existing = existing.map(|c| c.normalized_for(ctx, pc_lits));
    let chunk2_perm = needed.to_id(ctx);
    let Some(existing) = existing else {
        // No chunk at `addr`. Subtracting a provably-zero permission (e.g. a
        // conditional footprint slot whose guard is false — a nested predicate
        // `b ==> P(..)` with `b` false) is a no-op, so it need not be held. A
        // wildcard is provably positive, so this (correctly) fails — a wildcard
        // cannot be exhaled from an empty location.
        // Ask the pc-alias sum *before* the zero-demand probe. Both rungs answer a
        // ground miss, but their costs have inverted: the partner lookup now reads
        // the block scratch (a `find` per chunk) while the probe assumes the pc on
        // a clone and saturates it — 1.8s of `enum_v8_p1` over 16 calls. A census
        // of every cold consume event in the corpus found the probe closing **0 of
        // 261**, and the alias leg resolving all 398, so this is the likely answer
        // first rather than a new one.
        //
        // Gated on the demand being a **known positive literal**, which is exactly
        // when the zero-demand probe below cannot succeed. Without that guard this
        // reorder is wrong rather than merely eager: for a provably-zero demand the
        // summarized path still rewrites the group, and `borrow_fields`'s
        // `m_pair_guarded_here` then failed a later consume for want of the
        // permission that rewrite had restructured.
        //
        // Only on the **retry** pass. On the first pass the saturate-and-retry
        // below is what finds the chunk for 6 of every 21 misses, and consuming
        // from an alias set before that has run took `m_pair_guarded_here` out.
        //
        // Both rungs stay: an `Err` falls through to the probe below.
        let demand_positive = !matches!(pass, ConsumePass::First)
            && known_real(ctx, chunk2_perm)
                .is_some_and(|r| r > num::BigRational::from(num::BigInt::from(0)));
        if demand_positive
            && let Ok(h) = heap_subtract_summarized_fallbacks(
                ctx,
                held,
                out.clone(),
                kind,
                None,
                addr,
                &needed,
                pc_lits,
            )
        {
            return Ok(h);
        }
        // Nothing demanded: not (0 < needed). Skipped on a retry whose saturate
        // was a no-op — see [`ConsumePass::Retry`].
        // Never on the first pass: the saturate-and-retry below is cheap (its
        // `saturate` was measured a no-op in 49 of 49 miss events) and can find the
        // chunk outright, and the alias sum above gets its turn before this probe
        // on the way back — so asking here only pays for an answer the retry
        // usually makes irrelevant. This probe closed 0 of 261 calls corpus-wide.
        if !matches!(pass, ConsumePass::First)
            && !matches!(
                pass,
                ConsumePass::Retry {
                    zero_demand_settled: true
                }
            )
        {
            let nonpos = expr!(ctx, not((0 / 1) < r { chunk2_perm }));
            // A probe: on `false` the summarized fallbacks below still run.
            if ctx.prove_under_pc(
                nonpos,
                pc_lits,
                Effort::Probe,
                crate::verify::origin::Obligation::PermEmpty,
            ) {
                return Ok((out, nothing_taken(ctx, kind)));
            }
        }
        if matches!(pass, ConsumePass::First) {
            let settled = ctx.is_saturated();
            // Only as far as it takes to find the chunk.
            for size in crate::verify::rewrite::allowances(ctx.egraph.instance_allowance()) {
                ctx.saturate_within(size);
                if ctx.is_saturated()
                    || find_chunk_consolidated(ctx, h1, kind, addr, pc_lits, true)
                        .1
                        .is_some()
                {
                    break;
                }
            }
            return heap_subtract_inner(
                ctx,
                h1,
                kind,
                addr,
                needed,
                pc_lits,
                demand,
                ConsumePass::Retry {
                    zero_demand_settled: settled,
                },
            );
        }
        // Nothing on ground: the demanded address may still match a held chunk under
        // the pc (a `&mut` reborrow inside a branch arm, whose address equality is a
        // pc-guarded fact ground e-class matching cannot see), or under an equality
        // the pc does not mention.
        return heap_subtract_summarized_fallbacks(
            ctx, held, out, kind, None, addr, &needed, pc_lits,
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
///   a gate switches off;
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
            // A demand that is provably not positive on this arm is nothing
            // demanded: no obligation, no fact, no debit.
            // A probe: on `false` the arm is treated as demanded, which only
            // costs the `held > 0` obligation below.
            // Skipped when `0 < id` is already a ground fact (a minted wildcard is
            // asserted positive at birth): the probe cannot succeed then.
            let pos = expr!(ctx, (0 / 1) < r { id });
            let true_ = expr!(ctx, true);
            let known_pos = ctx.egraph.find(pos) == ctx.egraph.find(true_);
            let nonpos = expr!(ctx, not({ pos }));
            if !known_pos
                && ctx.prove_under_pc(
                    nonpos,
                    pc_lits,
                    Effort::Probe,
                    crate::verify::origin::Obligation::PermEmpty,
                )
            {
                return (held.clone(), None);
            }
            // `0 < held`, split over `held`'s own branch structure: an arm the pc
            // refutes is skipped, and a wildcard leaf is positive by construction.
            if !prove_perm_positive(
                ctx,
                &PermSum::of(held),
                pc_lits,
                Effort::Obligation,
                crate::verify::origin::Obligation::PermHeld,
            ) {
                return (held.clone(), Some(VerifyError::InsufficientPermission));
            }
            let held_id = held.to_id(ctx);
            let remainder = ctx.fresh_wildcard();
            let lt = expr!(ctx, { remainder } < r { held_id });
            ctx.assume_all_guarded([lt], pc_lits);
            (ChunkPerm::wild_leaf(remainder), None)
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

/// The two **summarized** resolutions of a consume that the direct path could not
/// settle, tried in order. Shared by both callers in [`heap_subtract_inner`] — the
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
) -> Result<(Heap, Value), VerifyError> {
    // 1. pc-implied aliasing. The whole partner *set* is collected, not the first
    //    hit: several held chunks can coincide with the demand under the pc, and only
    //    their sum is the permission at that location. A first-hit lookup is
    //    order-dependent — it can land on a chunk an earlier consume already drained
    //    while the full permission sits in another.
    //
    //    Consuming through it goes down the invariant-7 path: sufficiency is proven
    //    under the pc and the debit is **gated** by the pc, so off-path — where the
    //    addresses are unrelated — nothing is taken, and ground never consolidates
    //    two chunks that are only conditionally equal.
    let partners = pc_alias_partners(ctx, h1.chunks_of(kind), addr, pc_lits);
    if !partners.is_empty() {
        let members = pc_alias_members(h1, kind, existing, &partners);
        if !members.is_empty() {
            return Shares::pc_aliased(ctx, kind, &members, pc_lits).take(ctx, out, addr, needed);
        }
    }
    // 2. Whole-group Σ-ite summary.
    let summary = h1.view(pc_lits).point_shares(ctx, kind, addr);
    if summary.len() > usize::from(existing.is_some())
        && let Ok(taken) = summary.take(ctx, out.clone(), addr, needed)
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
pub(in crate::verify::heap) fn subtract_location(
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
