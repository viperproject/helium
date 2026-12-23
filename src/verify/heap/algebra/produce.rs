//! Producing: adding a chunk to a heap, merging it with one already at its address, value agreement and the location axioms.

use crate::verify::egraph::Id;
use crate::verify::heap::algebra::settle;
use crate::verify::heap::cond::gate_bool_by_cube;
use crate::verify::heap::quantified_permissions::{in_one_sum, qp_perm_and_takes_at};
use crate::verify::{
    context::VerifyContext,
    heap::{Chunk, ChunkPerm, Heap, LocationKind, QuantChunk, Shape},
    lang::Symbolic,
};
use crate::vmir::{Amounts, Bound, Literal, Polarity};
use num::BigRational;

/// Merge two fractional chunks at the same address. Decouples the operational
/// value pick from the declarative agreement axiom: `perm = p0 + p1`,
/// `value = (p0 > 0) ? v0 : v1` (intentionally asymmetric), and an assumed
/// `(p0 > 0 && p1 > 0) ==> (v0 == v1)`, where the chunks' shared guard holds.
///
/// The assume is emitted by unioning the (desugared) implication with `true`, not
/// as an eager `union(v0, v1)`: with both fractions positive, saturation collapses
/// the implication to `v0 == v1` which fuses the values, erasing the
/// ternary's asymmetry; with a fraction zero the antecedent is `false` and the
/// asymmetric pick selects the genuinely-held value. `BinOp` has no `>`/`&&`/
/// `==>`, so these desugar to `Lt(0, p)` and `Ite` forms.
///
/// # Presence guards
///
/// Both operands are taken as whole [`Chunk`]s so the two sides' **presence
/// guards** cannot be forgotten — an earlier signature took bare amounts, and
/// both call sites silently summed a guarded chunk's amount as if it were held
/// unconditionally. The bound axiom then folded the over-full total to `false`
/// and made the whole unit inconsistent, so `if (b) { inhale acc(x.f) }` followed
/// by any inhale at `x.f` proved everything. See
/// `tests/cases/failing/guarded_merge_chunks.vpr`.
///
/// The rule is [`union_heaps`]'s, which had it right all along:
/// - **guards equal** — the two are present in exactly the same region, so their
///   sum is held there too: keep the amounts bare and carry the shared guard.
///   Flat, no `ite` minted, and the unconditional hot path (both guards empty)
///   is byte-identical to before.
/// - **guards differ** — no single flat cube describes the sum, so fold each
///   guard into its own amount (`guard ? p : 0`) and hand back an honestly
///   unconditional chunk, with the conditionality inside the total.
///
/// The gated amounts flow into [`joint_value`] too, which is what the fix is
/// worth beyond the bound: its `p0 > 0 && p1 > 0 ==> v0 == v1` reads "both
/// genuinely held" only when the fractions are gated. Ungated, it equated the
/// values of two chunks that are never held at the same time. With equal guards
/// the amounts are bare, and [`Chunk::sum`] states it under the guard instead.
///
/// The total of two amounts stays one leaf, never a [`ChunkPerm::Select`]: a
/// `Select`'s arms are *alternatives* (the bound axiom is assumed per leaf,
/// correctly), while these two are *summands* and only their sum is bounded. A
/// concrete leaf is an `AddR` (which const-folds); a wildcard-bearing one is a
/// fresh share carrying facts — see [`perm_add`].
fn merge_chunks(
    ctx: &mut VerifyContext<'_>,
    addr: Id,
    a: &Chunk,
    b: &Chunk,
    pc_lits: &[(Id, Polarity)],
) -> Chunk {
    // In a certificate walk no holder is conditional (only a join makes one),
    // so the two amounts are summed bare and their positivity recipes apply.
    if ctx.recipe.is_some() {
        assert!(
            a.presence().is_empty() && b.presence().is_empty(),
            "a conditional chunk in a certificate walk: only a heap join makes one"
        );
    }
    // `Chunk::sum` compares the presences by canonical e-class (`Cube::same`): a
    // false negative is merely conservative — it takes the gated path, still
    // sound — but costs an `ite` per merge.
    // Neither amount is asked about: an inhale merges at once.
    let mut merged = Chunk::sum(ctx, a, b, pc_lits, false);
    merged.addr = addr;
    merged
}

/// `h` with `chunk`: from then on it is beside the others of its kind, so what a bounded
/// location allows them is stated ([`assume_room_for`]).
pub(super) fn with_room_for(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    chunk: Chunk,
) -> Heap {
    let others = h.chunks_of(kind).iter().filter(|c| c.addr != chunk.addr);
    assume_room_for(ctx, kind, &chunk, others, h.qp_chunks_of(kind), &h.region);
    ctx.egraph.rebuild();
    h.with_chunk(kind, chunk)
}

/// [`with_room_for`] a chunk set: it is stated at the address of each single chunk.
pub(in crate::verify::heap) fn with_room_for_set(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    set: QuantChunk,
) -> Heap {
    for chunk in h.chunks_of(kind) {
        assume_room_for(ctx, kind, chunk, [], std::slice::from_ref(&set), &h.region);
    }
    h.with_qp_chunk(kind, set)
}

/// State what a bounded location allows `chunk`, which is beside `others` and `sets` of
/// its kind in a heap of `region`: no more than the location has, alone and together with
/// each of them. An unbounded location (a predicate) allows everything.
///
/// A fact about another chunk is stated for the case that its address is the one of `chunk`.
/// Then both amounts are at one location, so if they are more than it has, the addresses are
/// different. Of two that are known to fit nothing is stated.
///
/// A set holds its amount for the address of `chunk` there, so `x in s ? 1/1 : 0` beside
/// `1/1` is `!(x in s)`.
///
/// Every amount counts under the presence of its holder: two chunks from the arms of
/// one `if` are never held at once (`failing/guarded_nonaliasing_two_arms.vpr`). What
/// an `unfolding` brings is held only where it is reached, which is the region of the
/// heap inside of it ([`Heap::region`]).
///
/// Nothing is stated in a body whose amounts are per share ([`Amounts::PerShare`]). Who
/// uses it has the real amounts in a heap of its own.
fn assume_room_for<'c>(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    chunk: &Chunk,
    others: impl IntoIterator<Item = &'c Chunk>,
    sets: &[QuantChunk],
    region: &[(Id, Polarity)],
) {
    let Bound::Bounded(b) = &kind.bound else {
        return;
    };
    if ctx.amounts == Amounts::PerShare {
        return;
    }
    // If it has only one amount, all is stated under the condition of that.
    let amount = chunk.gated_perm(ctx).under(ctx, region);
    if amount.is_zero(ctx) {
        return;
    }
    let (amount, when) = match &amount.arms()[..] {
        [(only, when)] => (ChunkPerm::leaf(*only), when.clone()),
        _ => (amount, Vec::new()),
    };
    let under = [region, &when[..]].concat();
    let nothing = expr!(ctx, 0 / 1);
    let mut facts = vec![fits(ctx, &amount, nothing, (b, None))];
    let given = amount.to_id(ctx);
    // For an amount with branches the fact above is `b ? p <= 1 : q <= 1`, and the e-graph does
    // not get from there to `(b ? p : q) <= 1`.
    facts.push(fits(ctx, &ChunkPerm::Zero, given, (b, None)));
    for other in others {
        // The e-graph gets nothing from `b ==> (b ? p : q)`, only from `b ==> p`.
        let held = other.gated_perm(ctx).under(ctx, &under);
        if held.is_zero(ctx) {
            continue;
        }
        // Such as two halves: their addresses need no comparison.
        let both_fit = fits(ctx, &held, given, (b, None));
        if ctx.egraph.truth(both_fit) != Some(true) {
            let same = expr!(ctx, { other.addr } == { chunk.addr });
            facts.push(expr!(ctx, if {same} then {both_fit} else true));
        }
    }
    for set in sets {
        let (held, takes) = qp_perm_and_takes_at(ctx, set, chunk.addr)
            .expect("the body of a held set is well-formed (`QpCheck`)");
        let held = set.gate(ctx, held).under(ctx, &under);
        if held.is_zero(ctx) {
            continue;
        }
        // What was taken is added to the other side. Subtracted from `held`, each take would
        // be a branch, and there would be one case for each subset of them.
        let takes: Vec<_> = takes.iter().map(|take| take.under(ctx, &under)).collect();
        let taken = (!takes.is_empty()).then(|| in_one_sum(ctx, &takes));
        facts.push(fits(ctx, &held, given, (b, taken)));
    }
    // One term, which all facts share: in `b1 && acc(x1.f, p1) && b2 && ..` the
    // condition is as long as there are permissions.
    let when = expr!(ctx, true);
    let when = gate_bool_by_cube(ctx, when, &under);
    ctx.assume_all_guarded(facts, &[(when, Polarity::Positive)]);
}

/// `held + given <= limit + taken`. If one of the two is a number, it is subtracted from the limit,
/// so that there is no sum to reason about: a whole beside `p` gives `p <= 0`. `held` is
/// taken branch by branch where that decides something: where a branch is nothing, or
/// `given` is a number. Otherwise two amounts with many branches are one sum, and not one
/// for each pair of branches.
fn fits(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    given: Id,
    (limit, taken): (&BigRational, Option<Id>),
) -> Id {
    let number = |ctx: &VerifyContext<'_>, id| match ctx.egraph.known(id) {
        Some(Literal::Real(n)) => Some(n.clone()),
        _ => None,
    };
    let (sum, limit) = match held.shape() {
        Shape::Zero => (given, limit.clone()),
        Shape::Branch { cond, then, els }
            if number(ctx, given).is_some() || then.is_zero(ctx) || els.is_zero(ctx) =>
        {
            let then = fits(ctx, &then, given, (limit, taken));
            let els = fits(ctx, &els, given, (limit, taken));
            if ctx.egraph.find(then) == ctx.egraph.find(els) {
                return then;
            }
            return expr!(ctx, if {cond} then {then} else {els});
        }
        _ => {
            let held = held.to_id(ctx);
            match (number(ctx, held), number(ctx, given)) {
                (Some(held), _) => (given, limit - held),
                (_, Some(given)) => (held, limit - given),
                _ => (expr!(ctx, { held } + r { given }), limit.clone()),
            }
        }
    };
    let mut limit = ctx.add(Symbolic::Lit(Literal::Real(limit)));
    if let Some(taken) = taken {
        limit = expr!(ctx, { taken } + r { limit });
    }
    expr!(ctx, not({ limit } < r { sum }))
}

/// The consolidating chunk lookup shared by [`heap_union`] and
/// [`heap_subtract`]: find the chunk at `addr` (canonical-address match) in
/// `kind`'s group, first re-merging any stored chunks whose addresses have
/// *become* one e-class since insertion (a union learned later — e.g. an
/// aliasing fact — splits the held permission invisibly across chunks; the
/// permission checks only ever see one chunk, so the split loses permission).
/// On a lookup miss, normalize once (`reduce`) and retry: a recipe-rebuilt
/// snapshot address spine may only meet the held chunk's class after the
/// terminating reductions collapse the snapshot towers.
///
/// Returns the (possibly consolidated) heap and the chunk found at `addr`.
///
/// `retry_on_miss` gates the normalize-and-retry: a subtract miss is an error
/// about to be reported (rare — always worth one `reduce`), while a union miss
/// is the ordinary "first chunk at this location" case, where a per-inhale
/// `reduce` is pure overhead.
pub(in crate::verify::heap) fn find_chunk_consolidated(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    addr: Id,
    retry_on_miss: bool,
) -> (Heap, Option<Chunk>) {
    // The whole group, not just the chunks at `addr`: the caller goes on to pair
    // `addr` with other chunks of the group by class (the consume ladder's alias
    // partners, its Σ-ite summary), and that pairing needs one chunk per class.
    let mut out = consolidate_kind(ctx, h, kind);
    let mut found = out.chunk_canon(ctx, kind, addr).cloned();
    // Retry-on-miss: the subtracted address may be a recipe-rebuilt snapshot spine
    // (`@addr(cons.0(f(.., Some(unwrap(proj_0(s))))))`) that only meets the held
    // chunk's address after the terminating reductions collapse the snapshot towers.
    // The reductions may merge other classes too, so the group is folded again.
    if found.is_none() && retry_on_miss {
        ctx.reduce();
        out = consolidate_kind(ctx, &out, kind);
        found = out.chunk_canon(ctx, kind, addr).cloned();
    }
    (out, found)
}

/// `h` with `kind`'s group **consolidated**: single chunks whose addresses are one
/// e-class now are folded into one chunk, keyed by the first's stored address, until
/// no two are left.
///
/// A group is not kept consolidated: chunks are added under addresses that are
/// distinct classes then, and a union learned later (an aliasing fact, which any
/// saturation may apply) puts two of them into one class. They are then one
/// location: their amounts add and their values agree (`merge_chunks`).
///
/// That the values agree is such a union itself: it can decide the condition of an
/// address `c ? x : y`, or be about addresses. So the classes are read again after
/// each fold.
///
/// Anything that pairs chunks **by class** must work on a consolidated group
/// ([`Heap::chunk_canon`] checks it). Pairing by first match on an unconsolidated
/// one drops or double-counts the others: a join kept one of two aliased halves,
/// so `perm(x.f) == 1/2` held of a full permission
/// (`failing/heap_aliasing/join_drops_aliased_chunk.vpr`), and a pc-alias consume
/// counted one half twice and the other quarter never, so a full permission was
/// taken out of `3/4` (`failing/heap_aliasing/pc_alias_double_counts_chunk.vpr`).
pub(in crate::verify::heap) fn consolidate_kind(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
) -> Heap {
    let mut out = h.clone();
    while let Some((a, b)) = out.aliased(ctx, kind) {
        // Keep the first chunk's stored address as the key; `merge_chunks` folds in
        // both presence guards.
        let folded = merge_chunks(ctx, a.addr, &a, &b, &h.region);
        out = with_room_for(ctx, &out.without_chunk(kind, b.addr), kind, folded);
    }
    out
}

/// `a` and `b` with every group settled (see [`settle`]) and consolidated (see
/// [`consolidate_kind`]). Together, since a fold in one group can put chunks of any other
/// into one class, and the caller pairs the chunks of `a` with those of `b`.
pub(in crate::verify::heap) fn consolidate_both(
    ctx: &mut VerifyContext<'_>,
    a: &Heap,
    b: &Heap,
) -> (Heap, Heap) {
    let (mut a, mut b) = (settle_all(ctx, a), settle_all(ctx, b));
    let next = |ctx: &VerifyContext<'_>, h: &Heap| {
        let kind = h.kinds().find(|kind| h.aliased(ctx, kind).is_some());
        kind.cloned()
    };
    loop {
        if let Some(kind) = next(ctx, &a) {
            a = consolidate_kind(ctx, &a, &kind);
        } else if let Some(kind) = next(ctx, &b) {
            b = consolidate_kind(ctx, &b, &kind);
        } else {
            return (a, b);
        }
    }
}

/// `h` with every group settled (see [`settle`]). A group without a set has no take.
pub(super) fn settle_all(ctx: &mut VerifyContext<'_>, h: &Heap) -> Heap {
    let has_set = |kind: &&LocationKind| !h.qp_chunks_of(kind).is_empty();
    let kinds: Vec<LocationKind> = h.kinds().filter(has_set).cloned().collect();
    kinds
        .iter()
        .fold(h.clone(), |h, kind| settle(ctx, &h, kind))
}

/// Heap addition for a single location chunk of kind `kind`.
pub(in crate::verify::heap) fn heap_union(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    kind: &LocationKind,
    chunk2: Chunk,
) -> Heap {
    let (out, existing) = find_chunk_consolidated(ctx, h1, kind, chunk2.addr, false);
    let chunk = match existing {
        // Replace the existing chunk in place (keep its stored address key).
        // `merge_chunks` reconciles the two presence guards — the held chunk may
        // be conditional (a one-sided join arm) while an inhaled `chunk2` is not.
        Some(existing) => merge_chunks(ctx, existing.addr, &existing, &chunk2, &h1.region),
        None => chunk2,
    };
    with_room_for(ctx, &out, kind, chunk)
}
