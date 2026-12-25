//! Combining whole heaps: the join after a branch and the sum of two heaps held at once.

use super::*;
use crate::verify::egraph::Id;
use crate::verify::heap::holder::Holder;
use crate::verify::heap::interface::Value;
use crate::verify::heap::value::assert_no_recipe_walk;
use crate::verify::{
    context::VerifyContext,
    heap::{Chunk, Group, Heap, LocationKind, QuantChunk, Take},
};
use crate::vmir::Polarity;

/// Structural control-flow merge of two predecessor exit heaps at a binary join
/// (`HeapInst::Merge`). The reachability edge is carried as a **flat per-chunk
/// guard cube** relative to the join heap's `pc`, never in the amount (absence is
/// `¬guard`). Per location kind, per canonical address:
/// - **present on one arm only** ⇒ carry the chunk, flat-append the branch
///   literal to its guard (`cond+` for then, `cond−` for els). (`p_Case_j` ends as
///   `guard=[¬c0,¬c1,cⱼ], 1/1`.)
/// - **both arms, equal guard, congruent amount** ⇒ carry with that guard; the
///   branch literal drops (give-back / shared-prefix uplift). Value phi only if
///   the values differ.
/// - **both arms, equal guard, divergent amount** ⇒ a choice on `cond` in
///   the amount. Guard shared.
/// - **both arms, guards differ** ⇒ genuine `(cond∧g_t)∨(¬cond∧g_e)` disjunction,
///   not a flat cube: fall back to the gated `guard?perm:0` amount encoding
///   (rare).
///
/// The presence guard is reconstructed into the exact `guard?perm:0` obligation
/// **transiently at each consume site** (`Holder::gate`), so merges stay
/// flat while sufficiency/remainder keep the pre-hoist semantics. Runs only when
/// both arms are live, so an absent side is a genuine conditional footprint.
pub(in crate::verify::heap) fn merge_heaps(
    ctx: &mut VerifyContext<'_>,
    cond: Id,
    h_then: &Heap,
    h_els: &Heap,
    region: &[(Id, Polarity)],
) -> Heap {
    assert_no_recipe_walk(ctx, "a heap join");
    // Chunks are paired across the arms by address class, so each arm must hold
    // one chunk per class (`consolidate_both`): otherwise only the first of two
    // aliased chunks is paired and the other is dropped.
    let (h_then, h_els) = &consolidate_both(ctx, h_then, h_els);
    let mut out = Heap::empty_in(region);
    let mut on_both = Vec::new();
    let mut kinds: Vec<LocationKind> = h_then.kinds().cloned().collect();
    for k in h_els.kinds() {
        if !kinds.contains(k) {
            kinds.push(k.clone());
        }
    }
    for kind in &kinds {
        // Pair every class up front: joining two chunks adds terms, and a class
        // must not change between pairing one address and the next.
        let mut pairs: Vec<(Option<Chunk>, Option<Chunk>)> = Vec::new();
        let mut addrs: Vec<Id> = Vec::new();
        for c in h_then.chunks_of(kind).iter().chain(h_els.chunks_of(kind)) {
            let canon = ctx.egraph.find(c.addr);
            if !addrs.contains(&canon) {
                addrs.push(canon);
                pairs.push((
                    h_then.chunk_canon(ctx, kind, canon).cloned(),
                    h_els.chunk_canon(ctx, kind, canon).cloned(),
                ));
            }
        }
        for (ct, ce) in pairs {
            let chunk = match (ct, ce) {
                (Some(a), Some(b)) => {
                    // Same presence on both arms → kept, and the amounts are
                    // bare: congruent ⇒ one, divergent ⇒ a choice.
                    // Presences differ → a genuine disjunction: each folded
                    // into its amount, under `cond`.
                    let amounts = [&a, &b].map(|c| ctx.egraph.find(c.amount_held().to_id()));
                    let changed = a.since() != b.since()
                        || amounts[0] != amounts[1]
                        || !a.presence().same(ctx, b.presence());
                    let [a, b] = same_times(ctx, kind, [(h_then, a), (h_els, b)]);
                    let joined = Chunk::join(ctx, cond, &a, &b);
                    if changed {
                        on_both.push((kind, joined.clone()));
                    }
                    Some(joined)
                }
                (Some(a), None) => Some(a.under(ctx, (cond, Polarity::Positive))),
                (None, Some(b)) => Some(b.under(ctx, (cond, Polarity::Negative))),
                (None, None) => None,
            };
            if let Some(chunk) = chunk {
                out = out.with_chunk(kind, chunk);
            }
        }
    }
    for kind in &kinds {
        let arms = [h_then, h_els].map(|h| h.qp_chunks_of(kind));
        let same = |ctx: &VerifyContext<'_>, t: &QuantChunk, e: &QuantChunk| {
            t.stamp == e.stamp && t.presence().same(ctx, e.presence())
        };
        let sets = joined(ctx, cond, arms, same, |ctx, t, e| {
            let mut set = t.clone();
            set.value_map = Value::join(ctx, cond, &t.value_map, &e.value_map);
            set
        });
        let arms = [h_then, h_els].map(|h| h.takes_of(kind));
        let same = |ctx: &VerifyContext<'_>, t: &Take, e: &Take| {
            t.time == e.time && t.presence().same(ctx, e.presence())
        };
        let takes = joined(ctx, cond, arms, same, |_, t, _| t.clone());
        out = out.with_group(kind, |g| Group {
            sets: sets.into(),
            takes: takes.into(),
            ..g
        });
    }
    // Each arm stated what its permissions allow under its own condition. For what both
    // hold, and not as before the branch, it is stated once more, and then it is known
    // whichever arm was taken. That can make two addresses one (`b ? x : y` once `b` is
    // known), so it comes after the pairing. The heap built here only says which of them are
    // beside each other, and what was taken since they came.
    let mut beside = out.clone();
    for kind in &kinds {
        beside = beside.with_group(kind, |g| Group {
            takes: g.takes,
            ..Group::empty()
        });
    }
    on_both.into_iter().fold(beside, |h, (kind, chunk)| {
        with_room_for(ctx, &h, kind, chunk)
    });
    ctx.egraph.rebuild();
    out
}

/// What is there after a join on `cond` of two `arms`. After an entry came, only the value map
/// of a set changes. So what both arms have from before the branch is the same in both (`same`)
/// but for that, and is kept once (`both`). What only one has counts where that arm was taken.
fn joined<F: Clone>(
    ctx: &mut VerifyContext<'_>,
    cond: Id,
    [then, els]: [&[Holder<F>]; 2],
    same: impl Fn(&VerifyContext<'_>, &Holder<F>, &Holder<F>) -> bool,
    mut both: impl FnMut(&mut VerifyContext<'_>, &Holder<F>, &Holder<F>) -> Holder<F>,
) -> Vec<Holder<F>> {
    let mut els: Vec<&Holder<F>> = els.iter().collect();
    let mut out = Vec::new();
    for t in then {
        out.push(match els.iter().position(|e| same(ctx, t, e)) {
            Some(at) => both(ctx, t, els.remove(at)),
            None => t.under(ctx, (cond, Polarity::Positive)),
        });
    }
    out.extend(els.iter().map(|e| e.under(ctx, (cond, Polarity::Negative))));
    out
}

/// The chunks of one location in two arms, such that one chunk can stand for both. If they came
/// at different times and something was taken, there is no time at which the value of both came
/// in, so each gets the one that its location has now (see [`merge_chunks`]).
fn same_times(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    arms: [(&Heap, Chunk); 2],
) -> [Chunk; 2] {
    let [(h_then, a), (h_els, b)] = &arms;
    let same = (a.since(), a.valued()) == (b.since(), b.valued());
    if same || h_then.takes_of(kind).is_empty() && h_els.takes_of(kind).is_empty() {
        return arms.map(|(_, chunk)| chunk);
    }
    let current = arms.each_ref().map(|(heap, chunk)| {
        let region = &heap.region;
        heap.view(region).current(ctx, kind, chunk.addr, &[])
    });
    let newest = current[0].1.max(current[1].1);
    let [(value_then, _), (value_els, _)] = current;
    [
        a.revalued(newest, value_then),
        b.revalued(newest, value_els),
    ]
}

/// The **sum** of two heaps held simultaneously (`HeapInst::Union`).
///
/// Per location kind, per canonical address:
/// - **present in one heap only** — carried across unchanged.
/// - **present in both, equal guards** — one chunk with `perm = permₐ + perm_b`
///   under that shared guard.
/// - **present in both, guards differ** — the presence condition is a genuine
///   disjunction, which `Chunk.guard` (a flat cube) cannot express. Push both
///   presences into the *amounts* ([`Chunk::sum`]) and sum those, leaving
///   the merged chunk unguarded — the same fallback `merge_heaps` uses.
///
/// Dropping one side instead would be sound but asymmetric in `a`/`b`: at a loop
/// exit the two sides are the frame and the invariant's footprint, so discarding
/// either loses permission the program genuinely holds. `Heap::with_chunk`
/// replaces at a shared address, so summing here is what preserves the total.
///
/// # Values: only equate what is simultaneously held
///
/// Two chunks of one location agree **only where both are actually held**, i.e.
/// under their shared guard, if any, and `permₐ > 0 ∧ perm_b > 0`
/// ([`Chunk::sum`]). Collapsing the values outright (`ctx.union`)
/// whenever the addresses match was unsound: `heap_subtract` keeps a chunk whose
/// remainder the terms do not show to be zero, justified by a zero-permission chunk
/// being inert. Reading such a chunk's **value** is exactly what breaks that
/// inertness. With a conditional invariant footprint the frame's residual is
/// `b ? 0 : 1/1`, so the stale pre-loop value survived here and was fused with the
/// loop's havoc'd symbol — erasing the havoc on the branch where the loop ran.
/// See `tests/cases/failing/loops/cond_inv_frame_value.vpr`; Silicon rejects it.
///
/// So the equality is earned, not assumed:
/// - **both fractions provably positive** — the values are equal where the guard
///   holds; with no guard and no path condition that is `ctx.union`, collapsing
///   the classes.
///   This is the common case (`half_perm_frame`, `peano_frame`), where the
///   agreement is genuinely load-bearing: it carries a value established before a
///   loop across a cut whose invariant never mentions it. [`prove_perm_positive`]
///   settles literal fractions without a prove call.
/// - **otherwise** — [`joint_value`]: `permₐ > 0 ? valueₐ : value_b`, plus the
///   guarded equality, which still fuses the two once saturation establishes both
///   fractions positive.
///
/// A take from chunks that alias only under the pc goes by the same rule
/// (`Shares::value`): unioning outright would claim `x.f == y.f` on the path where
/// `x != y`.
pub(in crate::verify::heap) fn union_heaps(
    ctx: &mut VerifyContext<'_>,
    a: &Heap,
    b: &Heap,
    pc_lits: &[(Id, Polarity)],
) -> Heap {
    assert_no_recipe_walk(ctx, "a heap sum");
    // Chunks of `b` are paired with `a`'s by address class, so both must hold one
    // chunk per class (`consolidate_both`), and the pairs are fixed before any sum adds
    // terms. Two chunks of `b` that meet one of `a`'s (their classes merged by
    // an earlier sum) both add to it: it is read back from `out`, by key.
    let (a, b) = &consolidate_both(ctx, a, b);
    let pairs: Vec<(LocationKind, Chunk, Option<Id>)> = b
        .entries()
        .map(|(kind, cb)| {
            let at = a.chunk_canon(ctx, kind, cb.addr).map(|ca| ca.addr);
            (kind.clone(), cb.clone(), at)
        })
        .collect();
    let mut out = a.clone();
    // First what is not paired: the values of the chunks are resolved from everybody.
    for kind in b.kinds() {
        let (sets, takes) = (b.qp_chunks_of(kind), b.takes_of(kind));
        out = out.with_group(kind, |g| Group {
            sets: g.sets.iter().chain(sets).cloned().collect(),
            takes: g.takes.iter().chain(takes).cloned().collect(),
            ..g
        });
    }
    for (i, (kind, cb, at)) in pairs.iter().enumerate() {
        let Some(ca) = at.and_then(|at| out.chunk(kind, at).cloned()) else {
            out = out.with_chunk(kind, cb.clone());
            continue;
        };
        // Whether each amount is positive is asked here, unlike at an inhale: a loop
        // under a path condition meets this on every exit.
        let left = pairs[i..].iter().filter(|(of, ..)| of == kind);
        let left: Vec<&Chunk> = left.map(|(_, chunk, _)| chunk).collect();
        let merged = merge_chunks(ctx, (&out, kind), &ca, cb, &left, pc_lits, true);
        out = out.with_chunk(kind, merged);
    }
    ctx.egraph.rebuild();
    // Each heap has stated what it allows by itself. What one of them has together with the
    // other is at a single chunk of `a`, or at one of `b` where `a` has a set.
    for kind in b.kinds() {
        let beside_sets = b.chunks_of(kind).iter();
        let beside_sets = beside_sets.filter(|_| !a.qp_chunks_of(kind).is_empty());
        let singles = a.chunks_of(kind).iter().chain(beside_sets);
        assume_room_for(ctx, &out, kind, singles.map(|c| c.addr));
    }
    out
}
