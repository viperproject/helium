//! Combining whole heaps: the join after a branch and the sum of two heaps held at once.

use super::*;
use crate::dhash::HashSet;
use crate::verify::egraph::Id;
use crate::verify::heap::QuantChunk;
use crate::verify::heap::cond::Cube;
use crate::verify::heap::holder::Debit;
use crate::verify::heap::interface::Value;
use crate::verify::heap::quantified_permissions::same_footprint;
use crate::verify::heap::value::assert_no_recipe_walk;
use crate::verify::{
    context::{Effort, VerifyContext},
    heap::{Chunk, Heap, LocationKind},
};
use crate::vmir::Polarity;
use crate::vmir::Type;
use std::rc::Rc;

/// Structural control-flow merge of two predecessor exit heaps at a binary join
/// (`HeapInst::Merge`). The reachability edge is carried as a **flat per-chunk
/// guard cube** relative to the join heap's `pc`, never a `?:0` `Select` tower —
/// so the amount stays a guard-free `Leaf` and no `0` leaf is ever built (absence
/// is `¬guard`). Per location kind, per canonical address:
/// - **present on one arm only** ⇒ carry the chunk, flat-append the branch
///   literal to its guard (`cond+` for then, `cond−` for els). No `Select`, no
///   `0` leaf, depth stays 0. (`p_Case_j` ends as `guard=[¬c0,¬c1,cⱼ], 1/1`.)
/// - **both arms, equal guard, congruent amount** ⇒ carry with that guard; the
///   branch literal drops (give-back / shared-prefix uplift). Value phi only if
///   the values differ.
/// - **both arms, equal guard, divergent amount** ⇒ a single-level `Select` on
///   `cond` in the amount (genuine perm divergence, per-leaf prove). Guard shared.
/// - **both arms, guards differ** ⇒ genuine `(cond∧g_t)∨(¬cond∧g_e)` disjunction,
///   not a flat cube: fall back to the gated `guard?perm:0` amount encoding
///   (rare — counted via `MergeTrace`).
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
                    // bare: congruent ⇒ one, divergent ⇒ a single Select.
                    // Presences differ → a genuine disjunction: each folded
                    // into its amount, under `cond`.
                    if !a.presence().same(ctx, b.presence()) {
                        crate::verify::heap::MergeTrace::bump_zero();
                    }
                    let joined = Chunk::join(ctx, cond, &a, &b);
                    on_both.push((kind, joined.clone()));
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
    // Each arm stated what its permissions allow under its own condition. For what both
    // hold it is stated once more, and then it is known whichever arm was taken. That can
    // make two addresses one (`b ? x : y` once `b` is known), so it comes after the
    // pairing. `held_on_both` is only for this: the single chunks first, so that each set
    // meets all of them.
    let mut held_on_both = on_both
        .into_iter()
        .fold(Heap::empty_in(region), |h, (kind, chunk)| {
            with_room_for(ctx, &h, kind, chunk)
        });
    // Chunk sets: one held on both arms is kept once (see `merge_sets`).
    let kinds = h_then.kinds().chain(h_els.kinds()).collect::<HashSet<_>>();
    for kind in kinds {
        let sets = merge_sets(
            ctx,
            cond,
            h_then.qp_chunks_of(kind),
            h_els.qp_chunks_of(kind),
        );
        for (set, both) in sets {
            if both {
                held_on_both = with_room_for_set(ctx, &held_on_both, kind, set.clone());
            }
            out = out.with_qp_chunk(kind, set);
        }
    }
    ctx.egraph.rebuild();
    out
}

/// The chunk sets of one kind after a join of `then` and `els` on `cond`.
///
/// A set held on both arms is two copies of one inhale: they share their
/// `origin`. Such a pair is kept once ([`merge_set`]). A set held on one arm
/// only counts where that arm was taken: its guard gets the arm's literal. Each comes
/// with whether both arms hold it.
fn merge_sets(
    ctx: &mut VerifyContext<'_>,
    cond: Id,
    then: &[QuantChunk],
    els: &[QuantChunk],
) -> Vec<(QuantChunk, bool)> {
    let mut els_left: Vec<Option<&QuantChunk>> = els.iter().map(Some).collect();
    let mut out = Vec::new();
    for t in then {
        let partner = els_left
            .iter_mut()
            .find(|e| {
                e.is_some_and(|e| e.origin == t.origin && e.presence().same(ctx, t.presence()))
            })
            .and_then(Option::take);
        out.push(match partner {
            Some(e) => (merge_set(ctx, cond, t, e), true),
            None => (t.under(ctx, (cond, Polarity::Positive)), false),
        });
    }
    for e in els_left.into_iter().flatten() {
        out.push((e.under(ctx, (cond, Polarity::Negative)), false));
    }
    out
}

/// One set from its copies `t` (then-arm) and `e` (else-arm). The copies share the exhales
/// recorded before the branch, which have equal ids. But one that was given back on some paths
/// of an arm ([`give_back`]) counts only on the other paths there. So an entry is shared only if
/// its id and its condition are the same in both, and the rest is kept under its arm's literal.
/// Differing value maps (a write on an arm) join as `cond ? t's : e's` ([`Value::join`]).
fn merge_set(ctx: &mut VerifyContext<'_>, cond: Id, t: &QuantChunk, e: &QuantChunk) -> QuantChunk {
    assert!(
        t.presence().same(ctx, e.presence()),
        "two copies of one chunk set reach a join under different guards"
    );
    let shared = t
        .taken
        .iter()
        .zip(e.taken.iter())
        .take_while(|(a, b)| a.id == b.id && a.presence().same(ctx, b.presence()))
        .count();
    let taken: Rc<[Debit]> = if shared == t.taken.len() && shared == e.taken.len() {
        t.taken.clone()
    } else {
        let then_only = t.taken[shared..]
            .iter()
            .map(|x| x.under(ctx, (cond, Polarity::Positive)));
        let then_only: Vec<Debit> = then_only.collect();
        let els_only: Vec<Debit> = e.taken[shared..]
            .iter()
            .map(|x| x.under(ctx, (cond, Polarity::Negative)))
            .collect();
        t.taken[..shared]
            .iter()
            .cloned()
            .chain(then_only)
            .chain(els_only)
            .collect()
    };
    let value_map = Value::join(ctx, cond, &t.value_map, &e.value_map);
    let mut out = t.clone();
    out.taken = taken;
    out.value_map = value_map;
    out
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
/// remainder it merely *failed to const-fold* to zero (see `perm_all_zero` — a
/// fold, not a prove, for cost reasons), justified by a zero-permission chunk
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
///   decides it per leaf, so a join `Select` never materializes, and its
///   `known_real` fast path settles literal fractions without a prove call.
/// - **otherwise** — [`joint_value`]: `permₐ > 0 ? valueₐ : value_b`, plus the
///   guarded equality, which still fuses the two once saturation establishes both
///   fractions positive.
///
/// The pc-alias consume path states the same rule for the same reason (see
/// [`heap_subtract_pc_aliased`]): unioning outright would claim `x.f == y.f` on
/// the path where `x != y`.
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
    for (kind, cb, at) in pairs {
        let kind = &kind;
        let cb = &cb;
        let Some(ca) = at.and_then(|at| out.chunk(kind, at).cloned()) else {
            out = with_room_for(ctx, &out, kind, cb.clone());
            continue;
        };
        // Whether each amount is positive is asked here, unlike at an inhale: a loop
        // under a path condition meets this on every exit.
        let merged = Chunk::sum(ctx, &ca, cb, pc_lits, true);
        out = with_room_for(ctx, &out, kind, merged);
    }

    // Chunk sets (`out` already holds a's). A set given back to the one it
    // was taken from cancels that take ([`give_back`]): at a loop exit the
    // frame's set took the invariant's at the head, and the invariant hands it
    // back. Every other set is kept as is.
    for kind in b.kinds() {
        for set in b.qp_chunks_of(kind) {
            let mut hit = None;
            for (j, held) in out.qp_chunks_of(kind).iter().enumerate() {
                if let Some(c) = give_back(ctx, kind, set, held, pc_lits)
                    .or_else(|| give_back(ctx, kind, held, set, pc_lits))
                {
                    hit = Some((j, c));
                    break;
                }
            }
            let (beside, set) = match hit {
                Some((j, c)) => (out.with_qp_chunk_removed(kind, j), c),
                None => (out, set.clone()),
            };
            out = with_room_for_set(ctx, &beside, kind, set);
        }
    }
    ctx.egraph.rebuild();
    out
}

/// `x` with `y` given back, or `None` when `y` is not something `x` gave away.
///
/// It is when `x` recorded taking a set with `y`'s footprint (same body and
/// captures) and nothing was taken from `y` since. Then `x` without that take
/// holds what both held, where all three are there. So `pc` has to entail the presence
/// of `y` and of the take. That of `x` only has to follow where `y` was inhaled: elsewhere
/// `y` holds nothing, and nothing is given back. The values of the result are
/// `y`'s inside the taken region (they may have changed while `x` did not hold
/// it) and `x`'s elsewhere: `y`'s map when the region is all of `x`, `x`'s when
/// the two maps are already one, and otherwise a fresh map defined once,
/// quantified, by [`assume_restored`](crate::verify::heap::amount::assume_restored).
fn give_back(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    x: &QuantChunk,
    y: &QuantChunk,
    pc: &[(Id, Polarity)],
) -> Option<QuantChunk> {
    // Probes: asked of every pair of sets in both directions, and a `false`
    // only keeps `y` beside `x` instead of cancelling the take.
    let there = |ctx: &mut _, presence: &Cube| presence.holds_under(ctx, pc, Effort::Probe);
    if x.taken.is_empty() || !y.taken.is_empty() {
        return None;
    }
    let inhaled = [pc, &y.pc].concat();
    if !there(ctx, y.presence()) || !x.presence().holds_under(ctx, &inhaled, Effort::Probe) {
        return None;
    }
    // The newest: usually the one that a loop took at its head. Then `x` is as it was before
    // the loop, and a join finds the same exhales in both arms.
    let k = x.taken.iter().rposition(|t| match t.as_set() {
        Some(s) => there(ctx, s.presence()) && same_footprint(ctx, &s, y, Effort::Probe),
        None => false,
    })?;
    let region = x.taken[k].as_set().expect("matched a taken set above");
    let mut taken = x.taken.to_vec();
    taken.remove(k);
    let mut own = x.clone();
    own.taken = Rc::from([]);
    let value_map = if ctx.egraph.find(x.value_map.id) == ctx.egraph.find(y.value_map.id) {
        x.value_map.clone()
    } else if same_footprint(ctx, &own, &region, Effort::Probe) {
        // `x` gave all it was inhaled with: every value it can name is `y`'s,
        // and outside its domain its map is never read. No map to define,
        // which also keeps the map whole where it leaves as a snapshot.
        y.value_map.clone()
    } else {
        let addr = Type::Addr {
            group: kind.group,
            value: Box::new(kind.value.clone()),
            bound: kind.bound.clone(),
        };
        let map = ctx.fresh_symbolic_value(Type::ValueMap(Box::new(addr)));
        let restored = crate::verify::heap::amount::Restored {
            map,
            region: &region,
            kept: x,
            new: y.value_map.id,
            old: x.value_map.id,
        };
        crate::verify::heap::amount::assume_restored(ctx, kind, &restored, pc)
            .expect("a given-back set's amounts are built from sets already held");
        Value::plain(map)
    };
    let mut out = x.clone();
    out.taken = taken.into();
    out.value_map = value_map;
    Some(out)
}
