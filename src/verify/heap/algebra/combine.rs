//! Combining whole heaps: the join after a branch and the sum of two heaps held at once.

use super::*;
use crate::dhash::HashSet;
use crate::verify::egraph::{Id, Node};
use crate::verify::heap::QuantChunk;
use crate::verify::heap::agree::joint_value;
use crate::verify::heap::amount::{assume_restored, assume_sets_agree};
use crate::verify::heap::cond::contains;
use crate::verify::heap::holder::{Debit, Holder, SetBody};
use crate::verify::heap::interface::Value;
use crate::verify::heap::quantified_permissions::{
    assume_inverses, holds_throughout, qp_perm_at, set_within_set,
};
use crate::verify::heap::value::{Map, assert_no_recipe_walk};
use crate::verify::origin::Obligation;
use crate::verify::{
    context::{Effort, VerifyContext},
    heap::{Chunk, ChunkPerm, Cube, Heap, LocationKind, Taken},
    lang::Symbolic,
};
use crate::vmir::Type;
use crate::vmir::{BinOp, Literal, Polarity};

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
    // Chunk sets: each counts where its arm was taken. One that both arms hold is one
    // set again.
    let kinds = h_then.kinds().chain(h_els.kinds()).collect::<HashSet<_>>();
    for kind in kinds {
        for (arm, taken) in [(h_then, Polarity::Positive), (h_els, Polarity::Negative)] {
            for set in arm.qp_chunks_of(kind) {
                if set.presence_within(ctx, &[(cond, taken)]).is_some() {
                    out = out.with_qp_chunk(kind, set.under(ctx, (cond, taken)));
                }
            }
        }
        while let Some((fused, set)) = fuse_sets(ctx, &out, kind) {
            held_on_both = with_room_for_set(ctx, &held_on_both, kind, set);
            out = fused;
        }
    }
    ctx.egraph.rebuild();
    out
}

/// `heap` with one chunk set for two that are the same quantified permission
/// ([`QuantChunk::id`]), one held where a condition is true and one where it is
/// false, and that set. `None` when no two of `kind` are, or none that can be [`fuse`]d.
///
/// Two halves of one quantified permission have equal ids. After a branch each is paired
/// with itself, and not with the other half. A function that has read one of them on one
/// side keeps its result then.
fn fuse_sets(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
) -> Option<(Heap, QuantChunk)> {
    let sets = heap.qp_chunks_of(kind);
    let ids: Vec<_> = sets.iter().map(|set| set.id(ctx)).collect();
    let mut pairs: Vec<_> = (0..sets.len())
        .flat_map(|j| (0..j).map(move |i| (i, j)))
        .filter(|&(i, j)| ids[i] == ids[j])
        .collect();
    pairs.sort_by_key(|&(i, j)| sets[i].inhale != sets[j].inhale);
    for (i, j) in pairs {
        let (x, y) = (&sets[i], &sets[j]);
        let Some(((cond, held), both)) = x.presence().opposite(ctx, y.presence()) else {
            continue;
        };
        let (t, e) = match held {
            Polarity::Positive => (x, y),
            Polarity::Negative => (y, x),
        };
        let Some(set) = fuse(ctx, cond, t, e, both) else {
            continue;
        };
        let heap = heap.with_qp_chunk_replaced(kind, i, set.clone());
        return Some((heap.with_qp_chunk_removed(kind, j), set));
    }
    None
}

/// The set that is `t` where `cond` holds and `e` elsewhere, which are the same
/// quantified permission, and is held under `presence`, as both are. A take that both
/// record (equal ids) is kept as it is. One that only one records was made there or
/// given back on the other side, and is kept under the condition of its side. Differing
/// value maps (a write on one side) join as `cond ? t's : e's` ([`Value::join`]).
///
/// `None` when the conditions under which the two were inhaled are together no cube:
/// their body was evaluated there and nowhere else, and its calls are defined there and
/// nowhere else ([`Captures::guards`]). That is less than where the set is held: after
/// `inhale b ==> S` it is held everywhere, with nothing where `b` is false.
///
/// [`Captures::guards`]: crate::verify::heap::interface::Captures::guards
fn fuse(
    ctx: &mut VerifyContext<'_>,
    cond: Id,
    t: &QuantChunk,
    e: &QuantChunk,
    presence: Cube,
) -> Option<QuantChunk> {
    let calls_under =
        |ctx: &_, set: &QuantChunk| Some(Cube::from(set.pc.within(ctx, &set.caps.guards)?));
    let (t_calls, e_calls) = (calls_under(ctx, t)?, calls_under(ctx, e)?);
    // Only one of the two may have `a in s` in front of it in its contract.
    let pc = t.pc.or_known(ctx, &e.pc)?;
    let calls = t_calls.or_known(ctx, &e_calls)?;
    let mut body = SetBody::clone(t);
    let beyond = calls.iter().filter(|&&lit| !contains(ctx, &pc, lit));
    body.caps.guards = beyond.copied().collect();
    let one_has = |ctx: &_, cube: &Cube, t: &Cube, e: &Cube| cube.same(ctx, t) || cube.same(ctx, e);
    if !one_has(ctx, &pc, &t.pc, &e.pc) || !one_has(ctx, &calls, &t_calls, &e_calls) {
        assume_inverses(ctx, &t.q, &body.caps, &pc).expect("the set was evaluated on both sides");
    }
    let same = |ctx: &VerifyContext<'_>, x: &Debit, y: &Debit| {
        x.id == y.id && x.presence().same(ctx, y.presence())
    };
    let mut taken = Vec::new();
    for x in t.taken.iter() {
        let kept = e.taken.iter().any(|y| same(ctx, x, y));
        taken.push(if kept {
            x.clone()
        } else {
            x.under(ctx, (cond, Polarity::Positive))
        });
    }
    for y in e.taken.iter() {
        if !t.taken.iter().any(|x| same(ctx, x, y)) {
            taken.push(y.under(ctx, (cond, Polarity::Negative)));
        }
    }
    let value_map = Value::join(ctx, cond, &t.value_map, &e.value_map);
    body.pc = pc;
    body.taken = taken.into();
    body.value_map = value_map;
    Some(Holder::held_under(presence, body))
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

    for kind in b.kinds() {
        for set in b.qp_chunks_of(kind) {
            out = with_room_for_set(ctx, &out, kind, set.clone());
        }
    }
    // At a loop exit the frame gets back what the head took.
    let out = settle_all(ctx, &out);
    ctx.egraph.rebuild();
    out
}

/// `heap` with what its chunk sets of `kind` gave away, and is held again, back in
/// them, so the next take finds them as the last one did. Until then it is a holder
/// beside the set.
///
/// What a holder of the same location has is subtracted from what was taken there, or
/// the other way round if it has more ([`without`]). A whole set has to be the same
/// quantified permission ([`QuantChunk::id`]). Both have to be there under the same
/// condition. All of this is compared, not proven.
pub(in crate::verify::heap) fn settle(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
) -> Heap {
    let sets = heap.qp_chunks_of(kind);
    let took = sets.iter().any(|set| !set.taken.is_empty());
    if sets.len() < 2 && !took {
        return heap.clone();
    }
    if took {
        // What a postcondition says is equal has to be one class to compare as one.
        ctx.saturate();
    }
    let mut out = consolidate_kind(ctx, heap, kind);
    // A certificate names what its slots hold, one by one.
    if ctx.recipe.is_none() {
        while let Some((fused, _)) = fuse_sets(ctx, &out, kind) {
            out = fused;
        }
        let mut restored = false;
        // The values that meet may be addresses of other holders.
        while let Some(settled) = give_back(ctx, &out, kind) {
            out = consolidate_kind(ctx, &settled, kind);
            restored = true;
        }
        if restored {
            for set in out.qp_chunks_of(kind) {
                with_room_for_set(ctx, &out, kind, set.clone());
            }
        }
    }
    out
}

/// `heap` with one take of a set back in it, if there is one ([`settle`]).
fn give_back(ctx: &mut VerifyContext<'_>, heap: &Heap, kind: &LocationKind) -> Option<Heap> {
    let sets = heap.qp_chunks_of(kind).iter().enumerate();
    let takes = sets.flat_map(|(i, set)| (0..set.taken.len()).map(move |k| (i, k)));
    for (i, k) in takes {
        let settled = give_back_location(ctx, heap, kind, i, k)
            .or_else(|| give_back_set(ctx, heap, kind, i, k));
        if settled.is_some() {
            return settled;
        }
    }
    None
}

/// [`give_back`] of the `k`th take of the `i`th set, if that is a location.
fn give_back_location(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    i: usize,
    k: usize,
) -> Option<Heap> {
    // The heap is there only in its region, so what holds there holds of it.
    let pc = &heap.region[..];
    let set = &heap.qp_chunks_of(kind)[i];
    let take = &set.taken[k];
    let Taken::Single { addr, perm } = &take.what else {
        return None;
    };
    // One location by a condition of the region is not one class.
    let mut chunks = heap.chunks_of(kind).iter();
    let chunk = heap
        .chunk_canon(ctx, kind, *addr)
        .or_else(|| chunks.find(|c| same_under(ctx, pc, c.addr, *addr)))?;
    let took = set.gate_under(ctx, pc, take.gate_under(ctx, pc, perm.clone()));
    let took = took.to_id(ctx);
    let given = chunk.perm_under(ctx, pc);
    let given_held = given.is_held(ctx);
    let given = given.to_id(ctx);
    // What came back is subtracted from what was taken. If it is more, that is left with
    // the holder.
    let (open, over) = match without(ctx, pc, took, given) {
        Some(open) => (open, ChunkPerm::Zero),
        None => (ChunkPerm::Zero, without(ctx, pc, given, took)?),
    };
    // The value is that of two holders of one location: the set may have kept a
    // share, and on some path nothing was taken or came back.
    let map = Map(kind);
    let old = map.read_at(ctx, set.value_map.id, chunk.addr);
    let kept = qp_perm_at(ctx, set, chunk.addr)
        .expect("the set was evaluated here when it gave the location away");
    let (sum, asked) = (PermSum::of(&kept), Obligation::PermPositive);
    let known = prove_perm_positive(ctx, &sum, pc, Effort::Probe, asked);
    let kept = (kept.is_held(ctx), old);
    let back = (given_held, chunk.stored_value());
    let value = joint_value(ctx, kept, back, (known, false), pc);
    let mut rest = set.without_taken(k);
    if ctx.egraph.find(value) != ctx.egraph.find(old) {
        rest.value_map = set.value_map.written(ctx, &map, chunk.addr, value);
    }
    if !open.is_zero(ctx) {
        let what = Taken::Single {
            addr: *addr,
            perm: open,
        };
        rest = rest.with_taken_by(ctx, take, what);
    }
    let heap = if over.is_zero(ctx) {
        heap.without_chunk(kind, chunk.addr)
    } else {
        heap.with_chunk(kind, chunk.map_perm(|_| over))
    };
    Some(heap.with_qp_chunk_replaced(kind, i, rest))
}

/// `amount` without `part`, both under `pc`: nothing if they are equal, the difference of
/// two numbers, or the other summand if `part` is one of `amount`. `None` unless that is
/// known not to be negative.
fn without(
    ctx: &mut VerifyContext<'_>,
    pc: &[(Id, Polarity)],
    amount: Id,
    part: Id,
) -> Option<ChunkPerm> {
    if same_under(ctx, pc, amount, part) {
        return Some(ChunkPerm::Zero);
    }
    let left = if let (Some(amount), Some(part)) = (known_real(ctx, amount), known_real(ctx, part))
    {
        ctx.add(Symbolic::Lit(Literal::Real(amount - part)))
    } else {
        let is_part = |x| ctx.egraph.find(x) == ctx.egraph.find(part);
        ctx.egraph.members(amount).find_map(|node| match node {
            Node::Bin(BinOp::AddR, [x, y]) if is_part(x) => Some(y),
            Node::Bin(BinOp::AddR, [x, y]) if is_part(y) => Some(x),
            _ => None,
        })?
    };
    perm_known_positive(ctx, left).then(|| ChunkPerm::leaf(left))
}

/// Whether `a` and `b` are one class, or `pc` has the condition that they are equal.
fn same_under(ctx: &VerifyContext<'_>, pc: &[(Id, Polarity)], a: Id, b: Id) -> bool {
    let find = |x| ctx.egraph.find(x);
    let same = [find(a), find(b)];
    let says_so = |node| match node {
        Node::Bin(BinOp::Eq, [x, y]) => {
            let sides = [find(x), find(y)];
            sides == same || sides == [same[1], same[0]]
        }
        _ => false,
    };
    same[0] == same[1]
        || pc.iter().any(|&(lit, polarity)| {
            polarity == Polarity::Positive && ctx.egraph.members(lit).any(says_so)
        })
}

/// [`give_back`] of the `k`th take of the `i`th set, if that is a whole set.
fn give_back_set(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    i: usize,
    k: usize,
) -> Option<Heap> {
    let pc = &heap.region[..];
    let sets = heap.qp_chunks_of(kind);
    let set = &sets[i];
    let region = set.taken[k].as_set()?;
    let under = region.presence_within(ctx, pc)?;
    let j = sets.iter().position(|y| {
        let y_under = y.presence_within(ctx, pc);
        y.taken.is_empty()
            && y.id(ctx) == region.id(ctx)
            && y_under.is_some_and(|y| Cube::from(y).same(ctx, &under))
    })?;
    let new = sets[j].value_map.id;
    let mut whole = set.without_taken(k);
    let evaluated = "both sets were evaluated when one was taken from the other";
    // `exhale b ==> S` is recorded everywhere, and takes nothing where `b` is false. So
    // the set may be held only under `b`, as long as it has room for all that comes back.
    // Asked of what came back, wherever that is held: what was taken knows only the path
    // it was taken on, and the set can be gone on another.
    let asks = WildcardAsks::ItsAmount;
    if !set.present_under(ctx, &under)
        && !set_within_set(ctx, &sets[j], pc, &whole, asks, Effort::Probe).expect(evaluated)
    {
        return None;
    }
    if ctx.egraph.find(new) != ctx.egraph.find(whole.value_map.id) {
        if holds_throughout(ctx, set, &region, pc).expect(evaluated) {
            assume_sets_agree(ctx, kind, set, &sets[j], pc).expect(evaluated);
        } else {
            let ty = Type::ValueMap(Box::new(kind.addr_type()));
            whole.value_map = Value::plain(ctx.fresh_symbolic_value(ty));
            let map = whole.value_map.id;
            assume_restored(ctx, kind, map, set, &region, new, pc).expect(evaluated);
        }
    }
    let settled = heap.with_qp_chunk_replaced(kind, i, whole);
    Some(settled.with_qp_chunk_removed(kind, j))
}
