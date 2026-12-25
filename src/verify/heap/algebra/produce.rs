//! Producing: adding a chunk to a heap, merging it with one already at its address, value agreement and the location axioms.

use num::BigRational;

use super::lookup::known_apart;
use super::perm::known_real;
use crate::verify::egraph::Id;
use crate::verify::{
    context::VerifyContext,
    heap::{Chunk, Heap, LocationKind, QuantChunk},
    lang::Symbolic,
};
use crate::vmir::{Amounts, Bound, Literal, Polarity};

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
/// Only the sum of the two amounts is bounded, as they are held at once.
///
/// # After a take that is recorded
///
/// Where `b` holds nothing the value is that of `a`, which may be from before the location was
/// given away and came back with another value in a third holder. So once something was taken
/// ([`Heap::takes_of`]) the sum gets the value that the location has now, from all holders in
/// `heap` and those that are to come `beside` them, which have to be all there are. It came in
/// with the newest of these (`heap::Valued`), and the sum is held since the earlier of the two
/// (`heap::Since`).
pub(super) fn merge_chunks(
    ctx: &mut VerifyContext<'_>,
    (heap, kind): (&Heap, &LocationKind),
    a: &Chunk,
    b: &Chunk,
    beside: &[&Chunk],
    pc_lits: &[(Id, Polarity)],
    ask: bool,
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
    if heap.takes_of(kind).is_empty() {
        return Chunk::sum(ctx, a, b, pc_lits, ask);
    }
    let (value, valued) = heap.view(pc_lits).current(ctx, kind, a.addr, beside);
    let [a, b] = [a, b].map(|c| c.revalued(valued, value.clone()));
    Chunk::sum(ctx, &a, &b, pc_lits, false)
}

/// `h` with `chunk`, and what its location allows ([`assume_room_at`]).
pub(super) fn with_room_for(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    chunk: Chunk,
) -> Heap {
    let addr = chunk.addr;
    let heap = h.with_chunk(kind, chunk);
    assume_room_for(ctx, &heap, kind, [addr]);
    heap
}

/// State what the locations of the single chunks `at` in `h` allow ([`assume_room_at`]).
pub(super) fn assume_room_for(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    at: impl IntoIterator<Item = Id>,
) {
    for addr in at {
        assume_room_at(ctx, h, kind, addr);
    }
    ctx.egraph.rebuild();
}

/// `h` with `set`, and what the location of each single chunk allows ([`assume_room_at`]).
pub(in crate::verify::heap) fn with_room_for_set(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    set: QuantChunk,
) -> Heap {
    let heap = h.with_qp_chunk(kind, set);
    let singles = h.chunks_of(kind).iter().map(|c| c.addr);
    assume_room_for(ctx, &heap, kind, singles);
    heap
}

/// State that all that `heap` holds at `addr` is no more than what a bounded location has.
/// `acc(x.f)` beside `acc(y.f)` is `x != y` that way, and beside a set `s` of locations it is
/// `!(x in s)`. An unbounded location (a predicate) allows everything.
///
/// Every amount counts under the presence of its holder: two chunks from the arms of
/// one `if` are never held at once (`failing/guarded_nonaliasing_two_arms.vpr`). What
/// an `unfolding` brings is held only where it is reached, which is the region of the
/// heap inside of it ([`Heap::region`]).
///
/// All that was taken has to be in `heap` already, and of what was given nothing has to be: a
/// part of the sum is no more than the sum.
///
/// Nothing is stated in a body whose amounts are per share ([`Amounts::PerShare`]). Who
/// uses it has the real amounts in a heap of its own.
fn assume_room_at(ctx: &mut VerifyContext<'_>, heap: &Heap, kind: &LocationKind, addr: Id) {
    let Bound::Bounded(b) = &kind.bound else {
        return;
    };
    if ctx.amounts == Amounts::PerShare {
        return;
    }
    if fits_by_numbers(ctx, heap, kind, addr, b) {
        return;
    }
    let limit = ctx.add(Symbolic::Lit(Literal::Real(b.clone())));
    let view = heap.view(&heap.region);
    let own = heap.chunk(kind, addr);
    let own = own.map(|chunk| view.amount_of(ctx, chunk));
    // If it is a number, the fact about the whole sum already says all about each pair.
    let own = own.filter(|&own| known_real(&ctx.egraph, own).is_none());
    let account = view.account_at(ctx, kind, addr);
    account.assume_room(ctx, limit, own);
}

/// Whether all that was given is no more than `limit`, wherever it is, as two halves. Then
/// nothing need be stated, and what the sets hold at `addr` need not be built.
fn fits_by_numbers(
    ctx: &VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    addr: Id,
    limit: &BigRational,
) -> bool {
    let singles = heap.chunks_of(kind).iter();
    let singles = singles.filter(|c| !known_apart(&ctx.egraph, c.addr, addr));
    let singles = singles.map(|c| Some(known_real(&ctx.egraph, c.amount_held().to_id())?.to_big()));
    let sets = heap.qp_chunks_of(kind).iter().map(|set| set.at_most(ctx));
    let most: Option<BigRational> = singles.chain(sets).sum();
    most.is_some_and(|most| most <= *limit)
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
    // `addr` with other chunks of the group by class, and that pairing needs one
    // chunk per class.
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
        let folded = merge_chunks(ctx, (&out, kind), &a, &b, &[], &h.region, false);
        out = with_room_for(ctx, &out.without_chunk(kind, b.addr), kind, folded);
    }
    out
}

/// `a` and `b` with every group consolidated (see [`consolidate_kind`]). Together, since
/// a fold in one group can put chunks of any other into one class, and the caller pairs
/// the chunks of `a` with those of `b`.
pub(in crate::verify::heap) fn consolidate_both(
    ctx: &mut VerifyContext<'_>,
    a: &Heap,
    b: &Heap,
) -> (Heap, Heap) {
    // An equality that was assumed makes two locations one only once the rules have run, and
    // after the join nobody need look at the location again.
    ctx.simplify();
    let (mut a, mut b) = (a.clone(), b.clone());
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
        Some(existing) => {
            let new = &chunk2;
            merge_chunks(ctx, (&out, kind), &existing, new, &[new], &h1.region, false)
        }
        None => chunk2,
    };
    with_room_for(ctx, &out, kind, chunk)
}
