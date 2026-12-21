//! Producing: adding a chunk to a heap, merging it with one already at its address, value agreement and the location axioms.

use crate::verify::egraph::Id;
use crate::verify::heap::cond::gate_bool_by_cube;
use crate::verify::heap::holder::Cell;
use crate::verify::{
    context::VerifyContext,
    heap::{
        Chunk, Heap, LocationKind,
        cond::{Lit, meet},
    },
    lang::Symbolic,
};
use crate::vmir::{Bound, Literal, Polarity};

/// Merge two fractional chunks at the same address. Decouples the operational
/// value pick from the declarative agreement axiom: `perm = p0 + p1`,
/// `value = (p0 > 0) ? v0 : v1` (intentionally asymmetric), and an assumed
/// `(p0 > 0 && p1 > 0) ==> (v0 == v1)`.
///
/// The assume is emitted by unioning the (desugared) implication with `true`, not
/// as an eager `union(v0, v1)`: with both fractions positive, saturation collapses
/// the implication to `v0 == v1` and `eq-true-union` fuses the values, erasing the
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
/// values of two chunks that are never held at the same time.
///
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
    // `Chunk::zip` compares the presences by canonical e-class (`Cube::same`): a
    // false negative is merely conservative — it takes the gated path, still
    // sound — but costs an `ite` per merge.
    // Neither amount is asked about: an inhale merges at once.
    let mut merged = Chunk::zip(ctx, a, b, |ctx, ca, cb| {
        Cell::sum(ctx, ca, cb, (false, false), pc_lits)
    });
    merged.addr = addr;
    merged
}

/// A share and the full condition under which it is held. Keeping them
/// together prevents a conditional share from ruling out aliases on a
/// path where the share is absent.
struct BoundedShare {
    group: lasso::Spur,
    addr: Id,
    bound: Id,
    amount: Id,
    guard: Vec<Lit>,
}

/// Bound each active amount, then rule out aliases whose combined shares
/// would exceed the location bound. Both facts also depend on the heap's
/// region and the holder's presence, even during a join.
pub(super) fn assume_location_axioms(ctx: &mut VerifyContext<'_>, h: &Heap) {
    let mut shares = Vec::new();
    for (kind, chunk) in h.entries() {
        let Bound::Bounded(bound) = &kind.bound else {
            continue;
        };
        let (perm, presence) = chunk.amount_and_presence();
        let Some(cube) = presence.within(ctx, &h.region) else {
            continue;
        };
        let bound = ctx.add(Symbolic::Lit(Literal::Real(bound.clone())));
        let addr = ctx.egraph.find(chunk.addr);
        // Keep one candidate per location. A gate has exactly one
        // nonzero arm. Pairing every arm of two joined permissions would
        // multiply the number of cases.
        let start = shares.len();
        perm.for_each_leaf_under(&mut |amount, arm| {
            let Some(guard) = meet(ctx, &cube, arm) else {
                return;
            };
            let le = expr!(ctx, not({ bound } < r { amount }));
            let fact = ctx.implication(le, guard.iter().rev().copied());
            let yes = expr!(ctx, true);
            ctx.union(fact, yes);
            shares.push(BoundedShare {
                group: kind.group,
                addr,
                bound,
                amount,
                guard,
            });
        });
        if shares.len() > start + 1 {
            shares.truncate(start);
        }
    }

    for (i, a) in shares.iter().enumerate() {
        for b in &shares[i + 1..] {
            if a.group != b.group {
                continue;
            }
            let Some(guard) = meet(ctx, &a.guard, &b.guard) else {
                continue;
            };
            let excess = expr!(ctx, { a.bound } < r({ a.amount } + r { b.amount }));
            let excess = gate_bool_by_cube(ctx, excess, &guard);
            // Compare whole addresses (including computed ones) in either
            // operand order. Off the joint guard, equality stays unconstrained.
            for (x, y) in [(a.addr, b.addr), (b.addr, a.addr)] {
                let eq = expr!(ctx, { x } == { y });
                let imp = expr!(ctx, if {excess} then false else {eq});
                ctx.union(eq, imp);
            }
        }
    }
    ctx.egraph.rebuild();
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
    pc_lits: &[(Id, Polarity)],
    retry_on_miss: bool,
) -> (Heap, Option<Chunk>) {
    // The whole group, not just the chunks at `addr`: the caller goes on to pair
    // `addr` with other chunks of the group by class (the consume ladder's alias
    // partners, its Σ-ite summary), and that pairing needs one chunk per class.
    let mut out = consolidate_kind(ctx, h, kind, pc_lits);
    let mut found = out.chunk_canon(ctx, kind, addr).cloned();
    // Retry-on-miss: the subtracted address may be a recipe-rebuilt snapshot spine
    // (`@addr(cons.0(f(.., Some(unwrap(proj_0(s))))))`) that only meets the held
    // chunk's address after the terminating reductions collapse the snapshot towers.
    // The reductions may merge other classes too, so the group is folded again.
    if found.is_none() && retry_on_miss {
        ctx.reduce();
        out = consolidate_kind(ctx, &out, kind, pc_lits);
        found = out.chunk_canon(ctx, kind, addr).cloned();
    }
    (out, found)
}

/// `h` with `kind`'s group **consolidated**: every set of single chunks whose
/// addresses are one e-class now is folded into one chunk, keyed by the first's
/// stored address.
///
/// A group is not kept consolidated: chunks are added under addresses that are
/// distinct classes then, and a union learned later (an aliasing fact, which any
/// saturation may apply) puts two of them into one class. They are then one
/// location: their amounts add and their values agree (`merge_chunks`).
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
    pc_lits: &[(Id, Polarity)],
) -> Heap {
    let chunks: Vec<Chunk> = h.chunks_of(kind).to_vec();
    // Snapshot the classes before folding: `merge_chunks` adds terms, and the
    // grouping must be the one the heap is consolidated against.
    let canons: Vec<Id> = chunks.iter().map(|c| ctx.egraph.find(c.addr)).collect();
    let mut folded = vec![false; chunks.len()];
    let mut out = h.clone();
    for i in 0..chunks.len() {
        if folded[i] {
            continue;
        }
        let mut acc: Option<Chunk> = None;
        for j in i + 1..chunks.len() {
            if folded[j] || canons[j] != canons[i] {
                continue;
            }
            folded[j] = true;
            out = out.without_chunk(kind, chunks[j].addr);
            // Keep the first chunk's stored address as the key; `merge_chunks`
            // folds in both presence guards.
            let a = acc.take().unwrap_or_else(|| chunks[i].clone());
            acc = Some(merge_chunks(ctx, a.addr, &a, &chunks[j], pc_lits));
        }
        if let Some(acc) = acc {
            out = out.with_chunk(kind, acc);
        }
    }
    out
}

/// `h` with every group consolidated (see [`consolidate_kind`]).
pub(in crate::verify::heap) fn consolidate(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    pc_lits: &[(Id, Polarity)],
) -> Heap {
    let kinds: Vec<LocationKind> = h.kinds().cloned().collect();
    kinds.iter().fold(h.clone(), |h, kind| {
        consolidate_kind(ctx, &h, kind, pc_lits)
    })
}

/// Heap addition for a single location chunk of kind `kind`.
pub(in crate::verify::heap) fn heap_union(
    ctx: &mut VerifyContext<'_>,
    h1: &Heap,
    kind: &LocationKind,
    chunk2: Chunk,
    pc_lits: &[(Id, Polarity)],
) -> Heap {
    let (mut out, existing) = find_chunk_consolidated(ctx, h1, kind, chunk2.addr, pc_lits, false);
    if let Some(existing) = existing {
        // Replace the existing chunk in place (keep its stored address key).
        // `merge_chunks` reconciles the two presence guards — the held chunk may
        // be conditional (a one-sided join arm) while an inhaled `chunk2` is not.
        let merged = merge_chunks(ctx, existing.addr, &existing, &chunk2, pc_lits);
        out = out.with_chunk(kind, merged);
    } else {
        out = out.with_chunk(kind, chunk2);
    }
    assume_location_axioms(ctx, &out);
    out
}
