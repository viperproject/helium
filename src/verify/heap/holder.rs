//! What a heap holds: single chunks ([`Chunk`]) and quantified chunk sets
//! ([`QuantChunk`]), both a [`Holder`] — a body under a **presence** cube.
//!
//! Presence is the condition, relative to the heap's region, under which the
//! holder is held at all. It is private to this module, and so is a single
//! chunk's amount: the two are only meaningful together, and reading the
//! amount without its presence reports a conditionally-held chunk as fully held
//! (`tests/cases/failing/guarded_nonaliasing_two_arms.vpr`,
//! `guarded_merge_chunks.vpr`). Everything outside reads an amount through a
//! method that has folded the presence in, or keeps it attached:
//!
//! | need                                   | method                        |
//! |----------------------------------------|-------------------------------|
//! | the amount held                        | [`Chunk::gated_perm`]         |
//! | the two apart (`view::Share`)          | [`Chunk::amount_held`]        |
//! | a new amount, same presence            | [`Chunk::map_perm`]           |
//! | two chunks at one address combined     | [`Chunk::sum`], [`Chunk::join`] |
//! | a chunk set's amount at an address     | [`Holder::gate`]              |
//!
//! A chunk's amount, the recipe of its positivity and its value travel as one
//! [`Cell`], and every way two of them combine is a `Cell` operation
//! ([`Cell::join`], [`Cell::sum`]). Only the [`Chunk`] operations of the same
//! names call them, because a cell does not say under which presence it is held.
//!
//! This module is a leaf on purpose: Rust privacy is per module *and its
//! descendants*, so the private fields are private to everything else in the
//! heap too.

use crate::verify::egraph::Id;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::heap::algebra::{PermSum, perm_add, prove_perm_positive, settled};
use crate::verify::heap::cond::{Cube, Lit};
use crate::verify::heap::interface::{HeldRecipe, Value};
use crate::verify::heap::value::{Scalar, Sum, held_sum};
use crate::verify::heap::{ChunkPerm, Since, Stamp, Valued};
use crate::vmir;

/// A body held under a presence cube. Derefs to the body, which never holds an
/// ungated amount in a public field.
#[derive(Debug, Clone)]
pub(crate) struct Holder<F> {
    /// The branch literals under which this is held, relative to the heap's
    /// region: empty when it was produced in the region's own block, extended
    /// per join by `merge_heaps` (the arm's literal) and per out-of-region use
    /// by [`crate::verify::heap::Heap::at`].
    presence: Cube,
    body: F,
}

impl<F> Deref for Holder<F> {
    type Target = F;
    fn deref(&self) -> &F {
        &self.body
    }
}

impl<F> DerefMut for Holder<F> {
    fn deref_mut(&mut self) -> &mut F {
        &mut self.body
    }
}

impl<F: Clone> Holder<F> {
    /// `body`, held wherever its heap is.
    pub(super) fn unconditional(body: F) -> Self {
        Holder {
            presence: Cube::empty(),
            body,
        }
    }

    /// The cube this is held under. Reading it alone is fine; it is the amount
    /// that must not be read without it.
    pub(super) fn presence(&self) -> &Cube {
        &self.presence
    }

    /// This holder, held only where `lit` also holds: a join arm's literal, or
    /// a region literal an out-of-region use does not establish.
    pub(super) fn under(&self, ctx: &VerifyContext<'_>, lit: Lit) -> Self {
        Holder {
            presence: self.presence.with(ctx, lit),
            body: self.body.clone(),
        }
    }

    /// `pc ∧ presence`, the cube this is actually held under in a state with
    /// path condition `pc`; `None` when the two are disjoint and it is not held
    /// there at all.
    pub(super) fn presence_within(&self, ctx: &VerifyContext<'_>, pc: &[Lit]) -> Option<Vec<Lit>> {
        self.presence.within(ctx, pc)
    }

    /// `body`, held exactly where this is: a record derived from this holder
    /// (what an exhale of it took) that must count only where it does.
    pub(super) fn with_body<G>(&self, body: G) -> Holder<G> {
        Holder {
            presence: self.presence.clone(),
            body,
        }
    }

    /// `presence ? perm : 0`: an amount computed from this holder's body, as
    /// it is actually held.
    pub(super) fn gate(&self, ctx: &mut VerifyContext<'_>, perm: ChunkPerm) -> ChunkPerm {
        ChunkPerm::gate(ctx, &self.presence, perm)
    }
}

// ---------------------------------------------------------------------------
// Single chunks
// ---------------------------------------------------------------------------

/// What a single chunk holds at its location: an amount, the recipe of its
/// being positive, and the value. The three are about one another, so they
/// change together ([`Cell::join`], [`Cell::sum`], [`Cell::debited`]). All
/// private: see the module docs.
#[derive(Debug, Clone)]
pub(crate) struct Cell {
    /// The amount, without the holder's presence.
    perm: ChunkPerm,
    /// In a certificate walk, the recipes of the address and of the bare amount being
    /// positive. `None` once the amount changes in a way they do not follow (a debit, a
    /// presence folded in).
    held: Option<Box<HeldRecipe>>,
    /// The value it was given, with its recipe (see [`Value`]): in a
    /// certificate walk (function/resource verification) the recipe-space term
    /// that names it, so a later `Deref` purifies to the pure term this chunk
    /// was produced from. It is the location's value only where the cell holds
    /// a positive share, and a cell drained to zero on some path keeps its old
    /// one. Reads and takes get a value through `view::Shares`, which resolves
    /// it under that condition; see [`Chunk::stored_value`] for the code that
    /// only carries it along.
    value: Value,
}

impl Cell {
    /// The cell at a join on `cond` of an arm holding `a` and one holding `b`:
    /// the amounts as a `Select` on `cond`, the values joined ([`Value::join`]).
    /// Method bodies only, so there is no positivity recipe.
    fn join(ctx: &mut VerifyContext<'_>, cond: Id, a: &Cell, b: &Cell) -> Cell {
        let value = Value::join(ctx, cond, &a.value, &b.value);
        Cell {
            perm: ChunkPerm::select(ctx, cond, a.perm, b.perm),
            held: None,
            value,
        }
    }

    /// The cell holding `a` and `b` at once at one location: `pa + pb`, the
    /// location's value with the agreement between the two assumed
    /// ([`Value::sum`]; `known` says which amounts are known positive under
    /// `pc`), and the recipe of `0 < pa + pb` from the operands'. The amounts
    /// are what the holders hold under `pc` ([`Chunk::sum`]).
    fn sum(
        ctx: &mut VerifyContext<'_>,
        a: &Cell,
        b: &Cell,
        known: (bool, bool),
        pc: &[Lit],
    ) -> Cell {
        let (pa, pb) = (a.perm, b.perm);
        let (a_held, b_held) = (pa.is_held(ctx), pb.is_held(ctx));
        let perm = perm_add(ctx, pa, pb);
        let perm = settled(ctx, perm).unwrap_or(perm);
        fn positive(c: &Cell) -> Option<&vmir::Val> {
            c.held.as_ref().map(|held| &held.positive)
        }
        let value = Value::sum(
            ctx,
            Sum {
                is_held: a_held,
                held: positive(a),
                value: &a.value,
            },
            Sum {
                is_held: b_held,
                held: positive(b),
                value: &b.value,
            },
            known,
            pc,
        );
        // One address: either's recipe names it.
        let held = held_sum(ctx, positive(a), positive(b));
        let held = a.held.as_ref().zip(held);
        let held = held.map(|(a, positive)| {
            let addr = a.addr.clone();
            Box::new(HeldRecipe { addr, positive })
        });
        Cell { perm, held, value }
    }

    /// This cell holding `f(amount)` instead, its value unchanged: a debit.
    /// The positivity recipe is dropped, since a debit does not follow it.
    pub(super) fn debited(&self, f: impl FnOnce(ChunkPerm) -> ChunkPerm) -> Cell {
        Cell {
            perm: f(self.perm),
            held: None,
            value: self.value.clone(),
        }
    }

    /// Whether the amount is positive under `pc`.
    fn positive(&self, ctx: &mut VerifyContext<'_>, pc: &[Lit]) -> bool {
        prove_perm_positive(
            ctx,
            &PermSum::of(&self.perm),
            pc,
            Effort::Obligation,
            crate::verify::origin::Obligation::PermPositive,
        )
    }
}

/// One location's permission and value.
#[derive(Debug, Clone)]
pub(crate) struct Point {
    /// The address e-class this chunk sits at (its identity within a group).
    pub(crate) addr: Id,
    /// What it holds there. Private: see the module docs.
    cell: Cell,
    /// Two chunks that are combined ([`Chunk::zip`]) can hold since different times, and then
    /// neither of these is the other's: it is held since the earlier one, and has its value
    /// since the later one.
    since: Since,
    valued: Valued,
}

/// A single location's permission, held under a presence cube.
pub(crate) type Chunk = Holder<Point>;

impl Chunk {
    /// Build a chunk from a bare permission id. Test-only: production code builds a
    /// [`ChunkPerm`] first, so that it is not lost where that is a wildcard.
    #[cfg(test)]
    pub fn new(addr: Id, perm: Id, value: Id) -> Self {
        let (perm, value) = (ChunkPerm::leaf(perm), Value::plain(value));
        Self::new_perm(Stamp(0), addr, perm, None, value)
    }

    /// An unconditional chunk that holds `perm` from `now` on: an inhaled `acc`.
    pub(super) fn new_perm(
        now: Stamp,
        addr: Id,
        perm: ChunkPerm,
        held: Option<Box<HeldRecipe>>,
        value: Value,
    ) -> Self {
        Holder::unconditional(Point {
            addr,
            cell: Cell { perm, held, value },
            since: Since(now),
            valued: Valued(now),
        })
    }

    pub(super) fn since(&self) -> Since {
        self.body.since
    }

    pub(super) fn valued(&self) -> Valued {
        self.body.valued
    }

    /// The value this chunk was given, **not** the location's value: that is
    /// this one only where the chunk holds a positive share (see `value`). For
    /// code that carries a value along with its chunk and states nothing about
    /// the location — a share being built, a join's value phi, a heap sum whose
    /// agreement is gated on both amounts, a write's `ite`, a debug dump. To
    /// *use* the location's value, ask `view::Shares::value`.
    pub(crate) fn stored_value(&self) -> Id {
        self.body.cell.value.id
    }

    /// [`Chunk::stored_value`] with its recipe: what a share of this chunk
    /// names, or what a combinator builds the next value from.
    pub(super) fn value(&self) -> &Value {
        &self.body.cell.value
    }

    /// The recipes of the address and of the amount being positive
    /// (certificate walks only).
    pub(super) fn held_recipe(&self) -> Option<&HeldRecipe> {
        self.body.cell.held.as_deref()
    }

    /// The recipe of the stored value (certificate walks only).
    pub(super) fn recipe(&self) -> Option<&vmir::Val> {
        self.body.cell.value.recipe.as_ref()
    }

    /// This chunk with `value`, which is known to be the one that its own location has, and which
    /// came in at `valued`.
    pub(super) fn revalued(&self, valued: Valued, value: Value) -> Chunk {
        let mut chunk = self.clone();
        chunk.body.cell.value = value;
        chunk.body.valued = valued;
        chunk
    }

    /// This chunk after a write of `new` at `at`, which may be its location. **Every** holder
    /// that may sit there has to be told, since its value came in when it did before: where the
    /// chunk is another location, it can be one that has not been current for long.
    pub(super) fn told_of_write(&self, ctx: &mut VerifyContext<'_>, at: Id, new: Id) -> Chunk {
        let mut chunk = self.clone();
        chunk.body.cell.value = self
            .value()
            .written(ctx, &Scalar { addr: self.addr }, at, new);
        chunk
    }

    /// **The permission this chunk actually holds**: `presence ? perm : 0`.
    /// With an empty presence this is the bare amount and mints nothing.
    pub(super) fn gated_perm(&self, ctx: &mut VerifyContext<'_>) -> ChunkPerm {
        self.gate(ctx, self.body.cell.perm)
    }

    /// The amount together with where it is held, without the rest of the chunk.
    pub(super) fn amount_held(&self) -> Holder<ChunkPerm> {
        self.with_body(self.body.cell.perm)
    }

    /// This chunk holding `f(amount)` under the same presence. The new amount
    /// stays conditional on it, so `f` may work on the bare amount. Its
    /// positivity recipe is dropped: `f` is a debit ([`Cell::debited`]).
    pub(super) fn map_perm(&self, f: impl FnOnce(ChunkPerm) -> ChunkPerm) -> Chunk {
        self.with_body(Point {
            cell: self.body.cell.debited(f),
            ..self.body.clone()
        })
    }

    /// The cell with the presence folded into its amount: what this chunk
    /// holds, as an unconditional one would. The positivity recipe is of the
    /// bare amount, not of the gated one, so it is dropped.
    fn gated_cell(&self, ctx: &mut VerifyContext<'_>) -> Cell {
        Cell {
            perm: self.gated_perm(ctx),
            held: None,
            value: self.body.cell.value.clone(),
        }
    }

    /// The chunk at a join on `cond` of an arm holding `a` and one holding `b`,
    /// at `a`'s address ([`Cell::join`]). The two are never held at once, so
    /// nothing is said about their values being equal.
    ///
    /// The presence goes where `presence ? perm : 0` adds up to one `p` on every path
    /// ([`settled`]). That is no claim that the presence always holds: where it does not, the
    /// sums have shown that `p` is `0`. So the chunk still holds nothing there, and nothing is
    /// said of its value, which counts only where the amount is positive.
    pub(super) fn join(ctx: &mut VerifyContext<'_>, cond: Id, a: &Chunk, b: &Chunk) -> Chunk {
        let joined = Chunk::zip(ctx, a, b, |ctx, a, b, _| Cell::join(ctx, cond, a, b));
        let held = joined.gated_perm(ctx);
        match settled(ctx, held) {
            Some(perm) => Holder::unconditional(joined.map_perm(|_| perm).body),
            None => joined,
        }
    }

    /// The chunk that holds what `a` and `b` hold at once under `pc`, at `a`'s
    /// address ([`Cell::sum`]). With `ask` it first tries to prove that each
    /// amount is positive, which saves an `ite` where that succeeds.
    ///
    /// With one shared presence the amounts are bare. They stay positive where
    /// the presence fails, although neither chunk is held there and the two
    /// values may be from different times. So their equality is stated under `pc`
    /// and the presence. If those contradict each other, that says nothing.
    pub(super) fn sum(
        ctx: &mut VerifyContext<'_>,
        a: &Chunk,
        b: &Chunk,
        pc: &[Lit],
        ask: bool,
    ) -> Chunk {
        Chunk::zip(ctx, a, b, |ctx, a, b, presence| {
            let under = presence
                .iter()
                .fold(Cube::from(pc), |cube, &lit| cube.with(ctx, lit));
            let known = if ask {
                (a.positive(ctx, &under), b.positive(ctx, &under))
            } else {
                (false, false)
            };
            Cell::sum(ctx, a, b, known, &under)
        })
    }

    /// Combine two chunks at one address into one, at `a`'s address. `f`
    /// builds the new cell from the two operands' (a [`Cell`] operation), and also
    /// gets the presence that is not in their amounts: the shared one, or none
    /// where each is folded in.
    ///
    /// - **presences equal** — the two are held in exactly the same region, so
    ///   `f` gets the cells as they are and the result keeps the shared
    ///   presence. Flat, no `ite`, and free on the unconditional hot path.
    /// - **presences differ** — no single flat cube describes the result, so
    ///   each presence is folded into its own amount ([`Chunk::gated_cell`])
    ///   and the result is unconditional, its conditionality inside the
    ///   amount.
    fn zip(
        ctx: &mut VerifyContext<'_>,
        a: &Chunk,
        b: &Chunk,
        f: impl FnOnce(&mut VerifyContext<'_>, &Cell, &Cell, &Cube) -> Cell,
    ) -> Chunk {
        // Nothing is claimed of it that is not so of both: what is held longer than that counts
        // more of the later takes against it.
        let point = |cell| Point {
            addr: a.body.addr,
            cell,
            since: a.since().min(b.since()),
            valued: a.valued().max(b.valued()),
        };
        if a.presence.same(ctx, &b.presence) {
            let cell = f(ctx, &a.body.cell, &b.body.cell, &a.presence);
            a.with_body(point(cell))
        } else {
            let (ca, cb) = (a.gated_cell(ctx), b.gated_cell(ctx));
            let cell = f(ctx, &ca, &cb, &Cube::empty());
            Holder::unconditional(point(cell))
        }
    }

    /// A representative e-class id for this chunk's amount, WITHOUT mutating the
    /// graph. Debug/tests only — not a real permission id.
    pub(crate) fn perm_repr_id(&self) -> Option<Id> {
        Some(self.body.cell.perm.to_id())
    }
}

// ---------------------------------------------------------------------------
// Quantified chunk sets
// ---------------------------------------------------------------------------

/// A quantified permission `forall xs :: c(xs) ==> acc(e(xs).f, p(xs))` as held:
/// its body with the captures it was inhaled with, and its inverses. Its amount at an
/// address is computed
/// (`quantified_permissions::qp_perm_at`) and gated by [`Holder::gate`].
#[derive(Debug, Clone)]
pub(crate) struct SetBody {
    /// Its inhale. Two sets with one are copies of it.
    pub(super) stamp: Stamp,
    /// The body, still in vmir temp space.
    pub(super) q: Rc<vmir::QuantChunks>,
    /// `free_temps()` resolved at inhale: enclosing temp -> its e-class then.
    pub(super) caps: crate::verify::heap::interface::Captures,
    /// The inverse functions minted at inhale, one per binder, each from the
    /// arguments of the location's address call to that binder (see
    /// `quantified_permissions::mint_and_assume_inverse_axiom`).
    pub(super) inv: Rc<[crate::verify::lang::FuncId]>,
    /// The path condition of the inhale. With the presence, what the body is
    /// evaluated and reasoned about under ([`QuantChunk::eval_pc`]); it does
    /// not gate the set's permission. Where a branch in it fails, the body's
    /// own amount is `0`; every use of the heap inside the region it was built
    /// in establishes the rest, and a use outside that region is rehomed by
    /// [`crate::verify::heap::Heap::at`], which extends the presence instead.
    pub(super) pc: Cube,
    /// The set's value map, with its recipe (same role as [`Point`]'s): in a
    /// resource body the footprint seed `SlotValue(i)`, so a read through this
    /// set purifies to `lookup(seed, addr)`.
    pub(super) value_map: Value,
}

/// A quantified chunk set, held under a presence cube.
pub(crate) type QuantChunk = Holder<SetBody>;

impl QuantChunk {
    /// The most that the set can hold at one location, if its amount is one of some numbers.
    pub(super) fn at_most(&self, ctx: &VerifyContext<'_>) -> Option<num::BigRational> {
        if self.caps.scale.is_some() {
            return None;
        }
        let number = |val: &vmir::Val| match val {
            vmir::Val::Literal(vmir::Literal::Real(amount)) => Some(amount.clone()),
            vmir::Val::Literal(_) => None,
            vmir::Val::Temp(k) => {
                let (_, id) = self.caps.temps.iter().find(|(temp, _)| temp == k)?;
                match ctx.egraph.known(*id) {
                    Some(vmir::Literal::Real(amount)) => Some(amount),
                    _ => None,
                }
            }
        };
        // For each amount of the body the most that it can be, in the order of the body.
        let mut most: Vec<Option<num::BigRational>> = Vec::new();
        let of = |amount: &vmir::PermVal, most: &[Option<num::BigRational>]| match amount {
            vmir::PermVal::Amount(val) => number(val),
            vmir::PermVal::Wildcard => unreachable!("the wildcard of a set stands in front of it"),
            vmir::PermVal::Temp(i) => most[*i].clone(),
        };
        for inst in &self.q.body.insts {
            if let vmir::InstKind::Perm(vmir::PermInst::Ite(_, then, els)) = &inst.kind {
                let arms = of(then, &most).zip(of(els, &most));
                most.push(arms.map(|(then, els)| then.max(els)));
            }
        }
        of(&self.q.body.perm, &most)
    }

    pub(super) fn since(&self) -> Since {
        Since(self.stamp)
    }

    pub(super) fn valued(&self) -> Valued {
        Valued(self.stamp)
    }

    /// What this set's body is evaluated under: the inhale's path condition
    /// and the branch literals it is held under since.
    pub(super) fn eval_pc(&self) -> Vec<Lit> {
        self.pc
            .iter()
            .chain(self.presence.iter())
            .copied()
            .collect()
    }
}
