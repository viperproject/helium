//! Conditions: conjunctive cubes of e-class literals.
//!
//! Every condition the heap stores (a chunk's presence guard, a chunk set's
//! guard and inhale pc, a heap's region, the guard of a recorded exhale) is a
//! [`Cube`]. The instruction pc arrives as a plain `&[Lit]` slice; the methods
//! here take it as such, so a stored cube and a pc never need converting.
//!
//! All comparisons are on **canonical** e-classes (`egraph.find`), decided in
//! Rust without saturation. [`Cube::holds_under`] is the one semantic check: it
//! falls back to the prover for a literal the pc does not mention verbatim.

use crate::verify::egraph::Id;
use std::ops::Deref;
use std::rc::Rc;

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::lang::Symbolic;
use crate::vmir::Polarity;

/// One literal of a cube: an e-class and the polarity it is assumed with.
pub(crate) type Lit = (Id, Polarity);

/// A conjunction of literals; empty is `true`. Shared, so cloning one (per
/// chunk, per heap clone) is O(1).
#[derive(Debug, Clone)]
pub(crate) struct Cube(Rc<[Lit]>);

impl Deref for Cube {
    type Target = [Lit];
    fn deref(&self) -> &[Lit] {
        &self.0
    }
}

impl From<&[Lit]> for Cube {
    fn from(lits: &[Lit]) -> Self {
        Cube(Rc::from(lits))
    }
}

impl From<Vec<Lit>> for Cube {
    fn from(lits: Vec<Lit>) -> Self {
        Cube(Rc::from(lits))
    }
}

impl Default for Cube {
    fn default() -> Self {
        Cube::empty()
    }
}

impl Cube {
    /// The cube `true`.
    pub(crate) fn empty() -> Self {
        Cube(Rc::from([]))
    }

    /// `self ∧ lit` (idempotent under canonical e-classes).
    pub(crate) fn with(&self, ctx: &VerifyContext<'_>, lit: Lit) -> Cube {
        if contains(ctx, self, lit) {
            return self.clone();
        }
        let mut v = self.to_vec();
        v.push(lit);
        Cube::from(v)
    }

    /// Whether the two mention the same literals. Two literals of one cube can be one class by
    /// now (`a` and `b`, after `assert a == b`), so neither the order nor the length counts,
    /// and each has to be within the other.
    pub(crate) fn same(&self, ctx: &VerifyContext<'_>, other: &[Lit]) -> bool {
        entails(ctx, self, other) && entails(ctx, other, self)
    }

    /// `(l, c)` when this cube is `l ∧ c` and `other` is `¬l ∧ c`. As in [`Cube::same`],
    /// neither the order nor the length of the two counts.
    pub(crate) fn opposite(&self, ctx: &VerifyContext<'_>, other: &[Lit]) -> Option<(Lit, Cube)> {
        let split = |a: &[Lit], b: &[Lit]| -> (Vec<Lit>, Vec<Lit>) {
            a.iter().partition(|&&lit| contains(ctx, b, lit))
        };
        let (shared, own) = split(self, other);
        let (_, others) = split(other, self);
        let &lit = own.first()?;
        let negated = (lit.0, (lit.1 == Polarity::Negative).into());
        let opposite =
            entails(ctx, &[lit], &own) && !others.is_empty() && entails(ctx, &[negated], &others);
        opposite.then(|| (lit, Cube::from(shared)))
    }

    /// `self ∨ other`, if that is a cube: the weaker of the two, or what they share when
    /// they differ in one condition.
    pub(crate) fn or(&self, ctx: &VerifyContext<'_>, other: &Cube) -> Option<Cube> {
        if self.entailed_by(ctx, other) {
            return Some(self.clone());
        }
        if other.entailed_by(ctx, self) {
            return Some(other.clone());
        }
        self.opposite(ctx, other).map(|(_, shared)| shared)
    }

    /// [`Cube::or`], also where the two differ in literals that are known by now: those
    /// that hold wherever the ones in front of them do.
    ///
    /// What is known is known in the current block, so the block's condition comes first
    /// in both, and stays.
    pub(crate) fn or_known(&self, ctx: &mut VerifyContext<'_>, other: &Cube) -> Option<Cube> {
        self.or(ctx, other).or_else(|| {
            let block = ctx.current_cube().to_vec();
            let [this, other] = [self, other].map(|cube| {
                let mut open = Cube::from(&block[..]);
                for &lit in cube.iter() {
                    if !lit_holds_under(ctx, &open, lit, Effort::Probe) {
                        open = open.with(ctx, lit);
                    }
                }
                open
            });
            this.or(ctx, &other)
        })
    }

    /// Whether `pc` syntactically entails this cube: every literal of it occurs
    /// in `pc` with the same polarity.
    pub(crate) fn entailed_by(&self, ctx: &VerifyContext<'_>, pc: &[Lit]) -> bool {
        entails(ctx, pc, self)
    }

    /// Whether this cube holds wherever `pc` does: each literal is in `pc` or
    /// proven under it. The semantic counterpart of [`Cube::entailed_by`], for
    /// cubes `reach.rs` minimised differently.
    pub(crate) fn holds_under(
        &self,
        ctx: &mut VerifyContext<'_>,
        pc: &[Lit],
        effort: Effort,
    ) -> bool {
        self.iter()
            .all(|&lit| lit_holds_under(ctx, pc, lit, effort))
    }

    /// `pc ∧ self`, `pc`'s literals first (the order the block scratch's prefix
    /// test expects), or `None` when the two are disjoint.
    pub(crate) fn within(&self, ctx: &VerifyContext<'_>, pc: &[Lit]) -> Option<Vec<Lit>> {
        meet(ctx, pc, self)
    }
}

/// Whether `cube` mentions `lit` (same class, same polarity).
pub(crate) fn contains(ctx: &VerifyContext<'_>, cube: &[Lit], (id, pol): Lit) -> bool {
    let c = ctx.egraph.find(id);
    cube.iter()
        .any(|&(i, p)| p == pol && ctx.egraph.find(i) == c)
}

/// Whether `cube` entails `sub`: every literal of `sub` occurs in `cube`.
fn entails(ctx: &VerifyContext<'_>, cube: &[Lit], sub: &[Lit]) -> bool {
    sub.iter().all(|&l| contains(ctx, cube, l))
}

/// Whether the single literal `lit` holds wherever `pc` does.
pub(crate) fn lit_holds_under(
    ctx: &mut VerifyContext<'_>,
    pc: &[Lit],
    (id, pol): Lit,
    effort: Effort,
) -> bool {
    if contains(ctx, pc, (id, pol)) {
        return true;
    }
    let goal = match pol {
        Polarity::Positive => id,
        Polarity::Negative => expr!(ctx, { id } == false),
    };
    ctx.prove_under_pc(
        goal,
        pc,
        effort,
        crate::verify::origin::Obligation::PcLiteral,
    )
}

/// The conjunction `a ∧ b` (`a`'s literals first), or `None` when they are
/// **disjoint**: some literal occurs in both with opposite polarity, so the two
/// are never true in the same state.
///
/// Decided by e-class identity rather than left to saturation: the
/// complementary pair (`[c+]` and `[c−]`, the two one-sided chunks of a single
/// join) is exactly the case that must be dropped, and dropping it must not
/// depend on an `ite`-idempotence rewrite firing.
pub(crate) fn meet(ctx: &VerifyContext<'_>, a: &[Lit], b: &[Lit]) -> Option<Vec<Lit>> {
    let mut out: Vec<Lit> = a.to_vec();
    for &(id, pol) in b {
        let c = ctx.egraph.find(id);
        match out.iter().find(|(i, _)| ctx.egraph.find(*i) == c) {
            Some((_, p)) if *p == pol => {}
            Some(_) => return None,
            None => out.push((id, pol)),
        }
    }
    Some(out)
}

/// `fact ∧ cube`, as a nested `ite` over `false` — the boolean twin of
/// [`VerifyContext::gate_amount_by_pc`]. With an empty cube this is `fact`
/// unchanged (no node).
pub(super) fn gate_bool_by_cube(
    ctx: &mut VerifyContext<'_>,
    fact: Id,
    cube: &[(Id, Polarity)],
) -> Id {
    let false_ = expr!(ctx, false);
    cube.iter().fold(fact, |acc, (lit, pol)| {
        let arms = if matches!(pol, Polarity::Positive) {
            [*lit, acc, false_]
        } else {
            [*lit, false_, acc]
        };
        ctx.add(Symbolic::Ite(arms))
    })
}

/// `¬cube` as one literal. The negation of several literals is a disjunction, which
/// no cube expresses, so their conjunction becomes one term.
pub(super) fn negate_cube(ctx: &mut VerifyContext<'_>, cube: &[Lit]) -> Lit {
    match cube {
        [(id, Polarity::Positive)] => (*id, Polarity::Negative),
        [(id, Polarity::Negative)] => (*id, Polarity::Positive),
        _ => {
            let true_ = expr!(ctx, true);
            (gate_bool_by_cube(ctx, true_, cube), Polarity::Negative)
        }
    }
}
