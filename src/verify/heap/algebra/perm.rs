//! Permission amounts: arithmetic over [`ChunkPerm`] and the proofs about it (sufficient, positive, write).

use super::bound::{self, Ask, Case, Held, Says, Side, Unit, Weight};
use super::number::Number;
use crate::dhash::HashMap;
use crate::verify::egraph::{EGraph, Id};
use crate::verify::heap::cond::{Lit, gate_bool_by_cube};
use crate::verify::{
    context::{Effort, VerifyContext},
    heap::ChunkPerm,
    lang::Symbolic,
    origin::Obligation,
};
use crate::vmir::{BinOp, Bound, Literal, Polarity, Type};

/// The permission **held** at a location, which every proof here is about: the sum of
/// what was given there, less what was taken.
#[derive(Debug)]
pub(in crate::verify::heap) struct PermSum {
    /// One amount for each holder that may sit there. None is negative.
    pub(in crate::verify::heap) given: Vec<ChunkPerm>,
    /// `None`: nothing was taken.
    pub(in crate::verify::heap) taken: Option<Id>,
}

impl PermSum {
    /// What a single holder holds: the sum of one addend.
    pub(in crate::verify::heap) fn of(perm: &ChunkPerm) -> Self {
        PermSum {
            given: vec![*perm],
            taken: None,
        }
    }

    fn to_ids(&self) -> Vec<Id> {
        self.given.iter().map(|p| p.to_id()).collect()
    }

    /// The sum as one term.
    pub(in crate::verify::heap) fn to_id(&self, ctx: &mut VerifyContext<'_>) -> Id {
        let given = self.to_ids();
        let given = sum_of(ctx, &given);
        match self.taken {
            Some(taken) => ctx.add(Symbolic::Binary(BinOp::SubR, [given, taken])),
            None => given,
        }
    }

    /// Whether it is positive where `pc` holds, by the terms.
    pub(in crate::verify::heap) fn known_positive(
        &self,
        ctx: &VerifyContext<'_>,
        pc: &[Lit],
    ) -> bool {
        let given = &self.to_ids()[..];
        let taken = self.taken;
        bound::by_terms(&ctx.egraph, Held { given, taken }, Ask::Positive, pc) == Some(true)
    }
}

/// The first of these that is positive where `pc` holds, by the terms.
pub(in crate::verify::heap) fn first_known_positive(
    ctx: &VerifyContext<'_>,
    each: &[PermSum],
    pc: &[Lit],
) -> Option<usize> {
    let given: Vec<Vec<Id>> = each.iter().map(PermSum::to_ids).collect();
    let each = each.iter().zip(&given);
    let each = each.map(|(PermSum { taken, .. }, given)| Held {
        given,
        taken: *taken,
    });
    bound::first_positive(&ctx.egraph, each, pc)
}

/// The sum of `amounts` as one term.
fn sum_of(ctx: &mut VerifyContext<'_>, amounts: &[Id]) -> Id {
    let sum = amounts.iter().copied();
    sum.reduce(|a, b| ctx.add(Symbolic::Binary(BinOp::AddR, [a, b])))
        .unwrap_or_else(|| expr!(ctx, 0 / 1))
}

/// The answer to `ask` by the terms of the amounts and what the e-graph knows of the conditions
/// in them.
fn bound_holds(
    ctx: &mut VerifyContext<'_>,
    held: Held<'_>,
    ask: Ask,
    pc: &[Lit],
    effort: Effort,
) -> Option<bool> {
    match bound::by_terms(&ctx.egraph, held, ask, pc) {
        Some(true) => Some(true),
        _ => bound::decide(ctx, held, ask, pc, effort == Effort::Obligation),
    }
}

/// Prove that what is held covers `needed`, or without one that it is positive.
fn prove_bound(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    needed: Option<Id>,
    pc: &[Lit],
    effort: Effort,
    obligation: Obligation,
) -> bool {
    let given = &held.to_ids()[..];
    let taken = held.taken;
    let held = Held { given, taken };
    let ask = needed.map_or(Ask::Positive, Ask::Covers);
    match bound_holds(ctx, held, ask, pc, effort) {
        Some(true) => return true,
        Some(false) if effort != Effort::Obligation => return false,
        _ => {}
    }
    prove_open(ctx, held, needed, pc, effort, obligation)
}

/// [`prove_bound`] where the terms of the amounts do not say it.
fn prove_open(
    ctx: &mut VerifyContext<'_>,
    held: Held<'_>,
    needed: Option<Id>,
    pc: &[Lit],
    effort: Effort,
    obligation: Obligation,
) -> bool {
    let sum = sum_of(ctx, held.given);
    // What was taken is on the side of what is needed, so that no term is a difference.
    let less: Vec<Id> = needed.into_iter().chain(held.taken).collect();
    let less = sum_of(ctx, &less);
    let goal = match needed {
        Some(_) => {
            let short = comparison(ctx, BinOp::LtR, sum, less);
            expr!(ctx, not({ short }))
        }
        None => comparison(ctx, BinOp::LtR, less, sum),
    };
    ctx.prove_under_pc(goal, pc, effort, obligation)
}

/// The number that an e-class is, if it is one.
pub(super) fn known_real(graph: &EGraph, id: Id) -> Option<Number> {
    match graph.known(id) {
        Some(Literal::Real(r)) => Some(r.into()),
        _ => None,
    }
}

/// `0 ≤ amount`, of an amount that is not known to be held.
pub(crate) fn prove_not_negative(
    ctx: &mut VerifyContext<'_>,
    amount: Id,
    pc: &[Lit],
    obligation: Obligation,
) -> bool {
    let (held, ask) = (Held::just(&[]), Ask::NotNegative(amount));
    if bound_holds(ctx, held, ask, pc, Effort::Obligation) == Some(true) {
        return true;
    }
    let zero = expr!(ctx, 0 / 1);
    let negative = comparison(ctx, BinOp::LtR, amount, zero);
    let goal = expr!(ctx, not({ negative }));
    ctx.prove_under_pc(goal, pc, Effort::Obligation, obligation)
}

/// Whether the terms of `amount` say that it is not negative where `pc` holds.
pub(in crate::verify::heap) fn never_negative(
    ctx: &VerifyContext<'_>,
    amount: Id,
    pc: &[Lit],
) -> bool {
    bound::by_terms(&ctx.egraph, Held::just(&[]), Ask::NotNegative(amount), pc) == Some(true)
}

/// `0 < amount`, of an amount that is not known to be held.
pub(crate) fn prove_positive(
    ctx: &mut VerifyContext<'_>,
    amount: Id,
    pc: &[Lit],
    obligation: Obligation,
) -> bool {
    // Once it is known not to be negative, it can be asked about like what is held.
    let held = PermSum::of(&ChunkPerm::leaf(amount));
    prove_not_negative(ctx, amount, pc, obligation)
        && prove_perm_positive(ctx, &held, pc, Effort::Obligation, obligation)
}

/// What a `wildcard` in a demand asks for (see [`prove_sufficient`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::verify::heap) enum WildcardAsks {
    /// The amount it stands for, like any other: what a take removes, or what a
    /// held set holds.
    ItsAmount,
    /// *Some* share, so what is held there must be positive: what a frame demands.
    /// Nothing is taken, so the amount itself needs no bound.
    AnyShare,
}

/// `held ≥ needed`, or that something is held where a `wildcard` in the demand asks for
/// [`WildcardAsks::AnyShare`]. Where it is no `wildcard` such a demand is for nothing.
pub(in crate::verify::heap) fn prove_sufficient(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    needed: ChunkPerm,
    wildcard: WildcardAsks,
    pc_lits: &[Lit],
    effort: Effort,
) -> bool {
    match needed.wild() {
        Some(wild) if wildcard == WildcardAsks::AnyShare => {
            let pc = [pc_lits, &[(wild, Polarity::Positive)]].concat();
            prove_perm_positive(ctx, held, &pc, effort, Obligation::PermPositive)
        }
        _ => {
            let (needed, obligation) = (needed.to_id(), Obligation::PermSufficient);
            prove_bound(ctx, held, Some(needed), pc_lits, effort, obligation)
        }
    }
}

/// `0 < held`. Its queries are attributed to `obligation` (`verify::origin`).
pub(in crate::verify::heap) fn prove_perm_positive(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
    obligation: Obligation,
) -> bool {
    prove_bound(ctx, held, None, pc_lits, effort, obligation)
}

/// One of these that is known to be positive where `pc` holds.
///
/// The e-graph is asked about each before Z3 is asked about any, and then only about those that
/// can have a share by their terms: a location can have many drained holders, positive on no
/// path, and each would cost a query per read. The newest is asked first, since older ones tend to be the drained
/// ones, but Z3 is asked about the oldest first: in programs that need it, that is the one it
/// proves. The program's quantifiers are left out, whose retry runs to `unknown` on a drained
/// holder.
pub(in crate::verify::heap) fn one_positive(
    ctx: &mut VerifyContext<'_>,
    each: &[PermSum],
    pc: &[Lit],
) -> Option<usize> {
    let obligation = Obligation::PermPositive;
    let mut open = Vec::new();
    for (i, held) in each.iter().enumerate().rev() {
        let given = &held.to_ids()[..];
        let taken = held.taken;
        let held = Held { given, taken };
        match bound_holds(ctx, held, Ask::Positive, pc, Effort::Probe) {
            Some(true) => return Some(i),
            None if prove_open(ctx, held, None, pc, Effort::Probe, obligation) => return Some(i),
            // That the e-graph finds a case without a share does not say that there is one.
            _ if bound::by_terms(&ctx.egraph, held, Ask::Positive, pc) != Some(false) => {
                open.push(i)
            }
            _ => {}
        }
    }
    let mut proven = |&i: &usize| {
        let given = &each[i].to_ids()[..];
        let taken = each[i].taken;
        let (held, effort) = (Held { given, taken }, Effort::QuantifierFree);
        prove_open(ctx, held, None, pc, effort, obligation)
    };
    open.into_iter().rev().find(|i| proven(i))
}

/// `¬(held < cap)` (full/write permission).
/// The threshold is the location's own permission cap, not a hardcoded `1/1`:
/// writing needs *all* the permission a cell can carry. A field's cap is `1/1`,
/// so this is the usual obligation; an `Unbounded` location (a predicate) has no
/// full amount to hold, so the write is never provable.
pub(in crate::verify::heap) fn prove_perm_write(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    bound: &Bound,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
) -> bool {
    let Bound::Bounded(cap) = bound else {
        return false;
    };
    let cap = ctx.add(Symbolic::Lit(Literal::Real(cap.clone())));
    prove_bound(ctx, held, Some(cap), pc_lits, effort, Obligation::PermWrite)
}

/// `held + added`.
pub(in crate::verify::heap) fn perm_add(
    ctx: &mut VerifyContext<'_>,
    held: ChunkPerm,
    added: ChunkPerm,
) -> ChunkPerm {
    ChunkPerm::leaf(sum_of(ctx, &[held.to_id(), added.to_id()]))
}

/// `held − needed`.
pub(in crate::verify::heap) fn perm_sub(
    ctx: &mut VerifyContext<'_>,
    held: ChunkPerm,
    needed: Id,
) -> ChunkPerm {
    ChunkPerm::leaf(ctx.add(Symbolic::Binary(BinOp::SubR, [held.to_id(), needed])))
}

/// `0 < amount` ([`comparison`]).
pub(crate) fn is_positive(ctx: &mut VerifyContext<'_>, amount: Id) -> Id {
    let zero = expr!(ctx, 0 / 1);
    comparison(ctx, BinOp::LtR, zero, amount)
}

/// [`is_positive`] of each side of the choices that `amount` is made of, each part once.
pub(in crate::verify::heap) fn is_held(ctx: &mut VerifyContext<'_>, amount: Id) -> Id {
    fn go(ctx: &mut VerifyContext<'_>, amount: Id, done: &mut HashMap<Id, Id>) -> Id {
        if let Some(&held) = done.get(&amount) {
            return held;
        }
        let held = match ctx.egraph.term(amount) {
            Symbolic::Ite([cond, then, els]) => {
                let sides = [then, els].map(|side| go(ctx, side, done));
                ctx.add(Symbolic::Ite([cond, sides[0], sides[1]]))
            }
            _ => {
                // An inverse axiom asks for this term, and it becomes what is known of it:
                // `0 < p/2` is `0 < p`.
                expr!(ctx, (0 / 1) < r { amount });
                is_positive(ctx, amount)
            }
        };
        done.insert(amount, held);
        held
    }
    go(ctx, amount, &mut HashMap::default())
}

/// Whether `held`, which is not negative, is positive where `pc` holds, or `0`, if its terms
/// tell.
pub(in crate::verify::heap) fn known_sign(
    ctx: &VerifyContext<'_>,
    held: Id,
    pc: &[Lit],
) -> Option<bool> {
    bound::by_terms(&ctx.egraph, Held::just(&[held]), Ask::Positive, pc)
}

/// Whether `held`, which is not negative, is `0` where `pc` holds, by its terms.
pub(in crate::verify::heap) fn is_nothing(ctx: &VerifyContext<'_>, held: Id, pc: &[Lit]) -> bool {
    known_sign(ctx, held, pc) == Some(false)
}

/// `x < y` or `x == y`, with what it says about the conditions in two amounts: the e-graph does
/// not add up what is taken and given on different paths. Under one condition it is a choice of
/// two comparisons without it. Of several, it says what each of them and each two have to be.
pub(crate) fn comparison(ctx: &mut VerifyContext<'_>, op: BinOp, x: Id, y: Id) -> Id {
    comparisons(ctx, op, vec![[x, y]])[0]
}

/// [`comparison`] of each pair.
fn comparisons(ctx: &mut VerifyContext<'_>, op: BinOp, pairs: Vec<[Id; 2]>) -> Vec<Id> {
    let amounts = |x| match op {
        BinOp::LtR => true,
        BinOp::Eq => ctx.class_type(x) == Type::Real,
        _ => false,
    };
    let known = |pair| {
        let built = ctx.egraph.lookup(&Symbolic::Binary(op, pair));
        built.is_some_and(|id| ctx.egraph.truth(id).is_some())
    };
    let open = pairs.iter().copied();
    let open: Vec<[Id; 2]> = open
        .filter(|&pair| amounts(pair[0]) && !known(pair))
        .collect();
    let mut says = bound::compare_each(&ctx.egraph, op, &open).into_iter();
    let mut open = open.into_iter().peekable();
    let compared = pairs.into_iter().map(|pair| {
        let term = Symbolic::Binary(op, pair);
        if open.next_if_eq(&pair).is_none() {
            return ctx.add(term);
        }
        let says = says.next().expect("one for each open pair");
        let built = ctx.egraph.lookup(&term);
        let simple = said(ctx, op, pair[0], &pair[1..], says, &[]);
        if let Some(id) = built {
            ctx.union(id, simple);
        }
        simple
    });
    compared.collect()
}

/// For each of these amounts, that it is more than what is gone of it.
pub(in crate::verify::heap) fn exceed(
    ctx: &mut VerifyContext<'_>,
    each: impl IntoIterator<Item = (ChunkPerm, Option<Id>)>,
) -> Vec<Id> {
    let zero = expr!(ctx, 0 / 1);
    let each = each.into_iter();
    let each = each.map(|(has, gone)| [gone.unwrap_or(zero), has.to_id()]);
    comparisons(ctx, BinOp::LtR, each.collect())
}

/// State that `sum` is no more than `limit` where `pc` holds, with what that says about each
/// condition in it, and with `two` about each two. The e-graph still finds that the sum is too
/// much once it knows all conditions. `when` is the same condition as `pc`, as fewer literals.
pub(in crate::verify::heap) fn assume_within(
    ctx: &mut VerifyContext<'_>,
    sum: Vec<Id>,
    limit: Id,
    (pc, when): (&[Lit], &[Lit]),
    two: bool,
) {
    let says = bound::compare(&ctx.egraph, BinOp::LtR, limit, &sum, pc, two);
    let over = said(ctx, BinOp::LtR, limit, &sum, says, when);
    let fits = expr!(ctx, not({ over }));
    ctx.assume_all_guarded([fits], when);
}

/// Each of these cases as a literal, and if one has several conditions, once more with these in
/// the other order: the e-graph does not reorder a conjunction.
fn in_both_orders(ctx: &mut VerifyContext<'_>, cases: &[Case]) -> Vec<Vec<Lit>> {
    let several = cases.iter().any(|(conds, _)| conds.len() > 1);
    let orders = [false, true].into_iter().take(1 + usize::from(several));
    let order = |reversed: bool| {
        let cases = cases.iter().map(|(conds, holds)| {
            let mut conds = conds.clone();
            if reversed {
                conds.reverse();
            }
            all_hold(ctx, &(conds, *holds))
        });
        cases.collect()
    };
    orders.map(order).collect()
}

/// `x < y` or `x == y`, as what is said about it where `when` holds.
fn said(ctx: &mut VerifyContext<'_>, op: BinOp, x: Id, y: &[Id], says: Says, when: &[Lit]) -> Id {
    match says {
        Says::Side(side) => side_term(ctx, op, side),
        Says::Choice(conds, sides) => {
            let [there, elsewhere] = sides.map(|side| side_term(ctx, op, side));
            let choice = match all_hold(ctx, &(conds, true)) {
                (all, Polarity::Positive) => [all, there, elsewhere],
                (all, Polarity::Negative) => [all, elsewhere, there],
            };
            ctx.add(Symbolic::Ite(choice))
        }
        Says::Any(conds, cases) => {
            let (yes, no) = (expr!(ctx, true), expr!(ctx, false));
            let each = cases
                .iter()
                .flat_map(|case| in_both_orders(ctx, std::slice::from_ref(case)));
            let each: Vec<Lit> = each.flatten().collect();
            let any = each.into_iter().fold(no, |others, (cond, holds)| {
                let sides = match holds {
                    Polarity::Positive => [yes, others],
                    Polarity::Negative => [others, yes],
                };
                ctx.add(Symbolic::Ite([cond, sides[0], sides[1]]))
            });
            let conds: Vec<Lit> = conds.into_iter().map(|(id, is)| (id, is.into())).collect();
            gate_bool_by_cube(ctx, any, &conds)
        }
        Says::Neither(conds) => {
            let y = sum_of(ctx, y);
            let below =
                [[x, y], [y, x]].map(|sides| comparison(ctx, BinOp::LtR, sides[0], sides[1]));
            let neither = expr!(ctx, if {below[0]} then false else (not { below[1] }));
            let conds = conds.into_iter().map(|(id, holds)| (id, holds.into()));
            let only_there = ctx.implication(neither, conds);
            let same = ctx.add(Symbolic::Binary(op, [x, y]));
            ctx.union(same, only_there);
            same
        }
        Says::Never(never) => {
            let y = sum_of(ctx, y);
            if never.is_empty() {
                return plain(ctx, op, [x, y]);
            }
            let id = ctx.add(Symbolic::Binary(op, [x, y]));
            let (no, mut cannot) = (expr!(ctx, false), Vec::new());
            for (holds, cases) in never {
                for cases in in_both_orders(ctx, &cases) {
                    let guards = cases.into_iter().rev().chain([(id, holds.into())]);
                    cannot.push(ctx.implication(no, guards));
                }
            }
            ctx.assume_all_guarded(cannot, when);
            id
        }
    }
}

/// A side of a [`comparison`] as a term. What counts negatively goes to the left, and an amount
/// that is alone is compared with a number.
fn side_term(ctx: &mut VerifyContext<'_>, op: BinOp, side: Side) -> Id {
    let weight = match side {
        Side::Known(holds) => return ctx.add(Symbolic::Lit(Literal::Bool(holds))),
        Side::Open(weight) => weight,
    };
    let amounts = weight.iter().filter(|(unit, _)| **unit != Unit::One);
    let scale = match amounts.collect::<Vec<_>>()[..] {
        [(_, k)] => k.abs().recip(),
        _ => Number::one(),
    };
    let sides = sides_of(ctx, weight, &scale);
    plain(ctx, op, sides)
}

/// What counts negatively in `scale * weight`, and what counts positively, as two terms.
fn sides_of(ctx: &mut VerifyContext<'_>, weight: Weight, scale: &Number) -> [Id; 2] {
    let mut sides = [Vec::new(), Vec::new()];
    for (unit, k) in weight {
        let factor = ctx.add(Symbolic::Lit(Literal::Real(k.abs().times(scale).to_big())));
        let term = match unit {
            Unit::Amount(id) => ctx.add(Symbolic::Binary(BinOp::MulR, [factor, id])),
            Unit::One => factor,
            Unit::Sum(_) => unreachable!("a sum that counts always is counted by its parts"),
        };
        sides[usize::from(k.is_positive())].push(term);
    }
    sides.map(|side| sum_of(ctx, &side))
}

/// `perm` as what it adds up to, if that is the same on every path: what was taken under a
/// condition and came back under it is gone from it then, and no later question reads it.
pub(in crate::verify::heap) fn settled(
    ctx: &mut VerifyContext<'_>,
    perm: ChunkPerm,
) -> Option<ChunkPerm> {
    let sum = bound::on_every_path(&ctx.egraph, perm.id)?;
    let [less, more] = sides_of(ctx, sum, &Number::one());
    let id = perm_sub(ctx, ChunkPerm::leaf(more), less).id;
    ctx.union(perm.id, id);
    Some(ChunkPerm { id, ..perm })
}

/// `x < y` or `x == y` as it stands. The e-graph has no order, so `0 < y` comes with what its
/// opposites say: `p >= none && p != none` is `none < p`.
fn plain(ctx: &mut VerifyContext<'_>, op: BinOp, [x, y]: [Id; 2]) -> Id {
    let id = ctx.add(Symbolic::Binary(op, [x, y]));
    let zero = known_real(&ctx.egraph, x).is_some_and(|x| x.is_zero());
    if op == BinOp::LtR && zero && ctx.egraph.truth(id).is_none() {
        let opposites = [(BinOp::LtR, [y, x]), (BinOp::Eq, [y, x])];
        let opposites = opposites.map(|(op, sides)| ctx.add(Symbolic::Binary(op, sides)));
        ctx.assume_guarded(id, opposites.map(|is| (is, Polarity::Negative)).into_iter());
    }
    id
}

/// A case as one literal.
fn all_hold(ctx: &mut VerifyContext<'_>, (conds, holds): &Case) -> Lit {
    if let [(id, is)] = conds[..] {
        return (id, (is == *holds).into());
    }
    let conds = conds.iter().map(|&(id, holds)| (id, holds.into()));
    let conds: Vec<Lit> = conds.collect();
    let yes = expr!(ctx, true);
    (gate_bool_by_cube(ctx, yes, &conds), (*holds).into())
}
