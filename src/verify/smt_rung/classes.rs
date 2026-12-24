//! E-classes: the constant that stands for each.

use super::expr::Expr;
use super::sorts::sort;
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::smt::{Op, Sort, Term};
use crate::vmir::Polarity;

/// What `pc |- goal` asks the solver to refute: the path condition's literals
/// and the negated goal.
pub(super) fn build_query(ctxt: &mut VerifyContext, goal: Id, pc: &[(Id, Polarity)]) -> Vec<Term> {
    pc.iter()
        .chain([&(goal, Polarity::Negative)])
        .map(|(id, polarity)| {
            let c = class_const(ctxt, *id).of_sort(&Sort::Bool);
            match polarity {
                Polarity::Positive => c,
                Polarity::Negative => Term::op(Op::Not, [c]),
            }
        })
        .collect()
}

/// The constant `c_{r}` of `id`'s current root `r`, made on first use.
pub(super) fn class_const(ctxt: &mut VerifyContext, id: Id) -> Expr {
    let root = ctxt.egraph.find(id);
    known_const(ctxt, root).unwrap_or_else(|| {
        let ty = ctxt.class_type(root);
        let sort = sort(ctxt, &ty);
        new_const(ctxt, root, &sort)
    })
}

/// The constants of the classes `ids`.
pub(super) fn class_consts(ctxt: &mut VerifyContext, ids: &[Id]) -> Vec<Expr> {
    ids.iter().map(|&id| class_const(ctxt, id)).collect()
}

/// `c == term`, where `c` is the constant of `id`'s class and `term` translates the
/// term built as `id`. A new constant takes the sort of `term`: looking up the type
/// instead would walk down a chain of nested `ite`s once per `ite`.
pub(super) fn class_fact(ctxt: &mut VerifyContext, id: Id, term: &Expr) -> Term {
    let root = ctxt.egraph.find(id);
    let c = known_const(ctxt, root).unwrap_or_else(|| new_const(ctxt, root, &term.sort));
    c.eq(term)
}

fn known_const(ctxt: &VerifyContext, root: Id) -> Option<Expr> {
    ctxt.smt.consts.get(usize::from(root))?.clone()
}

fn new_const(ctxt: &mut VerifyContext, root: Id, sort: &Sort) -> Expr {
    let c = ctxt.smt.constant(format!("c_{root}"), sort);
    let (i, consts) = (usize::from(root), &mut ctxt.smt.consts);
    if consts.len() <= i {
        consts.resize(i + 1, None);
    }
    consts[i] = Some(c.clone());
    c
}
