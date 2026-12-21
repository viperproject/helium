//! Terms that know their sort, and the operators that check it.

use crate::verify::smt::{Op, Sort, Symbol, Term};
use crate::vmir::{BinOp, Type};

/// A term with its sort, which a [`Term`] does not know.
#[derive(Clone, Debug)]
pub(super) struct Expr {
    pub(super) term: Term,
    pub(super) sort: Sort,
}

impl Expr {
    pub(super) fn new(term: Term, sort: Sort) -> Self {
        Self { term, sort }
    }

    pub(super) fn bool(term: Term) -> Self {
        Self::new(term, Sort::Bool)
    }

    /// `self == other`. Panics if their sorts differ.
    pub(super) fn eq(&self, other: &Expr) -> Term {
        assert_eq!(self.sort, other.sort, "{} == {}", self.term, other.term);
        Term::op(Op::Eq, [self.term.clone(), other.term.clone()])
    }

    /// The term if its sort is `sort`.
    pub(super) fn of_sort(self, sort: &Sort) -> Option<Term> {
        (self.sort == *sort).then_some(self.term)
    }
}

/// `f(args)`, of sort `ret`.
pub(super) fn app(f: &Symbol, args: &[Expr], ret: &Sort) -> Expr {
    let args: Vec<Term> = args.iter().map(|a| a.term.clone()).collect();
    Expr::new(Term::app(f.clone(), args), ret.clone())
}

/// `l op r`, or `None` when the operands are not both of `op`'s sort.
pub(super) fn binary(op: BinOp, l: Expr, r: Expr) -> Option<Expr> {
    let operand = match op.sort() {
        None => l.sort.clone(),
        Some(Type::Int) => Sort::Int,
        Some(Type::Real) => Sort::Real,
        Some(ty) => unreachable!("{op} takes {ty}"),
    };
    let (op, ret) = match op {
        BinOp::Eq => (Op::Eq, Sort::Bool),
        BinOp::LtI | BinOp::LtR => (Op::Lt, Sort::Bool),
        BinOp::AddI | BinOp::AddR => (Op::Add, operand.clone()),
        BinOp::SubI | BinOp::SubR => (Op::Sub, operand.clone()),
        BinOp::MulI | BinOp::MulR => (Op::Mul, operand.clone()),
        BinOp::DivI => (Op::Div, operand.clone()),
        BinOp::Mod => (Op::Mod, operand.clone()),
        BinOp::DivR => (Op::RealDiv, operand.clone()),
    };
    let args = [l.of_sort(&operand)?, r.of_sort(&operand)?];
    Some(Expr::new(Term::op(op, args), ret))
}

/// `cond ? then : els`, or `None` when the sorts do not fit.
pub(super) fn ite(cond: Expr, then: Expr, els: Expr) -> Option<Expr> {
    let sort = then.sort;
    let args = [cond.of_sort(&Sort::Bool)?, then.term, els.of_sort(&sort)?];
    Some(Expr::new(Term::op(Op::Ite, args), sort))
}

/// The cast of an `Int` to `Real`, or `None` when `e` is no `Int`.
pub(super) fn to_real(e: Expr) -> Option<Expr> {
    let term = Term::op(Op::ToReal, [e.of_sort(&Sort::Int)?]);
    Some(Expr::new(term, Sort::Real))
}
