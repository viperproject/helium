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

    /// The term. Panics if its sort is not `sort`.
    pub(super) fn of_sort(self, sort: &Sort) -> Term {
        assert_eq!(self.sort, *sort, "the sort of {}", self.term);
        self.term
    }
}

/// `f(args)`, of sort `ret`. The solver checks the sorts of `args`.
pub(super) fn app(f: &Symbol, args: &[Expr], ret: &Sort) -> Expr {
    let args: Vec<Term> = args.iter().map(|a| a.term.clone()).collect();
    Expr::new(Term::app(f.clone(), args), ret.clone())
}

/// `l op r`. Panics if the operands are not both of `op`'s sort, or, for `==`, not
/// of the same sort.
pub(super) fn binary(op: BinOp, l: Expr, r: Expr) -> Expr {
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
    let args = [l.of_sort(&operand), r.of_sort(&operand)];
    Expr::new(Term::op(op, args), ret)
}

/// `cond ? then : els`. Panics if the sorts do not fit.
pub(super) fn ite(cond: Expr, then: Expr, els: Expr) -> Expr {
    let sort = then.sort;
    let args = [cond.of_sort(&Sort::Bool), then.term, els.of_sort(&sort)];
    Expr::new(Term::op(Op::Ite, args), sort)
}

/// The cast of an `Int` to `Real`.
pub(super) fn to_real(e: Expr) -> Expr {
    Expr::new(Term::op(Op::ToReal, [e.of_sort(&Sort::Int)]), Sort::Real)
}
