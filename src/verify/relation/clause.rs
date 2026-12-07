//! The clauses a recognized axiom compiles to.
//!
//! A [`Clause`] is `∀ vars. (∧ terms) ⟹ ∨ lits`: its variables range over the
//! values of their types, its [`Term`]s pin some variables to applications of
//! function symbols (`res = f(args)`), and its literals are relation atoms,
//! equalities, set memberships and subsets, each positive or negated. Function
//! terms are only ever *premises*: the closure grounds a clause over the
//! applications already in the e-graph and never builds a term.

use std::fmt;

use crate::vmir::{MemberId, Program, Type};

/// A predicate a literal applies to two variables.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Pred {
    /// A binary `Bool` domain function (see [`super::is_relation_symbol`]).
    Rel(MemberId),
    /// `x == y`.
    Eq,
    /// `x in s`, arguments `[x, s]`.
    Mem,
    /// `s subset t`.
    Sub,
}

/// A function symbol a [`Term`] applies.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FnSym {
    /// A domain function or constant (see [`super::is_function_symbol`]).
    Func(MemberId),
    /// The singleton set `Set(x)` of elements of this type.
    Singleton(Type),
}

/// `vars[res] = sym(vars[args])`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Term {
    pub sym: FnSym,
    pub args: Vec<usize>,
    pub res: usize,
}

/// `pred(vars[args[0]], vars[args[1]])`, or its negation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lit {
    pub pred: Pred,
    pub args: [usize; 2],
    pub pos: bool,
}

/// `∀ vars. (∧ terms) ⟹ ∨ lits`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Clause {
    /// The type of each variable.
    pub vars: Vec<Type>,
    /// The variables that are function applications, each defined once, in
    /// dependency order (a term's arguments are binders or earlier terms).
    pub terms: Vec<Term>,
    pub lits: Vec<Lit>,
}

impl Clause {
    /// How many literals are positive relation, membership or subset atoms:
    /// the clause is Horn (in the sense the closure decides completely) when
    /// this is at most one. Equalities do not count: the e-graph decides them,
    /// and a positive one is either a disequality premise or a merge.
    pub fn positive_atoms(&self) -> usize {
        self.lits
            .iter()
            .filter(|l| l.pos && l.pred != Pred::Eq)
            .count()
    }
}

// ---------------------------------------------------------------------------
// Display
// ---------------------------------------------------------------------------

/// A [`Clause`] rendered with the program's names: the negated literals as
/// premises, the positive ones as the conclusion, a variable that is a term
/// as that term (`R(x0, x1) ∧ R(x1, x2) ⟹ R(x0, x2)`, `R(x0, object())`).
pub struct Shown<'a>(pub &'a Program, pub &'a Clause);

impl Shown<'_> {
    fn var(&self, v: usize) -> String {
        let Some(t) = self.1.terms.iter().find(|t| t.res == v) else {
            return format!("x{v}");
        };
        let args: Vec<String> = t.args.iter().map(|&a| self.var(a)).collect();
        match &t.sym {
            FnSym::Func(m) => format!("{}({})", self.0.name(*m), args.join(", ")),
            FnSym::Singleton(_) => format!("Set({})", args.join(", ")),
        }
    }

    fn atom(&self, l: &Lit) -> String {
        let [a, b] = l.args.map(|v| self.var(v));
        match l.pred {
            Pred::Rel(m) => format!("{}({a}, {b})", self.0.name(m)),
            Pred::Eq => format!("{a} == {b}"),
            Pred::Mem => format!("{a} in {b}"),
            Pred::Sub => format!("{a} subset {b}"),
        }
    }
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let prem: Vec<String> = self
            .1
            .lits
            .iter()
            .filter(|l| !l.pos)
            .map(|l| self.atom(l))
            .collect();
        let concl: Vec<String> = self
            .1
            .lits
            .iter()
            .filter(|l| l.pos)
            .map(|l| self.atom(l))
            .collect();
        let concl = if concl.is_empty() {
            "false".to_string()
        } else {
            concl.join(" ∨ ")
        };
        if prem.is_empty() {
            write!(f, "{concl}")
        } else {
            write!(f, "{} ⟹ {concl}", prem.join(" ∧ "))
        }
    }
}
