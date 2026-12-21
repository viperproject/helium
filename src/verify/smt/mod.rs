//! A solver-independent interface for SMT queries, shaped after SMT-LIB 2.7.
//!
//! The types follow the standard's grammar ([`Sort`], [`Term`],
//! [`Declaration`]), the [`Solver`] methods its commands, and `Display` prints
//! SMT-LIB text. Where Helium needs less than the standard offers, the type
//! leaves it out rather than have every backend reject it:
//!
//! * Sorts and datatypes are monomorphic: Helium instantiates generics before
//!   it gets here, so there is no `par` and no `as`.
//! * `=`, `=>`, `-` and the comparisons take two operands; the standard's
//!   chained forms are left out.
//! * Declarations are global, as under `(set-option :global-declarations
//!   true)`: `pop` takes back assertions only.
//!
//! One folder per backend: [`z3`] always, `cvc5` under the Cargo feature of
//! that name. A backend turns each term into the solver's own in memory; no
//! SMT-LIB text is involved.

use std::fmt;

#[cfg(feature = "cvc5")]
pub mod cvc5;
mod decl;
mod sort;
mod term;
#[cfg(test)]
mod tests;
pub mod z3;

pub use decl::{ConstructorDec, DatatypeDec, Declaration, FunctionDec, SelectorDec};
pub use sort::{Sort, Symbol};
pub use term::{Binder, Function, Literal, Op, Quantifier, SortedVar, Term};

/// The answer to a `check-sat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SatResult {
    Sat,
    Unsat,
    Unknown,
}

/// An incremental SMT solver, one method per SMT-LIB command.
///
/// The caller sends well-formed input: declared before use, well-sorted, no
/// name declared twice. A backend panics on anything else, since it means the
/// translation producing the terms is wrong.
pub trait Solver {
    /// `declare-sort`, `declare-fun` or `declare-datatypes`. Lasts for the
    /// solver's life, whatever scope it was made in.
    fn declare(&mut self, declaration: &Declaration);
    /// `(assert term)`.
    fn assert(&mut self, term: &Term);
    /// `(push levels)`.
    fn push(&mut self, levels: u32);
    /// `(pop levels)`.
    fn pop(&mut self, levels: u32);
    /// `(check-sat)`.
    fn check_sat(&mut self) -> SatResult {
        self.check_sat_assuming(&[])
    }
    /// `(check-sat-assuming (assumptions))`. The standard allows only literals
    /// here; like Z3's and cvc5's own interfaces, this takes any `Bool` term.
    fn check_sat_assuming(&mut self, assumptions: &[Term]) -> SatResult;
    /// The resource units spent over the solver's life, as in `(get-info
    /// :all-statistics)`, in the units of its resource limit. `None` if the
    /// backend does not report them.
    fn resources_used(&self) -> Option<u64> {
        None
    }
}

/// What a name means inside a term: the innermost quantifier or `let` binding
/// it, or else (`None`) a declared function.
fn lookup<'a, T>(scope: &'a [(Symbol, T)], name: &Symbol) -> Option<&'a T> {
    scope.iter().rev().find(|(n, _)| n == name).map(|(_, t)| t)
}

/// `items`, each after a space.
fn write_spaced<T: fmt::Display>(
    f: &mut fmt::Formatter,
    items: impl IntoIterator<Item = T>,
) -> fmt::Result {
    items.into_iter().try_for_each(|item| write!(f, " {item}"))
}

/// `(a b c)`.
fn write_list<T: fmt::Display>(
    f: &mut fmt::Formatter,
    items: impl IntoIterator<Item = T>,
) -> fmt::Result {
    f.write_str("(")?;
    for (i, item) in items.into_iter().enumerate() {
        if i > 0 {
            f.write_str(" ")?;
        }
        write!(f, "{item}")?;
    }
    f.write_str(")")
}
