//! SMT-LIB symbols and sorts.

use std::fmt;
use std::rc::Rc;

/// A `symbol`: the name of a sort, function, constructor, selector or
/// variable. Holds the bare name; `Display` quotes it (`|a b|`) where SMT-LIB
/// requires it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(Rc<str>);

/// SMT-LIB's reserved words, the command names among them. A name equal to one
/// is quoted.
const RESERVED: &[&str] = &[
    "!",
    "_",
    "as",
    "BINARY",
    "DECIMAL",
    "exists",
    "HEXADECIMAL",
    "forall",
    "lambda",
    "let",
    "match",
    "NUMERAL",
    "par",
    "STRING",
    "assert",
    "check-sat",
    "check-sat-assuming",
    "declare-const",
    "declare-datatype",
    "declare-datatypes",
    "declare-fun",
    "declare-sort",
    "declare-sort-parameter",
    "define-const",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "define-sort",
    "echo",
    "exit",
    "get-assertions",
    "get-assignment",
    "get-info",
    "get-model",
    "get-option",
    "get-proof",
    "get-unsat-assumptions",
    "get-unsat-core",
    "get-value",
    "pop",
    "push",
    "reset",
    "reset-assertions",
    "set-info",
    "set-logic",
    "set-option",
];

impl Symbol {
    /// Panics on `|` and `\`, which SMT-LIB cannot express even quoted.
    pub fn new(name: &str) -> Self {
        assert!(
            !name.contains(['|', '\\']),
            "`{name}` is not expressible as an SMT-LIB symbol"
        );
        Self(name.into())
    }

    /// The name without quotes.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    fn is_simple(&self) -> bool {
        !self.0.is_empty()
            && !self.0.starts_with(|c: char| c.is_ascii_digit())
            && !RESERVED.contains(&&*self.0)
            && self
                .0
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c))
    }
}

impl From<&str> for Symbol {
    fn from(name: &str) -> Self {
        Self::new(name)
    }
}

impl From<String> for Symbol {
    fn from(name: String) -> Self {
        Self::new(&name)
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.is_simple() {
            f.write_str(&self.0)
        } else {
            write!(f, "|{}|", self.0)
        }
    }
}

/// A `sort`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Bool,
    Int,
    Real,
    /// An uninterpreted sort ([`Declaration::Sort`](super::Declaration::Sort))
    /// or a datatype ([`Declaration::Datatypes`](super::Declaration::Datatypes)).
    Named(Symbol),
}

impl Sort {
    pub fn named(name: impl Into<Symbol>) -> Self {
        Self::Named(name.into())
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Sort::Bool => f.write_str("Bool"),
            Sort::Int => f.write_str("Int"),
            Sort::Real => f.write_str("Real"),
            Sort::Named(name) => name.fmt(f),
        }
    }
}
