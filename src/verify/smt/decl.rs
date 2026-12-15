//! SMT-LIB declarations: sorts, functions and algebraic datatypes.

use super::{Sort, Symbol, write_list, write_spaced};
use std::fmt;

/// A declaring command. `Display` prints the whole command.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Declaration {
    /// `(declare-sort name 0)`: an uninterpreted sort.
    Sort(Symbol),
    /// `(declare-fun ...)`.
    Fun(FunctionDec),
    /// `(declare-datatypes ...)`: these datatypes may refer to each other, and
    /// to themselves, in any order. Any other sort in a selector must already
    /// be declared.
    Datatypes(Vec<DatatypeDec>),
}

/// `name (params) ret`: an uninterpreted function; without parameters, a
/// constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionDec {
    pub name: Symbol,
    pub params: Vec<Sort>,
    pub ret: Sort,
}

/// A datatype with its constructors, at least one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DatatypeDec {
    pub name: Symbol,
    pub constructors: Vec<ConstructorDec>,
}

/// `(name selector*)`: declares the function `name`, one function per
/// selector, and the tester `(_ is name)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstructorDec {
    pub name: Symbol,
    pub selectors: Vec<SelectorDec>,
}

/// `(name sort)`: a constructor's field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectorDec {
    pub name: Symbol,
    pub sort: Sort,
}

impl Declaration {
    pub fn sort(name: impl Into<Symbol>) -> Self {
        Self::Sort(name.into())
    }

    pub fn fun(name: impl Into<Symbol>, params: impl Into<Vec<Sort>>, ret: Sort) -> Self {
        Self::Fun(FunctionDec {
            name: name.into(),
            params: params.into(),
            ret,
        })
    }

    /// `(declare-const name sort)`, which SMT-LIB defines as the nullary
    /// `declare-fun`.
    pub fn constant(name: impl Into<Symbol>, sort: Sort) -> Self {
        Self::fun(name, [], sort)
    }
}

impl DatatypeDec {
    pub fn new(name: impl Into<Symbol>, constructors: impl Into<Vec<ConstructorDec>>) -> Self {
        Self {
            name: name.into(),
            constructors: constructors.into(),
        }
    }
}

impl ConstructorDec {
    pub fn new<S: Into<Symbol>>(
        name: impl Into<Symbol>,
        selectors: impl IntoIterator<Item = (S, Sort)>,
    ) -> Self {
        Self {
            name: name.into(),
            selectors: selectors
                .into_iter()
                .map(|(name, sort)| SelectorDec {
                    name: name.into(),
                    sort,
                })
                .collect(),
        }
    }

    /// A constructor without fields.
    pub fn nullary(name: impl Into<Symbol>) -> Self {
        Self {
            name: name.into(),
            selectors: vec![],
        }
    }
}

impl fmt::Display for Declaration {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Declaration::Sort(name) => write!(f, "(declare-sort {name} 0)"),
            Declaration::Fun(FunctionDec { name, params, ret }) => {
                write!(f, "(declare-fun {name} ")?;
                write_list(f, params)?;
                write!(f, " {ret})")
            }
            Declaration::Datatypes(datatypes) => {
                f.write_str("(declare-datatypes ")?;
                write_list(f, datatypes.iter().map(|d| format!("({} 0)", d.name)))?;
                f.write_str(" ")?;
                write_list(f, datatypes)?;
                f.write_str(")")
            }
        }
    }
}

/// The standard's `datatype_dec`, which leaves out the datatype's name.
impl fmt::Display for DatatypeDec {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write_list(f, &self.constructors)
    }
}

impl fmt::Display for ConstructorDec {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "({}", self.name)?;
        write_spaced(f, &self.selectors)?;
        f.write_str(")")
    }
}

impl fmt::Display for SelectorDec {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "({} {})", self.name, self.sort)
    }
}
