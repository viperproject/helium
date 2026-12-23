//! Stage 1: the initial parsed Viper AST, mutated in place by the
//! interner/macro/disambiguator passes before typechecking.

pub mod ast;
pub mod passes;

mod ast_ext;
mod builtins;

pub use ast::*;
pub use passes::{disambiguate, disambiguate_reporting, inline_macros};
