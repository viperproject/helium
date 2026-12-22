//! Stage 2: the typechecked Viper AST, produced by `typecheck` and consumed
//! by translation.

pub mod ast;
mod trigger;

pub use ast::*;
pub(crate) use trigger::{ExtNode, TrigNode, TriggerExt};
