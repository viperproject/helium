//! Stage 2: the typechecked Viper AST, produced by `typecheck` and consumed
//! by translation.

pub mod ast;
pub mod display;
mod trigger;

pub use ast::*;
pub use display::{Show, show};
pub(crate) use trigger::{TrigNode, TriggerExt};
