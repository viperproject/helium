pub mod annotations;
pub mod cfg;
pub mod loops;
pub mod parsed;
pub mod typed;
pub mod units;
pub mod unsupported;
pub mod visit;
pub mod warnings;

mod globals;
mod interner;
mod parser;
mod typecheck;

pub use parsed::*;

pub use globals::{GlobalSignature, Globals, GlobalsCollector};
pub use interner::{IdentCollector, Interner};
pub use parser::viper_parser;
pub use typecheck::{TypeError, typecheck_program, typecheck_program_reporting};
