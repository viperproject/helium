//! What a user must know about a file to read its verdicts right.
//!
//! A warning is about declarations whose verdicts are right, but say less than
//! the source may lead a reader to think. It changes no verdict and not the
//! exit code. If ignoring a construct would make a verdict wrong, the
//! declaration is rejected instead ([`crate::viper::unsupported`]).

use serde::Serialize;

use crate::viper::Interner;
use crate::viper::parsed::ast::*;
use crate::viper::units::unit_name_interned;
use crate::viper::walk::{AstWalkable, AstWalker};

/// One thing to know about a file, with everything in the file it applies to.
/// Its text gives only their number: a large file can have thousands.
#[derive(Debug, Serialize)]
pub struct Warning {
    pub message: &'static str,
    /// The names of the declarations it applies to, in source order.
    pub members: Vec<String>,
}

impl std::fmt::Display for Warning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} (members: {}, `--json` names them)",
            self.message,
            self.members.len()
        )
    }
}

/// The warnings for a program whose macros are expanded, so that a member is
/// named also for what a macro puts into it.
pub fn warnings(program: &Program, interner: &Interner) -> Vec<Warning> {
    let decreases = Warning {
        message: "`decreases` is ignored, termination is not checked",
        members: program
            .0
            .iter()
            .filter(|decl| has_decreases(decl))
            .map(|decl| unit_name_interned(decl, interner))
            .collect(),
    };
    [decreases]
        .into_iter()
        .filter(|warning| !warning.members.is_empty())
        .collect()
}

/// Whether `decl` has a `decreases` clause, in its contract or at a loop.
fn has_decreases(decl: &Declaration) -> bool {
    struct FindDecreases(bool);
    impl<'a> AstWalker<'a> for FindDecreases {
        fn walk_decreases(&mut self, _: &'a Decreases) {
            self.0 = true;
        }
    }
    let mut find = FindDecreases(false);
    decl.walk(&mut find);
    find.0
}
