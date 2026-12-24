//! What a user must know about a file to read its verdicts right.
//!
//! A warning is about declarations whose verdicts are right, but say less than
//! the source may lead a reader to think. It changes no verdict and not the
//! exit code. If ignoring a construct would make a verdict wrong, the
//! declaration is rejected instead ([`crate::viper::unsupported`]).

use crate::message::Message;
use crate::position::Position;
use crate::viper::Interner;
use crate::viper::parsed::ast::*;
use crate::viper::units::unit_name_interned;
use crate::viper::visit::AstVisitor;

/// The warnings for a program whose macros are expanded, so that a member is
/// named also for what a macro puts into it. There is one of each kind, at the first
/// place that it is about: a large file can have thousands.
pub fn warnings(program: &Program, interner: &Interner) -> Vec<Message> {
    let mut decreases = Message::warning("`decreases` is ignored, termination is not checked")
        .note("a postcondition holds only if the call returns");
    for decl in &program.0 {
        if let Some(position) = first_decreases(decl) {
            let member = unit_name_interned(decl, interner);
            decreases = decreases.at(position).about(member);
        }
    }
    let others = decreases.members.len().saturating_sub(1);
    if others > 0 {
        let plural = if others == 1 { "" } else { "s" };
        let note =
            format!("the same holds for {others} other member{plural}, which `--json` names");
        decreases = decreases.note(note);
    }
    [decreases]
        .into_iter()
        .filter(|warning| !warning.members.is_empty())
        .collect()
}

/// Where the first `decreases` clause of `decl` is, in its contract or at a loop.
fn first_decreases(decl: &Declaration) -> Option<Position> {
    struct FindDecreases(Option<Position>);
    impl AstVisitor for FindDecreases {
        fn visit_decreases(&mut self, decreases: &Decreases) {
            self.0.get_or_insert(decreases.pos);
        }
    }
    let mut find = FindDecreases(None);
    find.visit(decl);
    find.0
}
