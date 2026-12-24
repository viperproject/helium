//! Where `wildcard` may be written: Silver's two consistency rules, mirrored.
//!
//! Silver (`ast/utility/Consistency.scala`) rejects a program that breaks either
//! rule, so a hit here is an error in the input, not an unsupported construct.
//!
//! - **A: inside an access predicate only** (`checkContextDependentConsistency`).
//!   A `wildcard` must sit somewhere under an `acc(..)` or a predicate assertion
//!   `P(..)`: `perm(x.f) >= wildcard` and `assert wildcard > none` are rejected.
//!   This rule holds in every declaration.
//! - **B: the whole amount** (`checkWildcardUsage`). An access predicate whose
//!   amount *contains* a `wildcard` must have the bare `wildcard` as that amount:
//!   `acc(x.f, b ? wildcard : none)` and `acc(x.f, wildcard + 1/2)` are rejected.
//!   Since silver#816 (Dec 2024) Silver skips this rule in a `function`
//!   (contracts and body) unless `--respectFunctionPrePermAmounts` is set.
//!   Helium has no legacy mode, so a function always takes the default.
//!
//! Only the bare `wildcard` is lowered (to `PermVal::Wildcard`): a wildcard is
//! never rewritten into some other amount. Whatever else the rules let through
//! reaches `translate::pure_exp::lower_literal` and is reported as unsupported.
//! That covers a compound amount in a function (`acc(x.f, b ? wildcard : none)`)
//! and a `wildcard` inside an access predicate but outside its amount
//! (`acc(g(wildcard).f, 1/2)`).

use crate::message::Message;
use crate::position::Position;
use crate::viper::parsed::ast::*;
use crate::viper::visit::AstVisitor;

/// Check Silver's `wildcard` placement rules over one declaration. The first
/// violation in source order is the one reported.
pub(super) fn check_wildcard_usage(decl: &Declaration) -> Result<(), Message> {
    let mut checker = Checker {
        in_function: matches!(decl, Declaration::Function(_)),
        inside_access: false,
        found: None,
    };
    checker.visit(decl);
    checker.found.map_or(Ok(()), Err)
}

struct Checker {
    /// Rule B does not apply in a function.
    in_function: bool,
    /// Under an access predicate (`acc(..)` or a predicate assertion `P(..)`),
    /// Silver's `insideAccessPredicateStatus`.
    inside_access: bool,
    found: Option<Message>,
}

impl Checker {
    fn hit(&mut self, text: &str, position: Position) {
        let error = || Message::error(text).at(position);
        self.found.get_or_insert_with(error);
    }

    /// Walk `f` with `inside_access` set to `inside`, restoring it after.
    fn inside<R>(&mut self, inside: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        let prev = std::mem::replace(&mut self.inside_access, inside);
        let r = f(self);
        self.inside_access = prev;
        r
    }
}

impl AstVisitor for Checker {
    fn visit_acc_exp(&mut self, acc: &AccExp) {
        if !self.in_function
            && !matches!(&*acc.perm.kind, ExpKind::Const(ConstKind::Wildcard))
            && contains_wildcard(&acc.perm)
        {
            self.hit(
                "`wildcard` can only be the whole amount of an access predicate",
                acc.perm.pos,
            );
        }
        self.inside(true, |c| c.visit_inner(acc));
    }

    fn visit_exp(&mut self, exp: &Exp) {
        match &*exp.kind {
            // `P(..)` as an assertion is Silver's `PredicateAccessPredicate`, so
            // its arguments are inside an access predicate.
            ExpKind::Call(call) if matches!(call.kind, Some(ExpCallKind::Predicate)) => {
                self.inside(true, |c| c.visit_inner(exp))
            }
            // `perm(P(..))` names the predicate as a location (`CurrentPerm`),
            // not as an access predicate: its arguments keep the outer status.
            ExpKind::UnOp(UnOp::Perm, inner) => match &*inner.kind {
                ExpKind::Call(call) if matches!(call.kind, Some(ExpCallKind::Predicate)) => {
                    call.args.iter().for_each(|a| self.visit(a))
                }
                _ => self.visit_inner(exp),
            },
            ExpKind::Const(ConstKind::Wildcard) if !self.inside_access => {
                self.hit("`wildcard` is only allowed in an access predicate", exp.pos)
            }
            _ => self.visit_inner(exp),
        }
    }
}

/// Whether `exp` mentions `wildcard` anywhere.
fn contains_wildcard(exp: &Exp) -> bool {
    struct Find(bool);
    impl AstVisitor for Find {
        fn enter_const_kind(&mut self, c: &ConstKind) {
            self.0 |= matches!(c, ConstKind::Wildcard);
        }
    }
    let mut find = Find(false);
    find.visit(exp);
    find.0
}
