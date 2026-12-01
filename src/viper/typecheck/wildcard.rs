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

use crate::viper::parsed::ast::*;
use crate::viper::walk::{AstWalkable, AstWalker};

use super::TypeError;

/// Check Silver's `wildcard` placement rules over one declaration. The first
/// violation in source order is the one reported.
pub(super) fn check_wildcard_usage(decl: &Declaration) -> Result<(), TypeError> {
    let mut checker = Checker {
        in_function: matches!(decl, Declaration::Function(_)),
        inside_access: false,
        found: None,
    };
    decl.walk(&mut checker);
    checker.found.map_or(Ok(()), Err)
}

struct Checker {
    /// Rule B does not apply in a function.
    in_function: bool,
    /// Under an access predicate (`acc(..)` or a predicate assertion `P(..)`),
    /// Silver's `insideAccessPredicateStatus`.
    inside_access: bool,
    found: Option<TypeError>,
}

impl Checker {
    fn hit(&mut self, e: TypeError) {
        self.found.get_or_insert(e);
    }

    /// Walk `f` with `inside_access` set to `inside`, restoring it after.
    fn inside<R>(&mut self, inside: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        let prev = std::mem::replace(&mut self.inside_access, inside);
        let r = f(self);
        self.inside_access = prev;
        r
    }
}

impl<'a> AstWalker<'a> for Checker {
    fn walk_acc_exp(&mut self, acc: &'a AccExp) {
        if !self.in_function
            && !matches!(&*acc.perm.kind, ExpKind::Const(ConstKind::Wildcard))
            && contains_wildcard(&acc.perm)
        {
            self.hit(TypeError::WildcardInCompoundPermission);
        }
        self.inside(true, |c| acc.walk_children(c));
    }

    fn walk_exp_kind(&mut self, exp: &'a ExpKind) {
        match exp {
            // `P(..)` as an assertion is Silver's `PredicateAccessPredicate`, so
            // its arguments are inside an access predicate.
            ExpKind::Call(call) if matches!(call.kind, Some(ExpCallKind::Predicate)) => {
                self.inside(true, |c| exp.walk_children(c))
            }
            // `perm(P(..))` names the predicate as a location (`CurrentPerm`),
            // not as an access predicate: its arguments keep the outer status.
            ExpKind::UnOp(UnOp::Perm, inner) => match &*inner.kind {
                ExpKind::Call(call) if matches!(call.kind, Some(ExpCallKind::Predicate)) => {
                    call.args.iter().for_each(|a| a.walk(self))
                }
                _ => exp.walk_children(self),
            },
            _ => exp.walk_children(self),
        }
    }

    fn walk_const(&mut self, c: &'a ConstKind) {
        if matches!(c, ConstKind::Wildcard) && !self.inside_access {
            self.hit(TypeError::WildcardOutsideAccessPredicate);
        }
        c.walk_children(self);
    }
}

/// Whether `exp` mentions `wildcard` anywhere.
fn contains_wildcard(exp: &Exp) -> bool {
    struct Find(bool);
    impl<'a> AstWalker<'a> for Find {
        fn walk_const(&mut self, c: &'a ConstKind) {
            self.0 |= matches!(c, ConstKind::Wildcard);
        }
    }
    let mut find = Find(false);
    exp.walk(&mut find);
    find.0
}
