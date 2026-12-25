//! Naming the Viper constructs this verifier does not implement.
//!
//! Everything that reaches here is *parseable*: the grammar accepts the whole
//! surface syntax it can recognise, and turns the parts we do not implement
//! into `ExpKind::Unsupported` / `StatementKind::Unsupported` markers or into
//! ordinary nodes we then refuse here (a magic wand, `epsilon`).
//! One scan per declaration is what lets the pipeline report "this declaration
//! uses `package`" and carry on with the rest of the file, instead of dying at
//! the first construct with a parse error that names something else.
//!
//! The rule this module encodes: **if we cannot give a construct its Viper
//! meaning, the declaration that mentions it does not verify.** Constructs we
//! merely lower differently belong in the documentation, and those we drop
//! (`decreases`) in [`crate::viper::warnings`], not here — a scan hit means the
//! declaration is rejected.

use crate::message::Message;
use crate::position::Position;
use crate::viper::parsed::ast::*;
use crate::viper::visit::AstVisitor;

/// An error for the first unsupported construct `decl` mentions, or `None` if the
/// declaration is entirely within the fragment we implement.
pub fn scan_declaration(decl: &Declaration) -> Option<Message> {
    let mut scan = Scan { found: None };
    scan.visit(decl);
    scan.found
}

struct Scan {
    /// First hit wins: the visit keeps running (there is no early exit from
    /// it) but never overwrites what it already found, so the reported
    /// construct is the first one in source order.
    found: Option<Message>,
}

impl Scan {
    /// `what` is the construct as it is written in the source.
    fn hit(&mut self, what: &str, position: Position) {
        let error = || Message::unsupported(what).at(position);
        self.found.get_or_insert_with(error);
    }
}

/// Whether the expression asserts a permission via `acc(..)` or the shorthand
/// `P(..)`. Predicates in triggers, `unfolding` targets and `perm` queries
/// do not assert permissions. A `let` binding's value must itself be pure.
pub(crate) fn mentions_acc(exp: &Exp) -> bool {
    struct FindAcc(bool);
    impl AstVisitor for FindAcc {
        fn visit_exp_kind(&mut self, exp: &ExpKind) {
            match exp {
                ExpKind::Acc(_) => self.0 = true,
                ExpKind::Call(call) if matches!(call.kind, Some(ExpCallKind::Predicate)) => {
                    self.0 = true
                }
                ExpKind::LetIn(_, _, body)
                | ExpKind::Quantifier(_, _, _, body)
                | ExpKind::Unfolding(_, body) => return self.visit(body),
                ExpKind::UnOp(UnOp::Perm, _) => return,
                _ => {}
            }
            self.visit_inner(exp);
        }
    }
    let mut find = FindAcc(false);
    find.visit(exp);
    find.0
}

/// Whether an expression contains an inhale-exhale pair `[A, B]` anywhere.
/// `[A, B]` is an assertion whatever its sides are, so an `acc`-free expression
/// that holds one is still not a pure fact.
pub(crate) fn mentions_pair(exp: &Exp) -> bool {
    struct FindPair(bool);
    impl AstVisitor for FindPair {
        fn enter_bin_op(&mut self, op: &BinOp) {
            self.0 |= matches!(op, BinOp::InhaleExhale);
        }
    }
    let mut find = FindPair(false);
    find.visit(exp);
    find.0
}

/// Whether an expression contains a `perm` that is not inside of a pair `[A, B]`.
pub(crate) fn mentions_perm_outside_pair(exp: &Exp) -> bool {
    struct FindPerm(bool);
    impl AstVisitor for FindPerm {
        fn visit_exp_kind(&mut self, exp: &ExpKind) {
            match exp {
                ExpKind::BinOp(BinOp::InhaleExhale, ..) => {}
                ExpKind::UnOp(UnOp::Perm, _) => self.0 = true,
                _ => self.visit_inner(exp),
            }
        }
    }
    let mut find = FindPerm(false);
    find.visit(exp);
    find.0
}

/// Whether an expression contains an `old`, or only a labelled one (`old[L](e)`).
pub(crate) fn mentions_old(exp: &Exp, labelled_only: bool) -> bool {
    struct FindOld {
        labelled_only: bool,
        found: bool,
    }
    impl AstVisitor for FindOld {
        fn enter_exp_kind(&mut self, exp: &ExpKind) {
            if let ExpKind::Old(label, _) = exp {
                self.found |= label.is_some() || !self.labelled_only;
            }
        }
    }
    let mut find = FindOld {
        labelled_only,
        found: false,
    };
    find.visit(exp);
    find.found
}

/// Whether an expression contains a pair `[A, B]` with a permission in either
/// side.
pub(crate) fn mentions_acc_in_pair(exp: &Exp) -> bool {
    struct FindPair(bool);
    impl AstVisitor for FindPair {
        fn enter_exp_kind(&mut self, exp: &ExpKind) {
            if let ExpKind::BinOp(BinOp::InhaleExhale, l, r) = exp {
                self.0 |= mentions_acc(l) || mentions_acc(r);
            }
        }
    }
    let mut find = FindPair(false);
    find.visit(exp);
    find.0
}

impl AstVisitor for Scan {
    fn enter_exp(&mut self, exp: &Exp) {
        match &*exp.kind {
            ExpKind::Unsupported(what) => self.hit(what, exp.pos),
            ExpKind::MagicWand(..) => self.hit("the magic wand `--*`", exp.pos),
            ExpKind::ForPerm(..) => self.hit("`forperm`", exp.pos),
            // Lowering `epsilon` to any concrete fraction changes what the
            // program means; Viper's `epsilon` is an unspecified positive
            // amount.
            ExpKind::Const(ConstKind::Epsilon) => self.hit("`epsilon`", exp.pos),
            _ => {}
        }
    }

    fn enter_statement(&mut self, stmt: &Statement) {
        if let StatementKind::Unsupported(what) = &stmt.kind {
            self.hit(what, stmt.pos);
        }
    }

    fn enter_import(&mut self, import: &Import) {
        // The path is never read, so every name the imported file would have
        // provided is simply missing.
        self.hit("`import`", import.pos);
    }
}
