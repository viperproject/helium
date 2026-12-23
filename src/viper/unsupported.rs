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

use crate::viper::parsed::ast::*;
use crate::viper::walk::{AstWalkable, AstWalker};

/// The first unsupported construct `decl` mentions, named as it is written in
/// the source, or `None` if the declaration is entirely within the fragment we
/// implement.
pub fn scan_declaration(decl: &Declaration) -> Option<&'static str> {
    let mut scan = Scan { found: None };
    decl.walk(&mut scan);
    scan.found
}

struct Scan {
    /// First hit wins: the walk keeps running (there is no early exit in the
    /// walker) but never overwrites what it already found, so the reported
    /// construct is the first one in source order.
    found: Option<&'static str>,
}

impl Scan {
    fn hit(&mut self, what: &'static str) {
        self.found.get_or_insert(what);
    }
}

/// Whether the expression asserts a permission via `acc(..)` or the shorthand
/// `P(..)`. Predicates in triggers, `unfolding` targets and `perm` queries
/// do not assert permissions. A `let` binding's value must itself be pure.
pub(crate) fn mentions_acc(exp: &Exp) -> bool {
    struct FindAcc(bool);
    impl<'a> AstWalker<'a> for FindAcc {
        fn walk_exp_kind(&mut self, exp: &'a ExpKind) {
            match exp {
                ExpKind::Acc(_) => self.0 = true,
                ExpKind::Call(call) if matches!(call.kind, Some(ExpCallKind::Predicate)) => {
                    self.0 = true
                }
                ExpKind::LetIn(_, _, body)
                | ExpKind::Quantifier(_, _, _, body)
                | ExpKind::Unfolding(_, body) => return body.walk(self),
                ExpKind::UnOp(UnOp::Perm, _) => return,
                _ => {}
            }
            exp.walk_children(self);
        }
    }
    let mut find = FindAcc(false);
    exp.walk(&mut find);
    find.0
}

/// Whether an expression contains an inhale-exhale pair `[A, B]` anywhere.
/// `[A, B]` is an assertion whatever its sides are, so an `acc`-free expression
/// that holds one is still not a pure fact.
pub(crate) fn mentions_pair(exp: &Exp) -> bool {
    struct FindPair(bool);
    impl<'a> AstWalker<'a> for FindPair {
        fn walk_bin_op(&mut self, op: &'a BinOp) {
            self.0 |= matches!(op, BinOp::InhaleExhale);
        }
    }
    let mut find = FindPair(false);
    exp.walk(&mut find);
    find.0
}

/// Whether an expression contains a `perm` that is not inside of a pair `[A, B]`.
pub(crate) fn mentions_perm_outside_pair(exp: &Exp) -> bool {
    struct FindPerm(bool);
    impl<'a> AstWalker<'a> for FindPerm {
        fn walk_exp_kind(&mut self, exp: &'a ExpKind) {
            match exp {
                ExpKind::BinOp(BinOp::InhaleExhale, ..) => {}
                ExpKind::UnOp(UnOp::Perm, _) => self.0 = true,
                _ => exp.walk_children(self),
            }
        }
    }
    let mut find = FindPerm(false);
    exp.walk(&mut find);
    find.0
}

/// Whether an expression contains an `old`, or only a labelled one (`old[L](e)`).
pub(crate) fn mentions_old(exp: &Exp, labelled_only: bool) -> bool {
    struct FindOld {
        labelled_only: bool,
        found: bool,
    }
    impl<'a> AstWalker<'a> for FindOld {
        fn walk_exp_kind(&mut self, exp: &'a ExpKind) {
            if let ExpKind::Old(label, _) = exp {
                self.found |= label.is_some() || !self.labelled_only;
            }
            exp.walk_children(self);
        }
    }
    let mut find = FindOld {
        labelled_only,
        found: false,
    };
    exp.walk(&mut find);
    find.found
}

/// Whether an expression contains a pair `[A, B]` with a permission in either
/// side.
pub(crate) fn mentions_acc_in_pair(exp: &Exp) -> bool {
    struct FindPair(bool);
    impl<'a> AstWalker<'a> for FindPair {
        fn walk_exp_kind(&mut self, exp: &'a ExpKind) {
            if let ExpKind::BinOp(BinOp::InhaleExhale, l, r) = exp {
                self.0 |= mentions_acc(l) || mentions_acc(r);
            }
            exp.walk_children(self);
        }
    }
    let mut find = FindPair(false);
    exp.walk(&mut find);
    find.0
}

impl<'a> AstWalker<'a> for Scan {
    fn walk_exp_kind(&mut self, exp: &'a ExpKind) {
        match exp {
            ExpKind::Unsupported(what) => self.hit(what),
            ExpKind::MagicWand(..) => self.hit("magic wand `--*`"),
            ExpKind::ForPerm(..) => self.hit("forperm"),
            _ => {}
        }
        exp.walk_children(self);
    }

    fn walk_statement(&mut self, stmt: &'a Statement) {
        if let StatementKind::Unsupported(what) = &stmt.kind {
            self.hit(what);
        }
        stmt.walk_children(self);
    }

    fn walk_const(&mut self, c: &'a ConstKind) {
        if matches!(c, ConstKind::Epsilon) {
            // Lowering `epsilon` to any concrete fraction changes what the
            // program means; Viper's `epsilon` is an unspecified positive
            // amount.
            self.hit("epsilon");
        }
        c.walk_children(self);
    }

    fn walk_import(&mut self, import: &'a Import) {
        // The path is never read, so every name the imported file would have
        // provided is simply missing.
        self.hit("import");
        import.walk_children(self);
    }
}
