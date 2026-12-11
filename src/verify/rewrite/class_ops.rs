//! Small reads and unions on e-classes shared by the hand-written rules.

use egg::{EGraph, Id};

use crate::verify::analysis::ConstFold;
use crate::verify::lang::Symbolic;
use crate::vmir::Literal;

/// The known boolean of a class, per `ConstFold`. Subsumes matching a literal
/// node (the analysis is seeded by literals), so this fires at least wherever
/// the old `true`/`false` patterns did.
pub(super) fn known_bool(egraph: &EGraph<Symbolic, ConstFold>, class: Id) -> Option<bool> {
    match egraph[class].data.known() {
        Some(Literal::Bool(b)) => Some(*b),
        _ => None,
    }
}

/// `a ≡ b`, skipped when it already holds.
pub(super) fn union_classes(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    a: Id,
    b: Id,
    changed: &mut Vec<Id>,
) {
    if egraph.find(a) != egraph.find(b) && egraph.union(a, b) {
        changed.push(egraph.find(a));
    }
}

/// `a ≡ lit`, skipped when `a` is already known to be `lit`: a class whose
/// `ConstFold` value is a literal already holds the literal's node
/// (`ConstFold::modify` merges it in), so the union would be a no-op. Most
/// derivations are such repeats.
pub(super) fn union_lit(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    a: Id,
    lit: Literal,
    changed: &mut Vec<Id>,
) {
    if egraph[egraph.find(a)].data.known() == Some(&lit) {
        return;
    }
    let lit = egraph.add(Symbolic::Lit(lit));
    if egraph.union(a, lit) {
        changed.push(egraph.find(a));
    }
}

/// Whether `class` is known to be `lit`.
pub(super) fn is_lit(egraph: &EGraph<Symbolic, ConstFold>, class: Id, lit: &Literal) -> bool {
    egraph[egraph.find(class)].data.known() == Some(lit)
}
