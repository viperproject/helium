//! A location has one value: wherever two holders both hold a positive share of
//! it, their values agree. The fact itself is here; the heap states it at three
//! moments:
//!
//! - **a merge** of two single chunks at one address ([`joint_value`]);
//! - **a read** that meets several holders (`view::value_at`);
//! - **an exhale**, before it takes from a holder (`Heap::consume`): ground
//!   pairs are agreed at once (`Shares::assume_agreement`), and each set taken
//!   from agrees with every other set, quantified over the locations both hold
//!   (`amount::assume_sets_agree`). Without this, a value that only one holder
//!   was known to have would be lost with that holder.
//!
//! The fact is [`assume_agree`]. Which amounts it is conditional on is the
//! caller's: an amount already **known** positive (proven under the pc) is left
//! out of the antecedent, so the agreement fires as soon as the others are, and
//! two known amounts need no antecedent at all.
//!
//! Silicon's `combineSnapshots` splits the same ways. When neither amount is
//! known positive it mints a fresh snapshot constrained by both implications
//! ("it is not sound to use t1 or t2 and constrain it"); [`joint_value`] makes
//! the same statement total instead, case-analysing the value on the first
//! amount, which is strictly more precise and needs no fresh symbol.

use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::heap::cond::Lit;
use crate::vmir::Polarity;

/// Assume `a == b` wherever everything in `held` and `guard` holds:
/// `(guard ∧ ⋀ held) ⇒ a == b`. `held` lists the conditions under which each value is
/// held, innermost first (the order the implication chain folds), `guard` is a pc,
/// outermost first. Nothing when the two are one e-class already.
pub(super) fn assume_agree(ctx: &mut VerifyContext<'_>, a: Id, b: Id, held: &[Id], guard: &[Lit]) {
    if ctx.egraph.find(a) == ctx.egraph.find(b) {
        return;
    }
    let eq = expr!(ctx, { a } == { b });
    let held = held.iter().map(|&h| (h, Polarity::Positive));
    ctx.assume_guarded(eq, held.chain(guard.iter().rev().copied()));
}

/// The value of a location two chunks hold at once — `va` where `ha` says that the
/// first holds something, `vb` where `hb` does — under the path condition `pc`, with the
/// agreement between them assumed. `known` says which amounts are already
/// known positive there:
///
/// - **both** — the values are one where `pc` holds: the classes are collapsed
///   outright when `pc` is empty, the cheap common case (a loop frame restore
///   carrying a value across a cut), and agree under `pc` otherwise.
/// - **one** — its value, agreeing with the other's wherever that one is held.
/// - **neither** — `ha ? va : vb` (intentionally asymmetric: where the first is
///   empty the value is `vb`'s), agreeing wherever both are held.
pub(super) fn joint_value(
    ctx: &mut VerifyContext<'_>,
    (ha, va): (Id, Id),
    (hb, vb): (Id, Id),
    known: (bool, bool),
    pc: &[Lit],
) -> Id {
    match known {
        // Collapsed outright only when that is true on every path: the amounts
        // were shown positive under `pc`, and on a path outside it these two
        // chunks may not exist. There the agreement is guarded like any other.
        (true, true) if pc.is_empty() => {
            ctx.union(va, vb);
            va
        }
        (true, true) => {
            assume_agree(ctx, va, vb, &[], pc);
            va
        }
        (true, false) => {
            assume_agree(ctx, va, vb, &[hb], pc);
            va
        }
        (false, true) => {
            assume_agree(ctx, vb, va, &[ha], pc);
            vb
        }
        (false, false) => {
            assume_agree(ctx, va, vb, &[hb, ha], pc);
            expr!(ctx, if {ha} then {va} else {vb})
        }
    }
}
