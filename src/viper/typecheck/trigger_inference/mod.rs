//! Triggers for a `forall` that states none. An `exists` is a negated `forall`
//! here.
//!
//! None of this is our own: we just adopted the algorithm of Viper ([`viper`])
//! and, for a `forall` that it finds no trigger for, the one of Z3 ([`z3`]).
//! Silicon does the same: it leaves such a `forall` without a trigger, and Z3
//! then infers one. This is mostly the case where only a field read or a
//! nested `forall` mentions a binder.
//!
//! Three things hold for both:
//!
//! - A binder that the body does not mention is dropped, as Z3 does when it
//!   simplifies the formula. In Silicon, Viper's algorithm finds nothing for
//!   such a `forall` and Z3 chooses the trigger; here Viper's still comes first.
//!   A binder in the value of an unused `let` counts as mentioned here, but not
//!   in Z3.
//! - A field read `e.f` is, as a trigger, a location ([`TriggerTerm::Location`]).
//!   Below the root of a trigger it stands for the value in the quantifier's own
//!   heap, so a read in another heap (in `old` or `unfolding`) is not used there.
//! - A term that is far larger than the body once its `let`s are expanded is not
//!   used ([`Terms::is_too_large`]). Z3 shares equal subterms, our triggers do
//!   not.

mod terms;
mod viper;
mod z3;

use super::PureExt;
use crate::viper::annotations::InstDepth;
use crate::viper::interner::Interner;
use crate::viper::typed::{Forall, Ident, TriggerTerm, TypedIdent, TypedPureExp};
use terms::Terms;

/// How many binders one inference can add. No program needs many: each stands
/// for an operator inside a single trigger.
const FRESH_BINDERS: usize = 16;

/// The name of the `i`-th added binder, which no program can contain.
fn fresh_name(i: usize) -> String {
    format!("_#{i}")
}

/// Intern the names that [`infer`] gives to the binders it adds.
pub(super) fn intern_fresh_names(interner: &mut Interner) {
    for i in 0..FRESH_BINDERS {
        interner.get_or_intern(fresh_name(i));
    }
}

/// `forall bound :: body` with inferred triggers, or `None` if there are none.
///
/// The result can have fewer binders than `bound`, without those that `body`
/// does not mention, and more, with those of nested `forall`s and those that
/// stand for an operator in a trigger. If it has none, it is just its body and
/// has no triggers.
pub(super) fn infer<Ext: PureExt>(
    mut bound: Vec<TypedIdent>,
    mut body: TypedPureExp<Ext>,
    interner: &Interner,
) -> Option<Forall<Ext>> {
    drop_unmentioned(&mut bound, &body);
    if bound.is_empty() {
        return Some(inferred(bound, Vec::new(), body));
    }

    let fresh: Vec<Ident> = (0..FRESH_BINDERS)
        .map(|i| {
            let name = interner.get(fresh_name(i));
            Ident(name.expect("typechecking starts with `intern_fresh_names`"))
        })
        .collect();
    for sums in [false, true] {
        let terms = Terms::new(&bound, &body, sums);
        let groups = viper::choose(&terms);
        if !groups.is_empty() {
            return viper::apply(terms, groups, body, &fresh);
        }
    }

    let mut triggers = z3::infer(&bound, &body);
    if triggers.is_empty() {
        z3::pull_foralls(&mut body, &mut bound);
        // A pulled `forall` can bring a binder that was added for a hole in its
        // trigger. The body does not mention it.
        drop_unmentioned(&mut bound, &body);
        triggers = z3::infer(&bound, &body);
    }
    (!triggers.is_empty()).then(|| inferred(bound, triggers, body))
}

fn inferred<Ext: PureExt>(
    bound: Vec<TypedIdent>,
    triggers: Vec<Vec<TriggerTerm<Ext>>>,
    body: TypedPureExp<Ext>,
) -> Forall<Ext> {
    Forall {
        bound,
        depths: vec![InstDepth::Default; triggers.len()],
        triggers,
        inferred: true,
        body,
    }
}

/// Drop the binders that `body` does not mention.
fn drop_unmentioned<Ext: PureExt>(bound: &mut Vec<TypedIdent>, body: &TypedPureExp<Ext>) {
    let mentioned = Terms::new(bound, body, false).mentioned;
    let mut index = 0..;
    bound.retain(|_| index.next().is_some_and(|i| mentioned.contains(&i)));
}

#[cfg(test)]
mod tests;
