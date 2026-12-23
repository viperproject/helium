//! Trigger inference as in Z3.
//!
//! This is not our own algorithm: we just adopted the one of Z3
//! (`src/ast/pattern/pattern_inference.cpp`, with Z3's default options). In
//! its order:
//!
//! 1. Collect the *candidates*: the applications in the body that mention a
//!    binder and that a trigger may contain ([`Terms::new`]). A `let` is
//!    expanded.
//! 2. Drop each candidate that has a larger instance over the same binders
//!    among them: `f(x)` next to `f(g(x))` would match its own instances
//!    forever ([`Terms::without_loops`]).
//! 3. Drop each candidate that contains a smaller one over the same binders
//!    ([`Terms::contains_smaller`]).
//! 4. Each candidate left that mentions every binder is a trigger of its own
//!    ([`Terms::decompose`] may split it). If there is none, combine candidates
//!    into one multi-pattern ([`Terms::multi_pattern`]).
//! 5. If that fails, pull the `forall`s nested in the body out into this one
//!    and try again ([`pull_foralls`], in Z3
//!    `src/ast/normal_forms/pull_quant.cpp`).
//!
//! Where we differ, because of what Helium can match or what Viper has:
//!
//! - Z3 falls back to triggers with arithmetic in them (`f(x + 1)`), which the
//!   e-graph cannot match.
//! - A nested `forall` is pulled only if its triggers were inferred too. Pulling
//!   replaces them, and those the program states are kept. Of two side by side
//!   that use the same name, only the first is pulled, where Z3 renames one.

use std::collections::{BTreeSet, VecDeque};

use indexmap::IndexSet;

use super::PureExt;
use super::terms::{Head, TermId, Terms};
use crate::dhash::HashSet;
use crate::viper::typed::{BinOp, ExtNode, PureExpKind, TriggerTerm, TypedIdent, TypedPureExp};

/// Z3's `MAX_SPLITS`: how often the search for a multi-pattern may leave out a
/// candidate that it could use. It bounds a search that is exponential
/// otherwise.
const MAX_SPLITS: usize = 32;

/// The trigger groups for `forall bound :: body`; empty if there are none.
pub(super) fn infer<Ext: PureExt>(
    bound: &[TypedIdent],
    body: &TypedPureExp<Ext>,
) -> Vec<Vec<TriggerTerm<Ext>>> {
    let terms = Terms::new(bound, body, false);
    let candidates = terms.without_loops();
    let (unary, mut partial): (Vec<TermId>, Vec<TermId>) = candidates
        .iter()
        .copied()
        .filter(|&t| !terms.is_too_large(t) && !terms.contains_smaller(t, &candidates))
        .partition(|&t| terms[t].binders.len() == bound.len());
    let groups: Vec<Vec<TermId>> = if unary.is_empty() {
        // Most binders first, then the smallest.
        partial.sort_by_key(|&t| (std::cmp::Reverse(terms[t].binders.len()), terms[t].size));
        terms.multi_pattern(&partial).into_iter().collect()
    } else {
        unary.into_iter().map(|t| terms.decompose(t)).collect()
    };
    groups
        .into_iter()
        .map(|group| group.into_iter().map(|t| terms.trigger_term(t)).collect())
        .collect()
}

/// Move the binders of the `forall`s in `exp` into `pulled`, leaving their
/// bodies: `a ==> forall y :: b` becomes `a ==> b` with `y` pulled. Only looks
/// where `forall y` and the connective around it can trade places.
///
/// `pulled` can already contain other binders. A `forall` that uses one of
/// their names stays: `(forall y :: a) || (forall y :: b)` is not
/// `forall y :: a || b`.
pub(super) fn pull_foralls<Ext: PureExt>(
    exp: &mut TypedPureExp<Ext>,
    pulled: &mut Vec<TypedIdent>,
) {
    if let PureExpKind::Ext(ext) = exp.exp.as_ref()
        && let ExtNode::Forall(q) = ext.ext_node()
    {
        let clash = |b: &TypedIdent| pulled.iter().any(|p| p.name == b.name);
        if q.inferred && !q.bound.iter().any(clash) {
            pulled.extend(q.bound.iter().cloned());
            let body = q.body.clone();
            *exp = body;
            pull_foralls(exp, pulled);
        }
        return;
    }
    match exp.exp.as_mut() {
        PureExpKind::Binary(BinOp::And | BinOp::Or, l, r) => {
            pull_foralls(l, pulled);
            pull_foralls(r, pulled);
        }
        PureExpKind::Binary(BinOp::Implies, _, r) => pull_foralls(r, pulled),
        PureExpKind::Ternary { then, else_, .. } => {
            pull_foralls(then, pulled);
            pull_foralls(else_, pulled);
        }
        PureExpKind::LetIn { exp, .. } => pull_foralls(exp, pulled),
        _ => {}
    }
}

impl Terms<'_> {
    /// The candidates without those that another one is a larger instance of.
    fn without_loops(&self) -> IndexSet<TermId> {
        let candidates = self.candidates.iter().copied();
        let mut kept: IndexSet<TermId> = candidates.filter(|&t| self[t].holes.is_empty()).collect();
        for small in kept.clone() {
            // An instance of the same size only renames binders, so each is an
            // instance of the other, and neither is dropped.
            let loops = kept.iter().any(|&large| {
                self[small].size < self[large].size
                    && self[small].binders == self[large].binders
                    && self.is_instance(small, large)
            });
            if loops {
                kept.shift_remove(&small);
            }
        }
        kept
    }

    /// Whether some terms for the binders in `pattern` make it `term`.
    fn is_instance(&self, pattern: TermId, term: TermId) -> bool {
        let mut assigned: Vec<Option<TermId>> = vec![None; self.bound.len()];
        let mut seen: HashSet<(TermId, TermId)> = HashSet::default();
        let mut todo = vec![(pattern, term)];
        while let Some((p, t)) = todo.pop() {
            if !seen.insert((p, t)) {
                continue;
            }
            let (pattern, term) = (&self[p], &self[t]);
            if pattern.ty != term.ty {
                return false;
            }
            if let Head::Binder(i) = pattern.head {
                if *assigned[i].get_or_insert(t) != t {
                    return false;
                }
                continue;
            }
            if pattern.head != term.head || pattern.args.len() != term.args.len() {
                return false;
            }
            todo.extend(pattern.args.iter().copied().zip(term.args.iter().copied()));
        }
        true
    }

    /// Whether another one of `candidates` over the same binders is in `term`.
    fn contains_smaller(&self, term: TermId, candidates: &IndexSet<TermId>) -> bool {
        let binders = &self[term].binders;
        let mut subterms = self.subterms(term).into_iter();
        subterms.any(|t| candidates.contains(&t) && self[t].binders == *binders)
    }

    /// The trigger group for a candidate that mentions every binder: the
    /// candidate, or if none of its arguments is a binder, the topmost terms in
    /// it that have a binder as an argument. `f(g(x), h(y))` becomes
    /// `{g(x), h(y)}`, which needs no `f` to match.
    fn decompose(&self, candidate: TermId) -> Vec<TermId> {
        let on_binder = |t: TermId| {
            let mut args = self[t].args.iter();
            args.any(|&a| matches!(self[a].head, Head::Binder(_)))
        };
        if on_binder(candidate) {
            return vec![candidate];
        }
        let mut seen: HashSet<TermId> = HashSet::default();
        let mut group = self[candidate].args.clone();
        let mut i = 0;
        while i < group.len() {
            let t = group[i];
            if seen.insert(t) && on_binder(t) {
                i += 1;
                continue;
            }
            group.swap_remove(i);
            if !on_binder(t) && !self[t].binders.is_empty() {
                group.extend(self[t].args.iter().filter(|a| !seen.contains(a)));
            }
        }
        group
    }

    /// A group of `candidates` that together mention every binder, each one
    /// adding a binder to those before it: the first of the fewest-step ones in
    /// a breadth-first search over which candidates to take.
    fn multi_pattern(&self, candidates: &[TermId]) -> Option<Vec<TermId>> {
        #[derive(Clone, Default)]
        struct Partial {
            group: Vec<TermId>,
            binders: BTreeSet<usize>,
            /// The index of the candidate to decide on next.
            next: usize,
        }
        let mut splits = 0;
        let mut open = VecDeque::from([Partial::default()]);
        while let Some(mut partial) = open.pop_front() {
            if partial.binders.len() == self.bound.len() {
                return Some(partial.group);
            }
            let Some(&t) = candidates.get(partial.next) else {
                continue;
            };
            partial.next += 1;
            if self[t].binders.is_subset(&partial.binders) {
                open.push_back(partial);
                continue;
            }
            let mut with = partial.clone();
            with.group.push(t);
            with.binders.extend(&self[t].binders);
            open.push_back(with);
            if splits < MAX_SPLITS {
                splits += 1;
                open.push_back(partial);
            }
        }
        None
    }
}
