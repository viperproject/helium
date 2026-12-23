//! Trigger inference as in Viper.
//!
//! This is not our own algorithm: we just adopted the one of Viper
//! (`GenericTriggerGenerator.scala`, `Triggers.scala` and
//! `GenericAxiomRewriter.scala` in Silver, as `autoTrigger` in Silicon's
//! `Utils.scala` combines them), so that a program does not verify in one of
//! the two only because they chose different triggers. In its order:
//!
//! 1. Collect the *candidates*: the applications in the body that mention a
//!    binder, except for field reads ([`Terms::new`]). An operator that a
//!    trigger cannot contain is a hole in the candidate, for which the
//!    quantifier gets another binder: `f(x, n + 1)` becomes `f(x, b)`.
//! 2. Every set of candidates that together mention all binders is a trigger,
//!    if each one mentions a binder that those before it do not
//!    ([`Covers::search`]).
//! 3. Drop each trigger with a term that is inside another one of its terms,
//!    and each one whose terms are all inside terms of the same other trigger:
//!    `{ f(x) }` next to `{ g(f(x)) }`.
//! 4. Group the triggers that are left by the holes in them, and keep the group
//!    with the fewest holes, the last one if several have as few ([`choose`]).
//! 5. If there is none, try again with `x + e` and `x - e` allowed in a
//!    candidate, and then make the sum a binder: `forall x :: f(x + 1) > 0`
//!    becomes `forall u :: { f(u) } let x == (u - 1) in f(x + 1) > 0`
//!    ([`apply`]).
//!
//! Where we differ:
//!
//! - Triggers that differ in their sums, as for `f(x + 1) > g(x + 2)`, do not
//!   all mention the same binders after step 5. Viper returns all of them, and
//!   Z3 ignores those that miss a binder. We keep the ones that agree with the
//!   first.
//! - In step 5, a sum that cannot be solved for one binder is a hole. Viper
//!   gives up on the quantifier.
//! - In step 5, `e` must have a value in every state, because the `let` is
//!   outside of the guards in the body. Viper also solves `s[x + a.offset]`.
//! - A sum that step 5 made a binder of a nested `forall` is a hole for the outer
//!   one: with `h(x, y + 1)` in a nested `forall y`, `{ h(x, b) }` is a trigger
//!   for `x`, and step 5 is not reached, which would find `f(x + 1)` next to it.
//!   In Viper no trigger for `x` can contain `h(x, y + 1)`.
//! - A trigger that contains all terms of another one matches nothing more, so
//!   it is dropped.
//! - A `let` is expanded before step 1. If its value is an operator that a
//!   trigger cannot contain, no candidate mentions it. Viper then uses no
//!   candidate from inside the `let` at all, so Z3 chooses the trigger. Viper
//!   also expands a `let` only in the finished triggers, and may take one that
//!   misses a binder.
//! - `-1` is a literal. In Viper it is an operator, and so a hole.
//! - `old(f(x))` is `f(x)` in a trigger, which matches a call in any heap.
//! - The number of triggers and their size are limited ([`MAX_COVERS`],
//!   [`Terms::is_too_large`]).

use std::collections::BTreeSet;

use indexmap::IndexSet;

use super::PureExt;
use super::terms::{Head, TermId, Terms};
use crate::dhash::{HashMap, HashSet};
use crate::viper::typed::{
    BinOp, Forall, Ident, PureExpKind, TriggerTerm, Type, TypedIdent, TypedPureExp,
};

/// Step 2 stops after this many triggers, and only those are used. There can be
/// up to `n^k` for `n` candidates and `k` binders. The most that any quantifier
/// in 108 generated programs (Nagini, Gobra, Voila, ..) has is 12.
const MAX_COVERS: usize = 1000;

/// The search for the sets of candidates that mention every binder.
struct Covers<'a> {
    terms: &'a Terms<'a>,
    found: Vec<BTreeSet<TermId>>,
}

impl Covers<'_> {
    /// Add every way to extend `chosen` with some of `candidates`, in this
    /// order, to a set that also mentions `missing`.
    fn search(
        &mut self,
        missing: &BTreeSet<usize>,
        candidates: &[TermId],
        chosen: &BTreeSet<TermId>,
    ) {
        if missing.is_empty() {
            self.found.push(chosen.clone());
            return;
        }
        let candidates: Vec<TermId> = candidates
            .iter()
            .copied()
            .filter(|&t| !self.terms[t].binders.is_disjoint(missing))
            .collect();
        let mut tried: HashSet<TermId> = HashSet::default();
        for (i, &t) in candidates.iter().enumerate() {
            // What a later occurrence of a term leads to, its first one does too.
            if !tried.insert(t) {
                continue;
            }
            // Without this, the search could take exponentially long to find
            // nothing.
            let mentioned = |b| {
                let mut rest = candidates[i..].iter();
                rest.any(|&t| self.terms[t].binders.contains(b))
            };
            if self.found.len() >= MAX_COVERS || !missing.iter().all(mentioned) {
                return;
            }
            self.search(
                &(missing - &self.terms[t].binders),
                &candidates[i + 1..],
                &(chosen | &BTreeSet::from([t])),
            );
        }
    }
}

/// The triggers for the quantifier with these terms, which all have the same
/// holes; empty if there are none.
pub(super) fn choose(terms: &Terms) -> Vec<Vec<TermId>> {
    let candidates: Vec<TermId> = terms
        .candidates
        .iter()
        .copied()
        .filter(|&t| !matches!(terms[t].head, Head::Read(_)) && !terms.is_too_large(t))
        .collect();
    let mut covers = Covers {
        terms,
        found: Vec::new(),
    };
    covers.search(
        &(0..terms.bound.len()).collect(),
        &candidates,
        &BTreeSet::new(),
    );

    // A term can occur several times, so the same set can be found repeatedly.
    let mut found: IndexSet<BTreeSet<TermId>> = covers.found.into_iter().collect();

    // The candidates in each candidate. In Viper no two candidates share a hole,
    // so one with a hole is inside no other one.
    let mut inside: HashMap<TermId, HashSet<TermId>> = HashMap::default();
    for &t in &candidates {
        inside.entry(t).or_insert_with(|| {
            let mut inside = terms.subterms(t);
            inside.retain(|&s| terms[s].holes.is_empty());
            inside
        });
    }
    let is_inside =
        |t: TermId, group: &BTreeSet<TermId>| group.iter().any(|g| inside[g].contains(&t));
    // The terms of `group` that have holes, which say which holes it has.
    let holed = |group: &BTreeSet<TermId>| -> Vec<TermId> {
        let group = group.iter().copied();
        group.filter(|&t| !terms[t].holes.is_empty()).collect()
    };
    found.retain(|group| !group.iter().any(|&t| is_inside(t, group)));
    let mut kept = found.clone();
    kept.retain(|group| {
        !found
            .iter()
            .any(|other| group.iter().all(|&t| is_inside(t, other)) && holed(other) == holed(group))
    });

    // In the order they are found first. Viper takes the last of several with
    // equally few holes.
    let all_holed: IndexSet<Vec<TermId>> = kept.iter().map(holed).collect();
    let holes = |holed: &Vec<TermId>| holed.iter().map(|&t| terms[t].holes.len()).sum::<usize>();
    let Some(fewest) = all_holed.iter().rev().min_by_key(|&holed| holes(holed)) else {
        return Vec::new();
    };
    let mut groups = kept;
    groups.retain(|group| holed(group) == *fewest);
    let mut minimal = groups.clone();
    minimal.retain(|group| {
        !groups
            .iter()
            .any(|other| other.len() < group.len() && other.is_subset(group))
    });
    let minimal = minimal.into_iter().map(|g| g.into_iter().collect());
    minimal.collect()
}

/// `forall terms.bound :: body` with the triggers `groups` from [`choose`]. Each
/// hole and each sum in them becomes a binder, named by `fresh`. `None` if that
/// has too few names.
pub(super) fn apply<Ext: PureExt>(
    mut terms: Terms,
    mut groups: Vec<Vec<TermId>>,
    mut body: TypedPureExp<Ext>,
    fresh: &[Ident],
) -> Option<Forall<Ext>> {
    let first = &groups[0];
    let holes: BTreeSet<TermId> = first
        .iter()
        .flat_map(|&t| terms[t].holes.iter().copied())
        .collect();
    let (binders, sums) = terms.binders_and_sums(first);
    groups.retain(|group| terms.binders_and_sums(group) == (binders.clone(), sums.clone()));

    let replaced: Vec<TermId> = sums.iter().chain(&holes).copied().collect();
    if replaced.len() > fresh.len() {
        return None;
    }
    let mut bound: Vec<TypedIdent> = binders.iter().map(|&b| terms.bound[b].clone()).collect();
    bound.extend(replaced.iter().zip(fresh).map(|(&t, &name)| TypedIdent {
        name,
        ty: terms[t].ty.clone(),
    }));

    // `x == u - 1` for each sum `x + 1`, written `u`.
    let bool_exp = |exp| TypedPureExp {
        ty: Type::Bool,
        exp: Box::new(exp),
    };
    let mut bindings = Vec::new();
    let mut equalities = Vec::new();
    let mut solved = binders;
    for (&sum, &name) in sums.iter().zip(fresh) {
        let (binder, value) = terms.solve(sum, name);
        let x = &terms.bound[binder];
        if solved.insert(binder) {
            bindings.push((x.name, value));
        } else {
            let x = TypedPureExp {
                ty: x.ty.clone(),
                exp: Box::new(PureExpKind::Ident(x.name)),
            };
            equalities.push(bool_exp(PureExpKind::Binary(BinOp::Eq, x, value)));
        }
    }
    let equal = equalities
        .into_iter()
        .reduce(|l, r| bool_exp(PureExpKind::Binary(BinOp::And, l, r)));
    if let Some(equal) = equal {
        body = bool_exp(PureExpKind::Binary(BinOp::Implies, equal, body));
    }
    for (binder, value) in bindings {
        body = bool_exp(PureExpKind::LetIn {
            binder,
            value,
            exp: body,
        });
    }

    terms.written_as = replaced.into_iter().zip(fresh.iter().copied()).collect();
    let triggers: Vec<Vec<TriggerTerm<Ext>>> = groups
        .iter()
        .map(|group| group.iter().map(|&t| terms.trigger_term(t)).collect())
        .collect();
    Some(super::inferred(bound, triggers, body))
}

impl Terms<'_> {
    /// The binders that `group` mentions outside of a sum, and the sums.
    fn binders_and_sums(&self, group: &[TermId]) -> (BTreeSet<usize>, BTreeSet<TermId>) {
        let (mut binders, mut sums) = (BTreeSet::new(), BTreeSet::new());
        let mut seen: BTreeSet<TermId> = BTreeSet::new();
        let mut todo = group.to_vec();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Head::Binder(i) = self[t].head {
                binders.insert(i);
            } else if self.is_sum(t) {
                sums.insert(t);
            } else {
                todo.extend(&self[t].args);
            }
        }
        (binders, sums)
    }

    /// The binder in `sum`, and its value where `sum` is the variable `name`.
    fn solve<Ext: PureExt>(&self, mut sum: TermId, name: Ident) -> (usize, TypedPureExp<Ext>) {
        let int = |exp| TypedPureExp {
            ty: Type::Int,
            exp: Box::new(exp),
        };
        let mut value = int(PureExpKind::Ident(name));
        loop {
            let op = match &self[sum].head {
                Head::Binder(i) => return (*i, value),
                Head::Binary(op) => op,
                head => unreachable!("not a sum: {head:?}"),
            };
            let (l, r) = (self[sum].args[0], self[sum].args[1]);
            let in_left = !self[l].binders.is_empty();
            let rest = self.exp(if in_left { r } else { l });
            let (inverse, a, b) = match op {
                BinOp::Plus => (BinOp::Minus, value, rest),
                BinOp::Minus if in_left => (BinOp::Plus, value, rest),
                BinOp::Minus => (BinOp::Minus, rest, value),
                op => unreachable!("not a sum: {op:?}"),
            };
            value = int(PureExpKind::Binary(inverse, a, b));
            sum = if in_left { l } else { r };
        }
    }
}
