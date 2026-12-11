//! `ite` reduction: the fused rule that decomposes and collapses conditionals.
//!
//! One rule rather than a dozen, driven by a queue of the `Ite` nodes whose
//! inputs changed instead of a dozen pattern searches. It does two different kinds of inference over the
//! same node loop: **decomposition** (the class's known value constrains its
//! parts) and **reduction** (the parts' known values collapse the class).

use egg::{Applier, EGraph, Id, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var};

use crate::dhash::HashSet;

use crate::verify::analysis::ConstFold;
use crate::verify::lang::Symbolic;
use crate::vmir::Literal;

use super::*;

/// Searcher for the fused ite rule: one placeholder match whenever the graph's
/// [`IteQueue`](crate::verify::analysis::IteQueue) holds work, none otherwise.
/// The applier drains the queue and ignores the match, so there is no scan of
/// the `Ite` bucket.
#[derive(Clone)]
pub(super) struct IteQueueSearcher;

impl Searcher<Symbolic, ConstFold> for IteQueueSearcher {
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        let queue = egraph.analysis.ite_queue.borrow();
        match queue.first() {
            Some(&(class, _)) if limit > 0 => vec![SearchMatches {
                eclass: egraph.find(class),
                substs: vec![Subst::default()],
                ast: None,
            }],
            _ => vec![],
        }
    }

    /// Every class holding an `Ite` node, as the bucket searcher did: what
    /// [`IteReduceApplier::apply_one`] walks.
    fn search_eclass_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        egraph[eclass]
            .nodes
            .iter()
            .any(|n| matches!(n, Symbolic::Ite(..)))
            .then(|| SearchMatches {
                eclass,
                substs: vec![Subst::default()],
                ast: None,
            })
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// The known boolean of a class, per `ConstFold`. Subsumes matching a literal
/// node (the analysis is seeded by literals), so this fires at least wherever
/// the old `true`/`false` patterns did.
pub(super) fn known_bool(egraph: &EGraph<Symbolic, ConstFold>, class: Id) -> Option<bool> {
    match egraph[class].data.known() {
        Some(Literal::Bool(b)) => Some(*b),
        _ => None,
    }
}

/// What a derived union merges its source class with.
#[derive(Clone, Copy)]
enum Target {
    Class(Id),
    True,
    False,
}

/// The unions one `Ite` node `ite(c, t, e)` of class `class` derives, all ids
/// canonical. Two different kinds of inference: **decomposition** (the class's
/// known value constrains the parts) and **reduction** (the parts' known values
/// collapse the class).
fn derive(
    egraph: &EGraph<Symbolic, ConstFold>,
    class: Id,
    [c, t, e]: [Id; 3],
    unions: &mut Vec<(Id, Target)>,
) {
    let self_lit = known_bool(egraph, class);
    let (t_lit, e_lit) = (known_bool(egraph, t), known_bool(egraph, e));
    // Decompositions: the *class's* proven boolean constrains the parts.
    match self_lit {
        // (a && b) proven true => a, b each true.  a && b is a ? b : false.
        Some(true) if e_lit == Some(false) => {
            unions.push((c, Target::True));
            unions.push((t, Target::True));
        }
        // (!x) proven true => x false.  !x is x ? false : true.
        Some(true) if t_lit == Some(false) && e_lit == Some(true) => {
            unions.push((c, Target::False));
        }
        // (!x) proven false => x true.  Mirror of the arm above; this is
        // how Prusti spells a taken branch (`switchInt` emits
        // `if (value(t) == false) { else } else { then }`, so the arm where
        // the guard holds sits under a negation proven false).
        Some(false) if t_lit == Some(false) && e_lit == Some(true) => {
            unions.push((c, Target::True));
        }
        // (a || b) proven false => a, b each false.  a || b is a ? true : b.
        Some(false) if t_lit == Some(true) => {
            unions.push((c, Target::False));
            unions.push((e, Target::False));
        }
        _ => {}
    }
    // The same decomposition at **any** pinned value, not just booleans
    // and not just literals: if the class's value is pinned to `V` and an
    // arm's is pinned to something [`Fingerprint::differs_from`] separates
    // from `V`, that arm cannot be the one taken, so the condition is
    // pinned to the other side. When *both* arms disagree with `V` the two
    // unions pin `c` to both polarities, which is exactly the
    // contradiction — `ite(c, 1, 2) ≡ 0` is refuted without ever splitting
    // on `c`, and that is how a division guard survives a branch join
    // (`d = c ? 1 : 2` then `d != 0`).
    //
    // The **constructor** half of the fingerprint is what inverts a Prusti
    // enum-snapshot tower: `p_Shape_snap`'s body is a nested ite of
    // `s_Shape_k_cons(..)` arms, and once a snapshot round-trip
    // (`make_generic_Shape` / `make_concrete_Shape`) equates the whole
    // tower with one `s_Shape_1_cons(..)`, each non-matching arm pins its
    // guard false and `ite(false, _, e) ⇒ e` exposes the next level, one
    // per saturation iteration. The bottom arm is a ground constructor, so
    // the last step pins the *matching* guard true — recovering
    // `discr == cons(1)`, which is the permission gate on the variant's
    // footprint. Identical arms (`ite(c, x, x)`) and same-constructor arms
    // pin nothing, which is right: neither says anything about `c`.
    if let Some(self_fp) = egraph[class].data.fingerprint() {
        let arm_differs = |arm: Id| {
            egraph[arm]
                .data
                .fingerprint()
                .is_some_and(|fp| fp.differs_from(&self_fp))
        };
        if arm_differs(t) {
            unions.push((c, Target::False));
        }
        if arm_differs(e) {
            unions.push((c, Target::True));
        }
    }
    match known_bool(egraph, c) {
        // ite(true, x, y) => x
        Some(true) => unions.push((class, Target::Class(t))),
        // ite(false, x, y) => y
        Some(false) => unions.push((class, Target::Class(e))),
        None => {}
    }
    // c ? x : x => x
    if t == e {
        unions.push((class, Target::Class(t)));
    }
    // c ? true : false => c
    if t_lit == Some(true) && e_lit == Some(false) {
        unions.push((class, Target::Class(c)));
    }
    // c ? c : false => c  (b && b)
    if t == c && e_lit == Some(false) {
        unions.push((class, Target::Class(c)));
    }
    // c ? true : c => c  (b || b)
    if t_lit == Some(true) && e == c {
        unions.push((class, Target::Class(c)));
    }
    // c ? c : true => true
    if t == c && e_lit == Some(true) {
        unions.push((class, Target::True));
    }
    // c ? false : c => false
    if t_lit == Some(false) && e == c {
        unions.push((class, Target::False));
    }
}

/// Makes the derived unions. One that already holds is skipped without touching
/// the graph: a class whose `ConstFold` value is `true` already holds the `true`
/// literal (`ConstFold::modify` merges it in), so `?a ≡ true` is a no-op exactly
/// when `?a` is known `true`. Most derivations are such repeats.
fn make_unions(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    unions: &mut Vec<(Id, Target)>,
    changed: &mut Vec<Id>,
) {
    for (source, target) in unions.drain(..) {
        let source = egraph.find(source);
        let target = match target {
            Target::Class(id) if egraph.find(id) == source => continue,
            Target::True if known_bool(egraph, source) == Some(true) => continue,
            Target::False if known_bool(egraph, source) == Some(false) => continue,
            Target::Class(id) => id,
            Target::True => egraph.add(Symbolic::Lit(Literal::Bool(true))),
            Target::False => egraph.add(Symbolic::Lit(Literal::Bool(false))),
        };
        if egraph.union(source, target) {
            changed.push(egraph.find(source));
        }
    }
}

/// Applier for the fused ite rule: drains the
/// [`IteQueue`](crate::verify::analysis::IteQueue) to a fixpoint. Its own unions
/// queue the nodes they affect (through `ConstFold::pre_union`), so derivations
/// chain within the iteration — an `ite(c, x, y)` reduces once a node pins `c`
/// — at a cost proportional to what changed. Only for derivations that
/// terminate on their own: unions of existing classes plus the two literals.
pub(super) struct IteReduceApplier;

impl IteReduceApplier {
    /// Derive from one node and make the unions. An inconsistent class (`true`
    /// merged with `false`) has nothing left to derive.
    fn reduce(
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        kids: [Id; 3],
        unions: &mut Vec<(Id, Target)>,
        changed: &mut Vec<Id>,
    ) {
        if egraph[class].data.is_inconsistent() {
            return;
        }
        derive(egraph, class, kids, unions);
        make_unions(egraph, unions, changed);
    }
}

impl Applier<Symbolic, ConstFold> for IteReduceApplier {
    fn apply_matches(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        _matches: &[SearchMatches<Symbolic>],
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let mut changed = Vec::new();
        let mut unions = Vec::new();
        let mut seen = HashSet::default();
        loop {
            let batch = std::mem::take(&mut *egraph.analysis.ite_queue.borrow_mut());
            if batch.is_empty() {
                break;
            }
            // A node queued twice in one batch is looked at once; one whose
            // inputs change after that is queued again by the change.
            seen.clear();
            for (class, kids) in batch {
                let class = egraph.find(class);
                let kids = kids.map(|k| egraph.find(k));
                if seen.insert((class, kids)) {
                    Self::reduce(egraph, class, kids, &mut unions, &mut changed);
                }
            }
        }
        changed
    }

    /// Walks every `Ite` node of `eclass`, regardless of the queue.
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let nodes: Vec<[Id; 3]> = egraph[egraph.find(eclass)]
            .nodes
            .iter()
            .filter_map(|n| match n {
                Symbolic::Ite(kids) => Some(*kids),
                _ => None,
            })
            .collect();
        let (mut unions, mut changed) = (Vec::new(), Vec::new());
        for kids in nodes {
            let class = egraph.find(eclass);
            let kids = kids.map(|k| egraph.find(k));
            Self::reduce(egraph, class, kids, &mut unions, &mut changed);
        }
        changed
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// Terminating `ite` simplifications, shared by the saturation rule set and the
/// post-`fold`/`unfold` reduction set. Under an assumed branch literal these
/// reduce a gated permission `b ? p : 0` to `p` (resp. `0`).
///
/// Fused into **one** rule that node-checks every shape: as twelve `rw!` patterns
/// they cost ~70% of all search time, since the nested two-level patterns pay a
/// backtracking cross-product over a bucket holding thousands of classes. The
/// fused rule visits only the `Ite` nodes whose inputs changed since it last ran
/// (see [`IteQueue`](crate::verify::analysis::IteQueue)): rescanning the whole
/// bucket every iteration spent 99% of its walks re-deriving unions it had
/// already made.
///
/// Shapes, all decided from a single `Ite` node and its two branch classes:
/// - `ite(true, x, y) ⇒ x`, `ite(false, x, y) ⇒ y` (via `ConstFold` on `c`)
/// - `ite(c, x, x) ⇒ x`
/// - `ite(c, true, false) ⇒ c`
/// - `ite(c, c, false) ⇒ c`, `ite(c, true, c) ⇒ c`
/// - `ite(c, c, true) ⇒ true`, `ite(c, false, c) ⇒ false`
///
/// The two **nested** same-condition shapes (`ite(c, ite(c, x, y), _)` and its
/// mirror) were removed: they needed a scan of a whole branch class, which is why
/// they carried a `NESTED_SCAN_BOUND` cutoff — and that cutoff disabled them on
/// every non-trivial program, since the class they had to search is the `true`
/// class. The permission-side analogue of the same identity is applied
/// structurally at construction by [`ChunkPerm::collapse_same_cond`], with no scan
/// and no budget.
pub(super) fn terminating_ite_rules() -> Vec<Rule> {
    vec![Rewrite::new("ite-reduce", IteQueueSearcher, IteReduceApplier).expect("ite rule")]
}
