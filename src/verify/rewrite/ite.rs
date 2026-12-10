//! `ite` reduction: the fused rule that decomposes and collapses conditionals.
//!
//! One rule rather than a dozen, driven by a `classes_by_op` bucket scan instead
//! of a dozen pattern searches. It does two different kinds of inference over the
//! same node loop: **decomposition** (the class's known value constrains its
//! parts) and **reduction** (the parts' known values collapse the class).
//!
//! The searcher derives; the applier only merges. Each [`Subst`] the searcher
//! returns for a class is **one union**, and which variable is bound says what
//! `?a` merges with:
//!
//! | bound           | union                       |
//! |-----------------|-----------------------------|
//! | `?a`, `?b`      | `?a ≡ ?b`                   |
//! | `?a`, `?true`   | `?a ≡ true`                 |
//! | `?a`, `?false`  | `?a ≡ false`                |
//!
//! The literal targets are tags, not classes (their bound id is never read): the
//! searcher cannot `add` the literal, and `lookup` cannot stand in for it, since
//! `ConstFold` can know a class `true` with no `Lit(true)` node in the graph.

use std::sync::LazyLock;

use egg::{Applier, EGraph, Id, PatternAst, SearchMatches, Searcher, Subst, Symbol, Var};

use crate::verify::analysis::ConstFold;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::vmir::Literal;

use super::*;

/// The class a derived union merges.
static A: LazyLock<Var> = LazyLock::new(|| var("?a"));
/// The class `?a` merges with, when the target is a class.
static B: LazyLock<Var> = LazyLock::new(|| var("?b"));
/// Tag: `?a` merges with `true`.
static TRUE: LazyLock<Var> = LazyLock::new(|| var("?true"));
/// Tag: `?a` merges with `false`.
static FALSE: LazyLock<Var> = LazyLock::new(|| var("?false"));

fn ite_vars() -> Vec<Var> {
    vec![*A, *B, *TRUE, *FALSE]
}

/// Searcher for the fused ite rule.
///
/// The whole-graph search enumerates every e-class of the `Ite` op bucket (no
/// whole-graph scan), one empty placeholder subst each: the rule runs under
/// [`PerClass`], which re-asks [`Searcher::search_eclass`] about each class
/// right before applying, so deriving here too would be thrown away.
/// `search_eclass` is the real search: it returns one subst per derived union
/// (see the module doc), and `None` when the class derives nothing.
#[derive(Clone)]
pub(super) struct IteBucketSearcher;

impl Searcher<Symbolic, ConstFold> for IteBucketSearcher {
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        let Some(classes) = egraph.classes_for_op(&Discriminant::Ite) else {
            return vec![];
        };
        classes
            .take(limit)
            .map(|eclass| SearchMatches {
                eclass,
                substs: vec![Subst::default()],
                ast: None,
            })
            .collect()
    }

    fn search_eclass_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        eclass: Id,
        limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        let mut substs = ite_unions(egraph, eclass);
        substs.truncate(limit);
        (!substs.is_empty()).then(|| SearchMatches {
            eclass,
            substs,
            ast: None,
        })
    }

    fn vars(&self) -> Vec<Var> {
        ite_vars()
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
#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Class(Id),
    True,
    False,
}

/// Every union the `Ite` nodes of `eclass` derive, in derivation order, one
/// [`Subst`] each (see the module doc). Exact duplicates and class pairs that
/// already share a root are left out: either would be a no-op union.
fn ite_unions(egraph: &EGraph<Symbolic, ConstFold>, eclass: Id) -> Vec<Subst> {
    // An inconsistent class (`true` merged with `false`) has nothing left to
    // derive. Matches go stale within an iteration, so once a graph collapses
    // every remaining match resolves to that one class, and walking its
    // nodes per match would cost the class size times the match count.
    if egraph[eclass].data.is_inconsistent() {
        return Vec::new();
    }
    let mut unions: Vec<(Id, Target)> = Vec::new();
    let self_lit = known_bool(egraph, eclass);
    for node in &egraph[eclass].nodes {
        let Symbolic::Ite([c, t, e]) = node else {
            continue;
        };
        let (c, t, e) = (egraph.find(*c), egraph.find(*t), egraph.find(*e));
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
        if let Some(self_fp) = egraph[eclass].data.fingerprint() {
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
            Some(true) => unions.push((eclass, Target::Class(t))),
            // ite(false, x, y) => y
            Some(false) => unions.push((eclass, Target::Class(e))),
            None => {}
        }
        // c ? x : x => x
        if t == e {
            unions.push((eclass, Target::Class(t)));
        }
        // c ? true : false => c
        if t_lit == Some(true) && e_lit == Some(false) {
            unions.push((eclass, Target::Class(c)));
        }
        // c ? c : false => c  (b && b)
        if t == c && e_lit == Some(false) {
            unions.push((eclass, Target::Class(c)));
        }
        // c ? true : c => c  (b || b)
        if t_lit == Some(true) && e == c {
            unions.push((eclass, Target::Class(c)));
        }
        // c ? c : true => true
        if t == c && e_lit == Some(true) {
            unions.push((eclass, Target::True));
        }
        // c ? false : c => false
        if t_lit == Some(false) && e == c {
            unions.push((eclass, Target::False));
        }
    }

    let mut substs = Vec::with_capacity(unions.len());
    for (i, &(source, target)) in unions.iter().enumerate() {
        if unions[..i].contains(&(source, target)) || target == Target::Class(egraph.find(source)) {
            continue;
        }
        let mut subst = Subst::default();
        subst.insert(*A, source);
        match target {
            Target::Class(id) => subst.insert(*B, id),
            Target::True => subst.insert(*TRUE, source),
            Target::False => subst.insert(*FALSE, source),
        };
        substs.push(subst);
    }
    substs
}

/// Applier for the fused ite rule: performs the one union its [`Subst`]
/// encodes (see the module doc). Reads no nodes.
pub(super) struct IteReduceApplier;

impl Applier<Symbolic, ConstFold> for IteReduceApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        _eclass: Id,
        subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let source = *subst.get(*A).expect("ite-reduce subst binds ?a");
        let target = if let Some(&b) = subst.get(*B) {
            b
        } else if subst.get(*TRUE).is_some() {
            egraph.add(Symbolic::Lit(Literal::Bool(true)))
        } else if subst.get(*FALSE).is_some() {
            egraph.add(Symbolic::Lit(Literal::Bool(false)))
        } else {
            panic!("ite-reduce subst binds none of ?b, ?true, ?false: {subst:?}")
        };
        if egraph.union(source, target) {
            vec![egraph.find(source)]
        } else {
            vec![]
        }
    }

    fn vars(&self) -> Vec<Var> {
        ite_vars()
    }
}

/// Terminating `ite` simplifications, shared by the saturation rule set and the
/// post-`fold`/`unfold` reduction set. Under an assumed branch literal these
/// reduce a gated permission `b ? p : 0` to `p` (resp. `0`).
///
/// Fused into **one** rule that scans the `Ite` op bucket once per iteration and
/// node-checks every shape: as twelve `rw!` patterns they cost ~70% of all search
/// time, since the nested two-level patterns pay a backtracking cross-product
/// over a bucket holding thousands of classes. The fused pass is linear in the
/// bucket (plus the two branch classes' nodes) and union-only.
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
    vec![timed(bucket_rule(
        "ite-reduce",
        IteBucketSearcher,
        IteReduceApplier,
    ))]
}
