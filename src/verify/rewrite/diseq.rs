//! Disequality unit propagation: rules that turn a known-`false` equality into
//! information about its arguments, plus the contra-congruence and
//! distinguishing-observation appliers.

use crate::dhash::{HashMap, HashSet};
use std::sync::Arc;

use egg::{Applier, EGraph, Id, PatternAst, SearchMatches, Searcher, Subst, Symbol, Var};

use crate::verify::analysis::ConstFold;
use crate::verify::lang::{Discriminant, FuncId, Symbolic};
use crate::vmir::{BinOp, Literal, Type};

use super::*;

/// Unit propagation from a **disproven** `==` through `ite` towers — NOT
/// eq-over-ite distribution (see the applier doc). Split by which arm the other
/// operand matches; nested towers unwind one level per saturation iteration (the
/// derived disequality re-enters the `Eq` bucket).
pub(super) fn disequality_unit_prop_rules() -> Vec<Rule> {
    vec![
        bucket_rule(
            "eq-false-then",
            EqBucketSearcher,
            EqFalseUnitApplier {
                then_side: true,
                memo: Memo::new(),
            },
        ),
        bucket_rule(
            "eq-false-else",
            EqBucketSearcher,
            EqFalseUnitApplier {
                then_side: false,
                memo: Memo::new(),
            },
        ),
    ]
}

/// Searcher for the guarded eq-over-ite distribution: every e-class holding an
/// `Eq` node, via the `classes_by_op` bucket (no whole-graph scan). One empty
/// subst per class; the applier re-reads the nodes.
#[derive(Clone)]
pub(super) struct EqBucketSearcher;

impl Searcher<Symbolic, ConstFold> for EqBucketSearcher {
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        let Some(classes) = egraph.classes_for_op(&Discriminant::Binary(BinOp::Eq)) else {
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
        _limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        egraph[eclass]
            .nodes
            .iter()
            .any(|n| matches!(n, Symbolic::Binary(BinOp::Eq, _)))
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

/// Applier for `eq-false-mirror`: **disequality symmetry**. A disproven
/// `a == b` implies the mirrored `b == a` is false too — land it in the same
/// class so a goal built in the other operand order sees the known boolean.
/// Proven equalities need no mirror — `eq-true-union` merges the args and
/// congruence collapses both orders.
pub(super) struct EqFalseMirrorApplier;

impl Applier<Symbolic, ConstFold> for EqFalseMirrorApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        if known_bool(egraph, eclass) != Some(false) {
            return vec![];
        }
        let mirrors: Vec<[Id; 2]> = egraph[eclass]
            .nodes
            .iter()
            .filter_map(|n| match n {
                Symbolic::Binary(BinOp::Eq, [l, r]) if l != r => Some([*r, *l]),
                _ => None,
            })
            .collect();
        let mut changed = Vec::new();
        for [r, l] in mirrors {
            let mirrored = egraph.add(Symbolic::Binary(BinOp::Eq, [r, l]));
            if egraph.union(eclass, mirrored) {
                changed.push(egraph.find(eclass));
            }
        }
        changed
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// Applier for `contra-congruence`: **narrowing contrapositive congruence**.
/// Congruence gives `a⃗ ≡ b⃗ ⟹ f(a⃗) ≡ f(b⃗)`; its contrapositive, from a
/// *disproven* `f(a⃗) == f(b⃗)` with `f` **n-ary**, is the disjunction
/// `a₁≠b₁ ∨ … ∨ aₙ≠bₙ`. An e-graph cannot hold a disjunction of disequalities
/// (it would have to case-split on *which* argument differs — the true/false
/// asymmetry), so we fire **only when the disjunction collapses to a unit**:
/// when every argument pair but one is already proven equal (`aᵢ ≡ bᵢ`), the
/// lone remaining pair must differ — `aⱼ == bⱼ` is false. Sound for **any** `f`,
/// injective or not; unlike [`accessor_rule`] the contrapositive of congruence needs
/// no free constructor.
///
/// Connects an unboxed comparison to its boxed source: `value(v) != 0` with the
/// axiom instance `value(cons(0)) ≡ 0` in `0`'s class disproves `v == cons(0)`,
/// which then feeds `eq-false-then/else`'s ite unit propagation and collapses
/// predicate-body disjunction towers via `ite-reduce`.
pub(super) struct ContraCongruenceApplier {
    /// Cost guard, keyed by the function and the canonical argument pair it
    /// disproved (re-deriving is idempotent — the unions no-op).
    pub(super) memo: Memo<(FuncId, [Id; 2])>,
}

impl Applier<Symbolic, ConstFold> for ContraCongruenceApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        if known_bool(egraph, eclass) != Some(false) {
            return vec![];
        }
        // Canonical operand pairs, one per unordered pair: `eq-false-mirror` puts
        // both orders of every disproven equality in this class, and the second
        // order derives nothing the first did not.
        let mut pairs: Vec<[Id; 2]> = egraph[eclass]
            .nodes
            .iter()
            .filter_map(|node| match node {
                Symbolic::Binary(BinOp::Eq, [l, r]) => {
                    let (l, r) = (egraph.find(*l), egraph.find(*r));
                    (l != r).then_some([l, r])
                }
                _ => None,
            })
            .collect();
        let mut seen = HashSet::default();
        pairs.retain(|&[l, r]| seen.insert(if l < r { [l, r] } else { [r, l] }));

        let mut contras: Vec<[Id; 2]> = Vec::new();
        for [l, r] in pairs {
            // Hash join on the application head. Pairing every application of
            // `l` with every node of `r` cost |l|·|r|: the disproven class
            // collects comparisons between classes that loop havocs grow to
            // thousands of nodes, and one file spent 30·10⁹ inner iterations
            // there to find 10⁷ same-head pairs.
            let mut heads: HashMap<(FuncId, &[Type], usize), Vec<&[Id]>> = HashMap::default();
            for rapp in &egraph[r].nodes {
                if let Symbolic::FuncApp(f, tys, args) = rapp {
                    heads
                        .entry((*f, &tys[..], args.len()))
                        .or_default()
                        .push(&args[..]);
                }
            }
            if heads.is_empty() {
                continue;
            }
            for lapp in &egraph[l].nodes {
                let Symbolic::FuncApp(lf, ltys, largs) = lapp else {
                    continue;
                };
                let Some(rargss) = heads.get(&(*lf, &ltys[..], largs.len())) else {
                    continue;
                };
                for rargs in rargss {
                    // Narrowing: collect the argument positions not yet proven
                    // equal. Exactly one differing ⟹ the disjunction is a unit and
                    // that pair is disequal. Zero means the apps are congruent
                    // (`ConstFold` handles the conflict); two or more is a
                    // disjunction the e-graph cannot represent, so skip.
                    let mut diff: Option<[Id; 2]> = None;
                    let mut multiple = false;
                    for (la, ra) in largs.iter().zip(rargs.iter()) {
                        let (a, b) = (egraph.find(*la), egraph.find(*ra));
                        if a != b {
                            if diff.is_some() {
                                multiple = true;
                                break;
                            }
                            diff = Some([a, b]);
                        }
                    }
                    if let (false, Some([a, b])) = (multiple, diff)
                        && !known_disequal(egraph, a, b)
                        && self.memo.insert((*lf, [a, b]))
                    {
                        contras.push([a, b]);
                    }
                }
            }
        }
        let mut changed = Vec::new();
        for [a, b] in contras {
            let eq = egraph.add(Symbolic::Binary(BinOp::Eq, [a, b]));
            let false_ = egraph.add(Symbolic::Lit(Literal::Bool(false)));
            if egraph.union(eq, false_) {
                changed.push(egraph.find(eq));
            }
        }
        changed
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// Whether `a == b` (in either operand order) is already in the graph and
/// disproven. A **lookup**: mints no node.
fn known_disequal(egraph: &EGraph<Symbolic, ConstFold>, a: Id, b: Id) -> bool {
    [[a, b], [b, a]].into_iter().any(|args| {
        egraph
            .lookup(Symbolic::Binary(BinOp::Eq, args))
            .is_some_and(|eq| known_bool(egraph, eq) == Some(false))
    })
}

/// Applier for `distinguishing-observation`: **congruence, contrapositive at the
/// application**. Congruence gives `a ≡ b ⟹ f(a) ≡ f(b)`. Contrapositively, if
/// some `f` has `f(a)` and `f(b)` sitting in classes whose [`Fingerprint`](crate::verify::analysis::Fingerprint)s
/// differ, then `a ≡ b` is impossible — so an **undecided** `a == b` is `false`.
///
/// Sound for **any** `f`, injective or not: this is the contrapositive of
/// congruence, not of injectivity. Injectivity is merely the usual *reason* an
/// observation exists. Prusti encodes a primitive snapshot (`s_Int_isize`) as a
/// **domain** with a `cons`/`value` retraction rather than an `adt`, so
/// `s_Int_isize_cons(1)` and `s_Int_isize_cons(4)` carry no free-constructor
/// distinctness — but `ax_value` puts `value(cons(1)) ≡ 1` and
/// `value(cons(4)) ≡ 4` in the graph, and those two literals separate them. That
/// is what an enum snapshot tower's guards (`snap == cons(k)`) need pinned.
///
/// The mirror image of [`ContraCongruenceApplier`], which walks the *other*
/// direction: from an already-disproven `f(a⃗) == f(b⃗)` to an argument
/// disequality. Together they close the loop between arguments and applications.
///
/// **Unary observations only.** An n-ary `f` would additionally need every other
/// argument pair proven equal, which is the narrowing search `contra-congruence`
/// already pays for; the retraction pairs this exists for are all unary, so the
/// extra generality would be cost with no measured benefit.
///
/// Success pins the class to `false`, and the `known_bool` gate below then skips
/// it forever. A **failed** scan is the hot path: it finds nothing, and without a
/// memo it repeats in full on every saturation iteration, for every undecided
/// `Eq` class. On a payload enum that dominates everything else — an N=5 grid file
/// spent 11.9s here for 266 unions (45ms per union), and ablating the rule took
/// the file from 18.4s to 0.3s.
///
/// So a failed scan is memoized on `(l, r, |parents(l)|, |parents(r)|)`. Parent
/// lists only grow, so the lengths are a free monotone version stamp: the same
/// pair is re-scanned exactly when either side has gained a parent since the last
/// failure, which is when a new observation can have appeared.
///
/// **This trades completeness, not soundness.** A fingerprint can sharpen without
/// either class gaining a parent (the application's class merges with a literal),
/// and that refinement is not re-scanned. Missing a disproof only fails to prove
/// something — the safe direction — and the corpora pin that nothing regressed.
pub(super) struct DistinguishingObsApplier {
    /// Failed scans, keyed by the pair and its parent-count stamp.
    pub(super) memo: Memo<(Id, Id, usize, usize)>,
}

/// A class's observation map, built from a prefix of its parent list.
struct ObsEntry {
    /// How many of the class's parents [`ObsEntry::obs`] covers.
    scanned: usize,
    obs: Arc<Observations>,
}

thread_local! {
    /// Observation maps built during the current saturation run, keyed by the
    /// canonical class. Each covers a prefix of that class's parent list and is
    /// extended by scanning only the parents added since (see
    /// [`unary_observations`]). Scoped to one run (see [`new_scan_generation`])
    /// so a map built on one e-graph can never be read on another — ground and
    /// its clones share ids, and a clone's extra unions give the same id a
    /// different observation set.
    static OBS_CACHE: std::cell::RefCell<HashMap<Id, ObsEntry>> =
        std::cell::RefCell::new(HashMap::default());
}

/// Start a new observation-cache generation. Called once per saturation run: the
/// cached maps describe the graph that run is walking and nothing else.
pub(crate) fn new_scan_generation() {
    OBS_CACHE.with(|c| c.borrow_mut().clear());
}

/// The unary applications of one class: `(f, type args)` to the class of `f(x)`.
pub(super) type Observations = HashMap<(FuncId, Vec<Type>), Id>;

/// Every `(f, tys)` this class is the sole argument of, mapped to the class of
/// that application. The observation map of [`DistinguishingObsApplier`].
///
/// A map rather than a list: for a *unary* `f` and a fixed argument class, egg's
/// congruence memo already collapses every `f(x)` into one class, so a key cannot
/// collide. Building both sides as maps turns the pairing below into a hash join —
/// it used to be a nested loop over both observation lists. The stored
/// application classes are canonical when recorded; readers `find` them again.
///
/// **Only the parent node is read, not its class.** Each parent-list entry is
/// the id of the one node that has `x` as a child, and every node with a child
/// in `x`'s class is on that list: `add` pushes it, and `union` concatenates the
/// absorbed class's list. So `id_to_node(p)` sees every observation. Walking all
/// of `find(p)`'s nodes instead was quadratic, because the guards `s == cons(k)`
/// that get disproved all land in the `false` class, which was then rescanned
/// once per such parent.
///
/// **Incremental.** egg keeps the class with the longer parent list as the union
/// root and appends the absorbed list to it (`perform_union`, `concat_vecs`), so
/// for a fixed canonical id the list is append-only. The cached map covers a
/// prefix, and a later call scans only the parents added since. If `x` is
/// absorbed, its canonical id changes and the entry is never read again. An enum
/// match asks `s == cons(k)` once per variant, and every new guard is a new
/// parent of `s`: it used to force a full rebuild of `s`'s map.
pub(super) fn unary_observations(egraph: &EGraph<Symbolic, ConstFold>, x: Id) -> Arc<Observations> {
    let x = egraph.find(x);
    let parents = egraph[x].parents();
    let len = parents.len();
    OBS_CACHE.with(|c| {
        let mut cache = c.borrow_mut();
        let entry = cache.entry(x).or_insert_with(|| ObsEntry {
            scanned: 0,
            obs: Arc::default(),
        });
        assert!(
            entry.scanned <= len,
            "parent list of a canonical class shrank ({} -> {len}): egg's append-only \
             union invariant no longer holds",
            entry.scanned,
        );
        if entry.scanned < len {
            let obs = Arc::make_mut(&mut entry.obs);
            for p in parents.skip(entry.scanned) {
                if let Symbolic::FuncApp(f, tys, args) = egraph.id_to_node(p)
                    && args.len() == 1
                    && egraph.find(args[0]) == x
                {
                    obs.insert((*f, tys.to_vec()), egraph.find(p));
                }
            }
            entry.scanned = len;
        }
        Arc::clone(&entry.obs)
    })
}

impl Applier<Symbolic, ConstFold> for DistinguishingObsApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        // Only undecided equalities: a proven one is congruence's job, and a
        // disproven one is already what `contra-congruence` consumes.
        if known_bool(egraph, eclass).is_some() {
            return vec![];
        }
        // Canonical operand pairs of this class, deduplicated: several `Eq` nodes
        // in one class routinely name the same pair, and each used to pay for its
        // own pair of observation scans.
        let mut pairs: Vec<(Id, Id)> = Vec::new();
        for node in &egraph[eclass].nodes {
            let Symbolic::Binary(BinOp::Eq, [l, r]) = node else {
                continue;
            };
            let (l, r) = (egraph.find(*l), egraph.find(*r));
            if l != r && !pairs.contains(&(l, r)) {
                pairs.push((l, r));
            }
        }

        let mut disprove = false;
        'outer: for (l, r) in pairs {
            // Version stamp: parent lists only grow, so equal lengths mean no new
            // observation can have shown up on either side since the last failure.
            let stamp = (l, r, egraph[l].parents().len(), egraph[r].parents().len());
            if !self.memo.insert(stamp) {
                continue;
            }
            let obs_l = unary_observations(egraph, l);
            if obs_l.is_empty() {
                continue;
            }
            let obs_r = unary_observations(egraph, r);
            // Hash join on the observation key instead of the old nested loop.
            for (key, app_r) in obs_r.iter() {
                let Some(app_l) = obs_l.get(key) else {
                    continue;
                };
                // Cached ids may have been absorbed since they were recorded.
                let (app_l, app_r) = (&egraph.find(*app_l), &egraph.find(*app_r));
                if app_l == app_r {
                    continue;
                }
                let (Some(fp_l), Some(fp_r)) = (
                    egraph[*app_l].data.fingerprint(),
                    egraph[*app_r].data.fingerprint(),
                ) else {
                    continue;
                };
                if fp_l.differs_from(&fp_r) {
                    disprove = true;
                    break 'outer;
                }
            }
        }
        if !disprove {
            return vec![];
        }
        let false_ = egraph.add(Symbolic::Lit(Literal::Bool(false)));
        if egraph.union(eclass, false_) {
            vec![egraph.find(eclass)]
        } else {
            vec![]
        }
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// Applier for `eq-false-then`/`eq-false-else`: **unit propagation through an
/// `ite` operand** of a **disproven** equality. From `(ite c x y) == z` proven
/// `false` (an assumed `d != k`, e.g. a Prusti enum discriminant) with one arm already equal to `z`:
///
/// - `then_side` (`x ≡ z`) ⟹ `c = false` (taking the true branch would
///   satisfy the equality) `∧ (y == z) = false` (the value is the false
///   branch's)
/// - else side (`y ≡ z`) ⟹ `c = true ∧ (x == z) = false` (mirrored)
///
/// The second consequence recurses down a nested ite tower (a 3+-variant enum
/// discriminator): the derived disequality lands back in the `Eq` bucket, so the
/// next saturation iteration picks it up, one level per iteration. Two assumed
/// disequalities pinning `c` both ways make the graph inconsistent — which is
/// enum-match exhaustiveness.
///
/// Deliberately **not** syntactic distribution
/// (`(ite c x y) == z ⇒ ite c (x==z) (y==z)`): the pattern form cross-multiplies
/// the ite guard towers `implication()` builds (~75x node blowup). This
/// derivation adds at most one `Eq` node per step and otherwise only unions.
pub(super) struct EqFalseUnitApplier {
    /// Which arm of the ite the other operand must match (see rule doc).
    pub(super) then_side: bool,
    /// Cost guard: one derivation per canonical `[c, x, y, z]` quadruple
    /// (re-deriving is idempotent — the unions no-op).
    pub(super) memo: Memo<[Id; 4]>,
}

impl Applier<Symbolic, ConstFold> for EqFalseUnitApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        if known_bool(egraph, eclass) != Some(false) {
            return vec![];
        }
        // Each derivation: pin `cond` to `cond_val`, and disprove the other
        // arm's comparison `other == z`.
        let mut derivs: Vec<(Id, bool, Id, Id)> = Vec::new();
        for node in &egraph[eclass].nodes {
            let Symbolic::Binary(BinOp::Eq, [l, r]) = node else {
                continue;
            };
            for (ite_side, z) in [(*l, *r), (*r, *l)] {
                let (ite_side, z) = (egraph.find(ite_side), egraph.find(z));
                for inner in &egraph[ite_side].nodes {
                    let Symbolic::Ite([c, x, y]) = inner else {
                        continue;
                    };
                    let (c, x, y) = (egraph.find(*c), egraph.find(*x), egraph.find(*y));
                    let (matched, cond_val, other) = if self.then_side {
                        (x == z, false, y)
                    } else {
                        (y == z, true, x)
                    };
                    if !matched || !self.memo.insert([c, x, y, z]) {
                        continue;
                    }
                    derivs.push((c, cond_val, other, z));
                }
            }
        }
        let mut changed = Vec::new();
        for (cond, cond_val, other, z) in derivs {
            let lit = egraph.add(Symbolic::Lit(Literal::Bool(cond_val)));
            if egraph.union(cond, lit) {
                changed.push(egraph.find(cond));
            }
            let other_eq = egraph.add(Symbolic::Binary(BinOp::Eq, [other, z]));
            let false_ = egraph.add(Symbolic::Lit(Literal::Bool(false)));
            if egraph.union(other_eq, false_) {
                changed.push(egraph.find(other_eq));
            }
        }
        changed
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// Applier for `eq-true-union`: when a matched `Eq` e-class is proven `true`,
/// union its two argument e-classes. Sound (proven `a == b` ⇒ same value) and
/// size-non-increasing (only merges existing e-classes, never adds nodes).
pub(super) struct UnionEqArgs {
    pub(super) a: Var,
    pub(super) b: Var,
}

impl Applier<Symbolic, ConstFold> for UnionEqArgs {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        // Only fire once the equality is actually known true. `Assume` seeds
        // this by unioning the `Eq` e-class with `Lit(true)`, which
        // `ConstFold` records as `Data::Known(Bool(true))`.
        if !matches!(egraph[eclass].data.known(), Some(Literal::Bool(true))) {
            return vec![];
        }
        let a = subst[self.a];
        let b = subst[self.b];
        if egraph.union(a, b) {
            vec![egraph.find(a)]
        } else {
            vec![]
        }
    }

    fn vars(&self) -> Vec<Var> {
        vec![self.a, self.b]
    }
}

/// `address-injectivity`: a field or predicate **address function** is
/// injective, since two locations are the same location exactly when their
/// arguments are. For an `==` between two applications of the same address
/// function `g` (one of `funcs`, collected by the verifier from the program),
/// its class gains the argument-wise equality:
///
/// ```text
/// g(a) == g(b)              ≡  a == b
/// g(a1, a2) == g(b1, b2)    ≡  ite(a1 == b1, a2 == b2, false)
/// ```
///
/// so a disproven argument pair decides the address equality `false` (and
/// all-proven pairs decide it `true`). Arguments already in one class are left
/// out of the conjunction. Demand-driven: it only looks at `==` nodes that
/// exist, so an address no one compares costs nothing.
pub(crate) fn address_injectivity_rule(funcs: HashSet<FuncId>) -> Rule {
    timed(bucket_rule(
        "address-injectivity",
        EqBucketSearcher,
        AddrInjectivityApplier {
            funcs,
            memo: Memo::new(),
        },
    ))
}

/// Applier for [`address_injectivity_rule`].
pub(super) struct AddrInjectivityApplier {
    /// The address functions: members applied with an address result type.
    funcs: HashSet<FuncId>,
    /// Cost guard, keyed by the function and the canonical pair of address
    /// classes it related (re-deriving is idempotent — the unions no-op).
    memo: Memo<(FuncId, [Id; 2])>,
}

impl Applier<Symbolic, ConstFold> for AddrInjectivityApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        // The differing argument pairs of each address equality in this class.
        let mut found: Vec<Vec<[Id; 2]>> = Vec::new();
        for node in &egraph[eclass].nodes {
            let Symbolic::Binary(BinOp::Eq, [l, r]) = node else {
                continue;
            };
            let (l, r) = (egraph.find(*l), egraph.find(*r));
            if l == r {
                continue;
            }
            'apps: for lapp in &egraph[l].nodes {
                let Symbolic::FuncApp(f, ltys, largs) = lapp else {
                    continue;
                };
                if !self.funcs.contains(f) {
                    continue;
                }
                for rapp in &egraph[r].nodes {
                    let Symbolic::FuncApp(g, rtys, rargs) = rapp else {
                        continue;
                    };
                    if g != f || rtys != ltys || rargs.len() != largs.len() {
                        continue;
                    }
                    if self.memo.insert((*f, [l, r])) {
                        found.push(
                            largs
                                .iter()
                                .zip(rargs.iter())
                                .map(|(a, b)| [egraph.find(*a), egraph.find(*b)])
                                .filter(|[a, b]| a != b)
                                .collect(),
                        );
                    }
                    break 'apps;
                }
            }
        }
        let mut changed = Vec::new();
        for pairs in found {
            // No differing pair: the applications are congruent, and the
            // e-graph has already merged `l` and `r`.
            let Some((&[a, b], rest)) = pairs.split_last() else {
                continue;
            };
            let false_ = egraph.add(Symbolic::Lit(Literal::Bool(false)));
            let mut conj = egraph.add(Symbolic::Binary(BinOp::Eq, [a, b]));
            for &[a, b] in rest.iter().rev() {
                let eq = egraph.add(Symbolic::Binary(BinOp::Eq, [a, b]));
                conj = egraph.add(Symbolic::Ite([eq, conj, false_]));
            }
            if egraph.union(eclass, conj) {
                changed.push(egraph.find(eclass));
            }
        }
        changed
    }
}
