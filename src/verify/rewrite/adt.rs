//! ADT rules: projection, accessor and tester reductions plus variant
//! narrowing, minted per concept by the `FuncRegistry`, and the shared
//! op-indexed searcher they use. What a class's value may be is tracked by the
//! `ConstFold` variant sets (`Data::Adt`); the testers read those sets, and
//! decided testers narrow them.

use crate::dhash::HashMap;
use std::collections::BTreeSet;
use std::sync::Arc;

use egg::{Applier, EGraph, Id, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var};

use crate::verify::analysis::{AdtData, ClassData, ConstFold, Data};
use crate::verify::lang::{Discriminant, FuncId, Symbolic};
use crate::vmir::{Literal, MemberId, Type};

use super::*;

/// Build the projection reduction `accessor(ctor(a0..an)) ⇒ a_index` for a
/// single member id, including ones minted after `VerifyContext` construction
/// (monomorphic Option instances).
pub fn proj_rule(accessor: FuncId, ctor: FuncId, index: usize) -> Rule {
    timed(
        Rewrite::new(
            format!("proj-{}", accessor.0),
            UnaryAppSearcher { func: accessor },
            ProjApplier { ctor, index },
        )
        .expect("valid proj rewrite"),
    )
}

/// Build the accessor rule for one constructor: every application
/// `C(a₀, …, aₙ)` gets its accessors, `C.i(C(a₀, …, aₙ)) ≡ aᵢ`. `accessors` is
/// indexed by field.
///
/// This subsumes injectivity: two applications `C(a..) ≡ C(b..)` share one class
/// `x`, so they share the one node `C.i(x)`, which is then equal to both `aᵢ`
/// and `bᵢ`. Congruence alone runs only *forward*; the accessor terms give the
/// backward direction even where the program never projects.
pub fn accessor_rule(ctor: FuncId, accessors: Box<[FuncId]>) -> Rule {
    // Created nodes only: `Cᵢ(x) ≡ aᵢ` survives every later union by
    // congruence, so a constructor application needs it once.
    timed(queue_rule(
        &format!("accessor-{}", ctor.0),
        vec![Discriminant::FuncApp(ctor)],
        true,
        AccessorRule { ctor, accessors },
    ))
}

/// Build the tester reduction for the tester `is_fn` of constructor `ctor`: the
/// tester folds to `true` when its argument's variant set is `{ctor}` and to
/// `false` when the set excludes `ctor`. `sole` marks the only constructor of a
/// single-variant ADT, whose tester is always `true`. Sound because ADT
/// constructors are free and exhaustive.
pub fn is_rule(is_fn: FuncId, ctor: FuncId, sole: bool) -> Rule {
    timed(queue_rule(
        &format!("is-{}", is_fn.0),
        vec![Discriminant::FuncApp(is_fn)],
        false,
        IsRule { is_fn, ctor, sole },
    ))
}

/// The pattern variable bound to the argument of a unary application.
pub(super) fn arg_x() -> Var {
    var("?x")
}

/// Searcher for a unary application `func(base)`: matches any `FuncApp(func, _,
/// [base])` node (its ground type args live in the discriminant and are ignored
/// here) and binds `?x` to the single value arg. FuncApp isn't string-matchable,
/// so this is hand-written. Shared by the tester and projection reductions.
pub(super) struct UnaryAppSearcher {
    pub(super) func: FuncId,
}

impl Searcher<Symbolic, ConstFold> for UnaryAppSearcher {
    /// Seed only from the e-classes that contain a node with this concept's
    /// operator (egg's `classes_by_op` op-index), instead of egg's default
    /// whole-e-graph scan. Sound because the ground type instantiation is **not**
    /// in the discriminant (it lives in the enode payload), so a single
    /// `Discriminant::FuncApp(func)` bucket holds every instantiation of `func`.
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        let Some(ids) = egraph.classes_for_op(&Discriminant::FuncApp(self.func)) else {
            return vec![];
        };
        let mut ms = Vec::new();
        let mut limit = limit;
        for eclass in ids {
            if limit == 0 {
                break;
            }
            if let Some(m) = self.search_eclass_with_limit(egraph, eclass, limit) {
                limit -= m.substs.len();
                ms.push(m);
            }
        }
        ms
    }

    fn search_eclass_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        eclass: Id,
        limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        let mut substs = Vec::new();
        for node in &egraph[eclass].nodes {
            if let Symbolic::FuncApp(f, _, args) = node
                && *f == self.func
                && args.len() == 1
            {
                let mut subst = Subst::default();
                subst.insert(arg_x(), args[0]);
                substs.push(subst);
                if substs.len() >= limit {
                    break;
                }
            }
        }
        if substs.is_empty() {
            None
        } else {
            Some(SearchMatches {
                eclass,
                substs,
                ast: None,
            })
        }
    }

    fn vars(&self) -> Vec<Var> {
        vec![arg_x()]
    }
}

/// [`is_rule`]: reads the argument's variant set from its `ConstFold` data (no
/// node scan) and unions the tester with `true` when the set is `{ctor}`, with
/// `false` when the set excludes `ctor`. While several variants are still
/// possible (or nothing is known), the tester is left alone.
pub(super) struct IsRule {
    /// The tester.
    pub(super) is_fn: FuncId,
    /// The constructor this tester tests for (`cons(adt, variant)`).
    pub(super) ctor: FuncId,
    /// `ctor` is its head's only constructor, so the tester holds whatever is
    /// known about the argument.
    pub(super) sole: bool,
}

impl NodeRule for IsRule {
    fn apply_node(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        node: &Symbolic,
        changed: &mut Vec<Id>,
    ) {
        let Symbolic::FuncApp(f, _, args) = node else {
            return;
        };
        if *f != self.is_fn || args.len() != 1 {
            return;
        }
        let holds = match &egraph[args[0]].data.value {
            _ if self.sole => true,
            Data::Adt(adt) if !adt.possible.contains(&self.ctor) => false,
            Data::Adt(adt) if adt.possible.len() == 1 => true,
            // Several variants still possible, or nothing known yet.
            _ => return,
        };
        union_lit(egraph, class, Literal::Bool(holds), changed);
    }
}

/// Variant narrowing for the testers of one ADT head: a decided tester narrows
/// its argument's variant set. `is_C(x) = true` intersects the set with `{C}`,
/// `is_C(x) = false` removes `C`; an argument with nothing known starts from all
/// of the head's constructors. An empty result makes the class `Inconsistent`.
/// Exclusivity, the last variant and "all testers false" all follow from the
/// set, and [`is_rule`] reads it back into the other testers.
///
/// **One rule per head**, not one per tester: the decided testers of every
/// variant share the `true` and `false` classes, so per-tester rules would each
/// walk those classes again. `ctors` and `testers` are indexed by variant.
pub fn variant_narrow_rule(head: MemberId, ctors: Arc<[FuncId]>, testers: Arc<[FuncId]>) -> Rule {
    let variant_of = testers.iter().enumerate().map(|(v, &t)| (t, v)).collect();
    timed(queue_rule(
        &format!("variant-narrow-{}", head.0),
        testers.iter().map(|&t| Discriminant::FuncApp(t)).collect(),
        false,
        VariantNarrowApplier {
            head,
            ctors,
            variant_of,
        },
    ))
}

/// Applier for [`variant_narrow_rule`].
pub(super) struct VariantNarrowApplier {
    /// The ADT head whose testers this rule narrows.
    pub(super) head: MemberId,
    /// All constructors of the head, indexed by variant.
    pub(super) ctors: Arc<[FuncId]>,
    /// Tester → its variant, an index into `ctors`.
    pub(super) variant_of: HashMap<FuncId, usize>,
}

impl VariantNarrowApplier {
    /// Narrows `x` by one tester application `is_C[tys](x)`, `C` the
    /// `variant`-th, known to be `holds`. Writes the data only when the set
    /// shrinks (or `x` had none), and reports `x` as changed then: a data-only
    /// change moves no node or class count, so without the report egg would
    /// take the iteration for saturated.
    fn apply_app(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        holds: bool,
        variant: usize,
        tys: Box<[Type]>,
        x: Id,
        changed: &mut Vec<Id>,
    ) {
        let x = egraph.find(x);
        // What is known so far; `Unknown` means every variant is still possible.
        let current: BTreeSet<FuncId> = match &egraph[x].data.value {
            Data::Adt(adt) => adt.possible.clone(),
            Data::Unknown => self.ctors.iter().copied().collect(),
            // Already contradictory: nothing to narrow.
            Data::Inconsistent => return,
            Data::Known(lit) => panic!("type error: tester applied to literal {lit:?}"),
        };

        let ctor = self.ctors[variant];
        let narrowed: BTreeSet<FuncId> = if holds {
            current.iter().filter(|&c| *c == ctor).copied().collect()
        } else {
            current.iter().filter(|&c| *c != ctor).copied().collect()
        };

        // only write when something changed
        let was_unknown = matches!(egraph[x].data.value, Data::Unknown);
        if !was_unknown && narrowed.len() == current.len() {
            return;
        }

        let data = if narrowed.is_empty() {
            Data::Inconsistent
        } else {
            Data::Adt(AdtData {
                head: self.head,
                tys,
                possible: narrowed,
            })
        };
        // Narrowing changes what the value may be, not how deep the class is
        // or whether it reaches a quantifier.
        let ClassData {
            generation,
            has_forall,
            ref unique,
            ..
        } = egraph[x].data;
        let unique = unique.clone();
        // A direct data change bypasses the union and rebuild hooks.
        crate::verify::node_queue::on_data_changed(egraph, x);
        egraph.set_analysis_data(
            x,
            ClassData {
                value: data,
                generation,
                has_forall,
                unique,
            },
        );
        changed.push(x);
    }
}

impl NodeRule for VariantNarrowApplier {
    /// One decided tester node: narrow its argument.
    fn apply_node(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        node: &Symbolic,
        changed: &mut Vec<Id>,
    ) {
        let Some(&Literal::Bool(holds)) = egraph[class].data.known() else {
            return;
        };
        if let Symbolic::FuncApp(f, tys, args) = node
            && let Some(&variant) = self.variant_of.get(f)
        {
            self.apply_app(egraph, holds, variant, tys.clone(), args[0], changed);
        }
    }
}

/// [`accessor_rule`]: for an application `C(a₀, …, aₙ)` of `ctor` in class `x`,
/// adds `accessorᵢ(x)` at the application's own type args and unions it with
/// `aᵢ`.
pub(super) struct AccessorRule {
    pub(super) ctor: FuncId,
    /// The constructor's field accessors, indexed by field.
    pub(super) accessors: Box<[FuncId]>,
}

impl NodeRule for AccessorRule {
    fn apply_node(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        node: &Symbolic,
        changed: &mut Vec<Id>,
    ) {
        let Symbolic::FuncApp(f, tys, args) = node else {
            return;
        };
        if *f != self.ctor {
            return;
        }
        assert_eq!(
            args.len(),
            self.accessors.len(),
            "constructor {:?} applied to {} args but has {} accessors",
            self.ctor,
            args.len(),
            self.accessors.len()
        );
        for (&accessor, &arg) in self.accessors.iter().zip(args) {
            let app = egraph.add(Symbolic::FuncApp(accessor, tys.clone(), Box::new([class])));
            union_classes(egraph, app, arg, changed);
        }
    }
}

/// Applier for the projection reduction: if the argument's e-class holds the
/// matching constructor `ctor`, union the `accessor(..)` e-class with that
/// constructor's `index`-th value argument. (Type args are not children, so the
/// value args start at 0.)
pub(super) struct ProjApplier {
    pub(super) ctor: FuncId,
    pub(super) index: usize,
}

impl ProjApplier {
    /// Extract the projected field out of `class`, returning the e-class of the
    /// result (adding `ite` nodes as needed). Either the ctor is directly present
    /// (return the field arg), or the class holds an `ite` whose both arms extract
    /// recursively — the projection commutes into the `ite`
    /// (`projᵢ(ite(c, cons(a..), cons(b..))) ⇒ ite(c, aᵢ, bᵢ)`). The commuting arm
    /// connects an enum discriminator's boxed `ite` body to a switch comparing the
    /// *unboxed* value; without it `proj∘cons` never fires, since the arg class
    /// holds an `Ite` rather than the ctor.
    ///
    /// The argument class is frequently a **shared** `ite`-DAG, so `memo` caches
    /// the per-class result — otherwise a DAG with `d` shared classes is walked
    /// over up to `2^d` distinct paths. `seen` is the in-progress cycle guard: a
    /// class whose extraction depends on an active cycle is *not* memoized (its
    /// `acyclic` return is `false`).
    ///
    /// Returns `(result, acyclic)`: `result` is the extracted class (or `None` if
    /// not projectable); `acyclic` is `false` iff the computation short-circuited
    /// on an in-progress class, marking the result as not cacheable by callers.
    fn project(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        memo: &mut HashMap<Id, Option<Id>>,
        seen: &mut Vec<Id>,
    ) -> (Option<Id>, bool) {
        let class = egraph.find(class);
        if let Some(&r) = memo.get(&class) {
            return (r, true);
        }
        if seen.contains(&class) {
            return (None, false);
        }
        seen.push(class);
        // Read-only scan: a direct ctor hit wins; otherwise collect the `ite`
        // triples in node order. Copy the ids out so the `&egraph` borrow ends
        // before the recursive `&mut egraph` calls below.
        let mut field = None;
        let mut ites: Vec<[Id; 3]> = Vec::new();
        for node in &egraph[class].nodes {
            match node {
                Symbolic::FuncApp(c, _, args) if *c == self.ctor && self.index < args.len() => {
                    field = Some(args[self.index]);
                    break;
                }
                Symbolic::Ite([c, t, e]) => ites.push([*c, *t, *e]),
                _ => {}
            }
        }
        let mut result = None;
        let mut acyclic = true;
        if let Some(f) = field {
            result = Some(f);
        } else {
            for [c, t, e] in ites {
                let (tr, ta) = self.project(egraph, t, memo, seen);
                acyclic &= ta;
                let Some(tid) = tr else { continue };
                let (er, ea) = self.project(egraph, e, memo, seen);
                acyclic &= ea;
                let Some(eid) = er else { continue };
                result = Some(egraph.add(Symbolic::Ite([c, tid, eid])));
                break;
            }
        }
        seen.pop();
        if acyclic {
            memo.insert(class, result);
        }
        (result, acyclic)
    }
}

impl Applier<Symbolic, ConstFold> for ProjApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let xc = egraph.find(subst[arg_x()]);
        let (Some(field), _) = self.project(egraph, xc, &mut HashMap::default(), &mut Vec::new())
        else {
            return vec![];
        };
        if egraph.union(eclass, field) {
            vec![egraph.find(eclass)]
        } else {
            vec![]
        }
    }

    fn vars(&self) -> Vec<Var> {
        vec![arg_x()]
    }
}

#[cfg(test)]
mod bench {
    //! Micro-benchmark: the production [`UnaryAppSearcher`] (seeds from egg's
    //! `classes_by_op` op-index via its `search_with_limit` override) vs an
    //! otherwise-identical searcher that uses egg's default whole-e-graph scan.
    //!
    //! Run with: `cargo test --lib --release rewrite::bench -- --ignored --nocapture`.
    use super::*;
    use crate::verify::analysis::ConstFold;
    use egg::Runner;
    use std::time::{Duration, Instant};

    /// Same per-e-class match logic as [`UnaryAppSearcher`] but **without** the
    /// `search_with_limit` override — so it inherits egg's default, which scans
    /// every e-class in the graph. This is the "before" baseline.
    struct ScanSearcher {
        func: FuncId,
    }

    impl Searcher<Symbolic, ConstFold> for ScanSearcher {
        fn search_eclass_with_limit(
            &self,
            egraph: &EGraph<Symbolic, ConstFold>,
            eclass: Id,
            limit: usize,
        ) -> Option<SearchMatches<'_, Symbolic>> {
            let mut substs = Vec::new();
            for node in &egraph[eclass].nodes {
                if let Symbolic::FuncApp(f, _, args) = node
                    && *f == self.func
                    && args.len() == 1
                {
                    let mut subst = Subst::default();
                    subst.insert(arg_x(), args[0]);
                    substs.push(subst);
                    if substs.len() >= limit {
                        break;
                    }
                }
            }
            if substs.is_empty() {
                None
            } else {
                Some(SearchMatches {
                    eclass,
                    substs,
                    ast: None,
                })
            }
        }

        fn vars(&self) -> Vec<Var> {
            vec![arg_x()]
        }
    }

    /// Build an e-graph with `n_concepts` distinct ADT-like concepts — each a
    /// `proj(cons(x))` tower with its own `(cons, proj)` `FuncId`s — plus
    /// `n_filler` unrelated singleton e-classes that match no proj rule (the work
    /// the whole-graph scan wastes time on). Returns the graph and the concepts.
    fn build(
        n_concepts: usize,
        n_filler: usize,
    ) -> (EGraph<Symbolic, ConstFold>, Vec<(FuncId, FuncId)>) {
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let mut concepts = Vec::with_capacity(n_concepts);
        for i in 0..n_concepts {
            let cons_id = FuncId(1000 + 2 * i);
            let proj_id = FuncId(1000 + 2 * i + 1);
            let x = g.add(Symbolic::Fresh(i as u32));
            let cons = g.add(Symbolic::FuncApp(cons_id, Box::new([]), Box::new([x])));
            g.add(Symbolic::FuncApp(proj_id, Box::new([]), Box::new([cons])));
            concepts.push((cons_id, proj_id));
        }
        for j in 0..n_filler {
            g.add(Symbolic::Fresh((n_concepts + j) as u32));
        }
        g.rebuild();
        (g, concepts)
    }

    /// Best wall-clock of 5 saturation runs over a fresh clone of `g`.
    fn best_of_5(g: &EGraph<Symbolic, ConstFold>, rules: &[Rule]) -> Duration {
        let mut best = Duration::MAX;
        for _ in 0..5 {
            let eg = g.clone();
            let start = Instant::now();
            let runner = Runner::default()
                .with_node_limit(10_000_000)
                .with_iter_limit(100)
                .with_time_limit(Duration::from_secs(120))
                .with_egraph(eg)
                .run(rules);
            best = best.min(start.elapsed());
            std::hint::black_box(runner.egraph.total_size());
        }
        best
    }

    #[test]
    #[ignore = "perf benchmark; run explicitly with --ignored --nocapture"]
    fn indexed_searcher_beats_whole_graph_scan() {
        let n_concepts = 500;
        let n_filler = 20_000;
        let (g, concepts) = build(n_concepts, n_filler);

        let indexed: Vec<Rule> = concepts.iter().map(|(c, p)| proj_rule(*p, *c, 0)).collect();
        let naive: Vec<Rule> = concepts
            .iter()
            .map(|(c, p)| {
                Rewrite::new(
                    format!("scan-{}", p.0),
                    ScanSearcher { func: *p },
                    ProjApplier { ctor: *c, index: 0 },
                )
                .expect("valid rule")
            })
            .collect();

        let t_naive = best_of_5(&g, &naive);
        let t_indexed = best_of_5(&g, &indexed);

        eprintln!(
            "concepts={n_concepts} filler_eclasses={n_filler} rules={}",
            concepts.len()
        );
        eprintln!("whole-graph scan : {t_naive:?}");
        eprintln!("classes_by_op    : {t_indexed:?}");
        eprintln!(
            "speedup          : {:.1}x",
            t_naive.as_secs_f64() / t_indexed.as_secs_f64().max(f64::MIN_POSITIVE)
        );
        assert!(
            t_indexed < t_naive,
            "indexed seeding should beat the whole-graph scan"
        );
    }
}
