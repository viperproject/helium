//! Pure `forall` quantifiers: trigger matching against a prepared term and the
//! rule that instantiates a quantifier body.
//!
//! Builds its instances through `super::recipe`; nothing here flows back the
//! other way.

use std::sync::{Arc, RwLock};

use egg::{
    Applier, EGraph, Id, Language, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var,
};

use crate::verify::analysis::{ConstFold, Data};
use crate::verify::lang::{Discriminant, FuncId, RecipeId, Symbolic};
use crate::verify::quant::{Guard, RecipeTable};
use crate::verify::stats;
use crate::vmir::{BinOp, CollKind, CollOp, Literal, Type, Val};

use super::*;

mod index;
mod join;
pub(in crate::verify) use index::{ForallIndex, TriggerChanges};
pub(in crate::verify) use join::TriggerPlan;

type Graph = EGraph<Symbolic, ConstFold>;

/// The head of a trigger application, resolved to what the e-graph speaks.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum TermHead {
    /// A `FuncApp` with this function and type payload.
    Func {
        func: FuncId,
        type_args: Box<[Type]>,
    },
    /// A `Symbolic::Coll` of these collection type arguments and operation.
    Coll(Box<[Type]>, CollOp),
    /// A `Symbolic::CollLit` of this kind and element type.
    CollLit(CollKind, Type),
}

impl TermHead {
    /// The operator shared by this pattern and its candidate applications.
    fn discriminant(&self) -> Discriminant {
        match self {
            TermHead::Func { func, .. } => Discriminant::FuncApp(*func),
            TermHead::Coll(_, op) => Discriminant::Coll(*op),
            TermHead::CollLit(kind, _) => Discriminant::CollLit(*kind),
        }
    }

    fn types(&self) -> &[Type] {
        match self {
            Self::Func { type_args, .. } | Self::Coll(type_args, _) => type_args,
            Self::CollLit(_, ty) => std::slice::from_ref(ty),
        }
    }
}

/// One trigger pattern term, with every head resolved (the applier has no
/// registry access). The `vmir::TrigTerm` grammar, flattened to what the e-graph
/// speaks: an `App` matches a node of its head with the same arity, whose
/// argument e-classes match `args` recursively.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum PreparedTerm {
    Bound(usize),
    Capture(usize),
    Lit(Literal),
    /// Any e-class ([`vmir::TrigTerm::Wild`](crate::vmir::TrigTerm::Wild)).
    Wild,
    App {
        head: TermHead,
        args: Vec<PreparedTerm>,
    },
}

/// One top-level term of a prepared trigger group: its pattern, and whether
/// it is a **true-trigger** ([`vmir::TriggerTerm`](crate::vmir::TriggerTerm)),
/// which matches only an application the e-graph knows to be `true`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct PreparedTrigger {
    pub(crate) term: PreparedTerm,
    pub(crate) must_be_true: bool,
}

impl PreparedTrigger {
    /// An ordinary term, which matches whatever its application's value.
    pub(crate) fn any(term: PreparedTerm) -> Self {
        PreparedTrigger {
            term,
            must_be_true: false,
        }
    }
}

/// The type payload `tys` extended so that the pattern type arguments `pats`
/// equal the ground `ground`, fixing open type parameters as needed; `None` on a
/// mismatch. For a ground quantifier (no type payload) this is plain equality.
fn match_types(pats: &[Type], ground: &[Type], tys: &[Type]) -> Option<Vec<Type>> {
    if pats.len() != ground.len() {
        return None;
    }
    if tys.is_empty() {
        return (pats == ground).then(Vec::new);
    }
    // Fixed parameters are substituted in; an open one stays `Generic(i)` and is
    // bound by the match.
    let mut bound = vec![None; tys.len()];
    for (p, g) in pats.iter().zip(ground) {
        if !p.subst_generics(tys).match_generics(g, &mut bound) {
            return None;
        }
    }
    Some(
        tys.iter()
            .zip(bound)
            .map(|(t, b)| b.unwrap_or_else(|| t.clone()))
            .collect(),
    )
}

/// Schedule one batch whenever the graph has pending trigger work.
struct ForallSearcher;

impl Searcher<Symbolic, ConstFold> for ForallSearcher {
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        // O(1) delta check: skip the entire rule when nothing in the e-graph
        // changed since the previous pass.
        if limit == 0 || !egraph.analysis.forall_index.has_work(egraph) {
            return Vec::new();
        }
        batch_match(egraph)
    }

    fn search_eclass_with_limit(
        &self,
        _egraph: &EGraph<Symbolic, ConstFold>,
        _eclass: Id,
        _limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        None
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// New and retried groups search the full graph. An incremental search
/// restricts one trigger to changed applications, in any join order.
/// The clause `Ite(forall, res[caps, σ], true) == true` releases its
/// instance only when the quantifier becomes true.
///
/// The payload and matching terms fix the types of a generic quantifier.
/// Substitute those types into the body and any nested quantifier payloads.
///
/// Memoized per `(recipe, types, caps ++ σ)` (canonicalized at insert) — a
/// saturation-cost guard only, since instances are idempotent.
///
/// An instance's generation is one more than the deepest class its trigger
/// matched (captures included); one deeper than [`MAX_GENERATION`] is deferred:
/// not built and not memoized, so it is built once a union makes a matched class
/// shallower.
///
/// The table is interned into as bodies are walked, so this holds it behind the
/// shared lock rather than a snapshot. Only reads happen here: a nested recipe is
/// interned innermost-first with its encloser, on the eval walk, never from inside
/// a rule.
struct ForallApplier {
    table: Arc<RwLock<RecipeTable>>,
    memo: Memo<InstanceKey>,
}

type InstanceKey = (RecipeId, Vec<Type>, Vec<Id>);

/// One body step evaluated against the e-graph **without adding to it**: the
/// e-class that already holds it, if any, and the value it folds to.
struct Probe {
    class: Option<Id>,
    value: Data,
}

impl Probe {
    fn literal(reads: &mut index::GuardReads, lit: &Literal) -> Self {
        Probe {
            class: reads.lookup(Symbolic::Lit(lit.clone())),
            value: Data::Known(lit.clone()),
        }
    }
}

/// Evaluate without adding terms. The seed and all successful lookups are
/// canonical in the same rebuilt graph.
fn guard_holds(reads: &mut index::GuardReads, guard: &Guard, vals: &[Id], tys: &[Type]) -> bool {
    let mut probes = Vec::with_capacity(vals.len() + guard.insts.len());
    probes.extend(vals.iter().map(|&c| Probe {
        class: Some(c),
        value: reads.value(c).clone(),
    }));
    for inst in &guard.insts {
        if matches!(inst, AxiomInst::Token { .. }) {
            continue;
        }
        // Temps already index the probe array. Literal operands need slots
        // only until this instruction has been evaluated.
        let result = probes.len();
        let Some(mut node) = inst.node(tys, |v| match v {
            Val::Temp(n) => Id::from(*n),
            Val::Literal(l) => {
                probes.push(Probe::literal(reads, l));
                Id::from(probes.len() - 1)
            }
        }) else {
            continue;
        };
        if let Symbolic::Coll(_, op, args) = &node
            && op.is_eq()
        {
            node = Symbolic::Binary(BinOp::Eq, [args[0], args[1]]);
        }
        let operand = |id: Id| &probes[usize::from(id)];
        // Reflexive comparisons also fold when no comparison node exists.
        let probe = if let Symbolic::Binary(op @ (BinOp::Eq | BinOp::LtI | BinOp::LtR), [a, b]) =
            node
            && let Some(c) = operand(a).class
            && operand(b).class == Some(c)
        {
            Probe::literal(reads, &Literal::Bool(op == BinOp::Eq))
        } else {
            // A missing operand is itself a tracked lookup.
            let class = (|| {
                let mut key = node.clone();
                for id in key.children_mut() {
                    *id = operand(*id).class?;
                }
                reads.lookup(key)
            })();
            let value = match class.map(|c| reads.value(c).clone()) {
                None | Some(Data::Unknown) => reads.fold(&node, |&i| &operand(i).value),
                Some(value) => value,
            };
            Probe { class, value }
        };
        probes.truncate(result);
        probes.push(probe);
    }
    guard.conds.iter().all(|c| match c {
        Val::Temp(n) => matches!(probes[*n].value, Data::Known(Literal::Bool(true))),
        Val::Literal(l) => matches!(l, Literal::Bool(true)),
    })
}

impl ForallApplier {
    fn instances(
        &self,
        egraph: &Graph,
        table: &RecipeTable,
        index: &mut ForallIndex,
        batch: &index::Batch,
        match_start: std::time::Instant,
    ) -> Vec<(index::Group, InstanceKey, u32)> {
        let mut pending = Vec::new();
        let mut guard_time = std::time::Duration::ZERO;
        let (mut total_matches, mut skipped, mut memo_hits, mut peak) = (0, 0, 0, 0);
        let mut caps = Vec::new();
        let mut deferred_cnt = 0;
        for &(job, delta) in &batch.groups {
            let Symbolic::Forall(rid, tys, raw_caps) = egraph.id_to_node(job.quant) else {
                unreachable!()
            };
            let recipe = table.get(*rid);
            caps.clear();
            caps.extend(raw_caps.iter().map(|&c| egraph.find(c)));
            let n = recipe.bound.len();
            join::search(
                egraph,
                &table.plans(*rid)[job.group],
                &caps,
                (batch, delta),
                Vec::new(),
                tys,
                |slots, types| {
                    let &deepest = slots
                        .iter()
                        .flatten()
                        .chain(&caps)
                        .max_by_key(|&&c| egraph[c].data.generation)
                        .unwrap();
                    let generation = egraph[deepest].data.generation + 1;
                    if generation > MAX_GENERATION {
                        deferred_cnt += 1;
                        index.wait(deepest, job);
                        return;
                    }
                    assert!(recipe.own_tys.iter().all(|&i| is_ground(&types[i])));
                    let mut vals = Vec::with_capacity(caps.len() + n);
                    vals.extend_from_slice(&caps);
                    for &val in &slots[..n] {
                        let Some(v) = val else { return };
                        vals.push(v);
                    }
                    total_matches += 1;
                    let key = (*rid, types.to_vec(), vals);
                    if self.memo.contains(&key) {
                        memo_hits += 1;
                        return;
                    }
                    // Probe before buffering. Even an entirely blocked join
                    // can produce a Cartesian product of substitutions.
                    if let Some(guard) = &recipe.guard {
                        let start = std::time::Instant::now();
                        let holds = index.check_guard(egraph, job, |reads| {
                            guard_holds(reads, guard, &key.2, &key.1)
                        });
                        guard_time += start.elapsed();
                        if !holds {
                            skipped += 1;
                            return;
                        }
                    }
                    self.memo.insert(key.clone());
                    if crate::verify::qp_trace::wants_instances(*rid) {
                        crate::verify::qp_trace::record_instance(
                            egraph,
                            *rid,
                            &key.2[recipe.n_caps..],
                            generation,
                        );
                    }
                    peak = peak.max(generation);
                    pending.push((job, key, generation));
                },
            );
        }
        note_phase(
            "forall-instantiate:match",
            match_start.elapsed() - guard_time,
        );
        note_phase("forall-instantiate:guard", guard_time);
        stats::bump(|s| {
            s.inst_deferred += deferred_cnt;
            s.inst_guard_skips += skipped;
            s.inst_matches += total_matches;
            s.inst_memo_hits += memo_hits;
            s.inst_generation_peak = s.inst_generation_peak.max(peak.into());
        });
        pending
    }
}

impl Applier<Symbolic, ConstFold> for ForallApplier {
    fn apply_matches(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        _matches: &[SearchMatches<Symbolic>],
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let table = self.table.read().expect("recipe table lock");
        let match_start = std::time::Instant::now();
        let pending = ForallIndex::with_batch(egraph, &table, |graph, index, batch| {
            self.instances(graph, &table, index, batch, match_start)
        });
        // The next pass picks up any nodes created while building instances.
        let build_start = std::time::Instant::now();
        let mut changed = Vec::new();
        for (trigger, (rid, tys, vals), generation) in pending {
            let eclass = egraph.find(trigger.quant);
            let recipe = table.get(rid);
            debug_assert_eq!(
                vals.len(),
                recipe.n_caps + recipe.bound.len(),
                "instance seed is captures ++ sigma"
            );
            let outer = std::mem::replace(&mut egraph.analysis.building, generation);
            let instance_vals = build_instance_vals_guarded(
                egraph,
                &recipe.insts,
                &vals,
                &mut changed,
                Some(eclass),
                &tys,
            );
            let res = resolve_val(egraph, &instance_vals, &recipe.res);
            let true_ = egraph.add(Symbolic::Lit(Literal::Bool(true)));
            let guard = egraph.add(Symbolic::Ite([eclass, res, true_]));
            egraph.analysis.building = outer;
            if egraph.union(guard, true_) {
                changed.push(egraph.find(guard));
            }
        }
        note_phase("forall-instantiate:build", build_start.elapsed());
        changed
    }

    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        _eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        rule_name: Symbol,
    ) -> Vec<Id> {
        self.apply_matches(egraph, &[], rule_name)
    }
}

/// Report one phase of the forall rule's apply as its own `verify --breakdown`
/// row (apply column). The phases are part of `forall-instantiate`'s apply time,
/// not in addition to it.
fn note_phase(name: &str, time: std::time::Duration) {
    super::timing::note_time(Symbol::from(name), 0.0, time.as_secs_f64());
}

/// The one rule that instantiates **every** `forall` in the program. Quantifiers
/// are e-nodes, so this replaces the old per-quantifier, per-trigger-group rule
/// minting entirely.
pub(crate) fn forall_rule(table: Arc<RwLock<RecipeTable>>) -> Rule {
    let searcher = ForallSearcher;
    let applier = ForallApplier {
        table,
        memo: Memo::new(),
    };
    timed(Rewrite::new("forall-instantiate", searcher, applier).expect("forall rule"))
}

/// The deepest instance generation built. A termination bound: a matching loop
/// (an instance that builds a new term its own trigger matches) has no fixpoint,
/// and there are finitely many instances of each generation, since every class
/// of generation `g` holds a node built by an instance of generation at most `g`
/// or by the other rules from such classes (which terminate on their own).
///
/// Sized above the depth proofs need: the deepest measured is 11 (a crate's
/// type-level arithmetic; a bound of 8 loses proofs there). Z3's defaults
/// instantiate eagerly up to cost 10 and at a final check up to 20. Below the
/// iteration limit, so a matching loop ends its run at a fixpoint.
pub(crate) const MAX_GENERATION: u32 = 16;

/// Whether `t` mentions no type parameter.
fn is_ground(t: &Type) -> bool {
    let mut g = crate::dhash::HashSet::default();
    t.collect_generics(&mut g);
    g.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Default)]
    struct Sigma {
        vals: Vec<Option<Id>>,
        tys: Vec<Type>,
        path: Vec<Id>,
    }

    fn match_term_anywhere(
        g: &Graph,
        term: &PreparedTerm,
        caps: &[Id],
        sigma: &Sigma,
    ) -> Vec<Sigma> {
        let mut out = Vec::new();
        let n = sigma.vals.len();
        join::search(
            g,
            &TriggerPlan::new(&[PreparedTrigger::any(term.clone())], n),
            caps,
            (&index::Batch::default(), None),
            sigma.vals.clone(),
            &sigma.tys,
            |slots, types| {
                out.push(Sigma {
                    vals: slots[..n].to_vec(),
                    tys: types.to_vec(),
                    path: slots[n..].iter().flatten().copied().collect(),
                });
            },
        );
        out
    }

    /// Rebuilding after many applications merge preserves one row per node.
    #[test]
    fn a_class_merged_mid_iteration_is_matched_once() {
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let f = FuncId(0);
        let n = 50;
        let apps: Vec<Id> = (0..n)
            .map(|i| {
                let x = g.add(Symbolic::Fresh(i));
                g.add(Symbolic::FuncApp(f, Box::new([]), Box::new([x])))
            })
            .collect();
        g.rebuild();
        for &app in &apps[1..] {
            g.union(apps[0], app);
        }
        let trigger = PreparedTerm::App {
            head: TermHead::Func {
                func: f,
                type_args: Box::new([]),
            },
            args: vec![PreparedTerm::Bound(0)],
        };
        let empty = Sigma {
            vals: vec![None],
            tys: vec![],
            path: vec![],
        };
        g.rebuild();
        let sigmas = match_term_anywhere(&g, &trigger, &[], &empty);
        assert_eq!(sigmas.len(), n as usize);
    }

    /// A collection trigger head names its kind through its operation (or, for
    /// a literal, its `CollKind`): a set trigger matches the set nodes only,
    /// never the sequence node of the same shape, and fixes the open element
    /// type from the node it matched.
    #[test]
    fn collection_trigger_matches_its_own_kind_only() {
        use crate::vmir::{CollKind, SeqOp, SetOp};
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let (s, x) = (g.add(Symbolic::Fresh(0)), g.add(Symbolic::Fresh(1)));
        let int = || Box::new(Type::Int);
        let ints = || -> Box<[Type]> { Box::new([Type::Int]) };
        let bools = || -> Box<[Type]> { Box::new([Type::Bool]) };
        g.add(Symbolic::Coll(
            ints(),
            SeqOp::Contains.into(),
            Box::new([s, x]),
        ));
        g.add(Symbolic::Coll(
            ints(),
            SetOp::Contains.into(),
            Box::new([s, x]),
        ));
        g.add(Symbolic::Coll(
            bools(),
            SetOp::Contains.into(),
            Box::new([s, x]),
        ));
        g.add(Symbolic::CollLit(CollKind::Seq, int(), x));
        g.rebuild();
        // The element type is still open: `Generic(0)` stands for itself.
        let open = Sigma {
            vals: vec![None, None],
            tys: vec![Type::Generic(0)],
            path: vec![],
        };

        let contains = PreparedTerm::App {
            head: TermHead::Coll(Box::new([Type::Generic(0)]), SetOp::Contains.into()),
            args: vec![PreparedTerm::Bound(0), PreparedTerm::Bound(1)],
        };
        let mut tys: Vec<Type> = match_term_anywhere(&g, &contains, &[], &open)
            .into_iter()
            .map(|m| m.tys[0].clone())
            .collect();
        tys.sort();
        let mut expected = vec![Type::Int, Type::Bool];
        expected.sort();
        assert_eq!(tys, expected, "one match per set node, at its element type");

        let set_lit = PreparedTerm::App {
            head: TermHead::CollLit(CollKind::Set, Type::Generic(0)),
            args: vec![PreparedTerm::Bound(0)],
        };
        assert!(
            match_term_anywhere(&g, &set_lit, &[], &open).is_empty(),
            "a set literal trigger must not match `Seq(x)`"
        );
    }

    /// `forall x :: {f(x)} f(g(x))` from `f(a)`: the instance at `x = g^k(a)` has
    /// generation `k + 1`, so the chain stops with `g^B(a)` built
    /// (`B = MAX_GENERATION`) and its instance deferred, at a fixpoint. The
    /// deferred instance is not remembered as done: once unions with
    /// generation-0 terms make the match shallow, it is built.
    #[test]
    fn deferred_instance_is_built_once_its_binding_becomes_shallow() {
        use crate::verify::quant::{QuantRecipe, RecipeTable};
        use crate::vmir::Val;
        let (f, g_) = (FuncId(0), FuncId(1));
        let app = |func, args| {
            AxiomInst::Val(AxiomPure::App {
                func,
                type_args: vec![],
                args,
            })
        };
        let (table, rid) = RecipeTable::of(QuantRecipe {
            n_caps: 0,
            bound: Box::new([Type::Int]),
            n_tys: 0,
            own_tys: vec![],
            groups: vec![vec![PreparedTrigger::any(PreparedTerm::App {
                head: TermHead::Func {
                    func: f,
                    type_args: Box::new([]),
                },
                args: vec![PreparedTerm::Bound(0)],
            })]],
            insts: vec![app(g_, vec![Val::Temp(0)]), app(f, vec![Val::Temp(1)])],
            res: Val::Literal(Literal::Bool(true)),
            guard: None,
        });
        let rules = [forall_rule(Arc::new(RwLock::new(table)))];
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let a = g.add(Symbolic::Fresh(0));
        g.add(Symbolic::FuncApp(f, Box::new([]), Box::new([a])));
        let q = g.add(Symbolic::Forall(rid, Box::new([]), Box::new([])));
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        g.union(q, t);
        g.rebuild();
        let run = |g| {
            let r = egg::Runner::default()
                .with_egraph(g)
                .with_iter_limit(10 * MAX_GENERATION as usize)
                .run(&rules);
            assert!(matches!(r.stop_reason, Some(egg::StopReason::Saturated)));
            r.egraph
        };
        let g_of = |g: &EGraph<Symbolic, ConstFold>, x| {
            g.lookup(Symbolic::FuncApp(g_, Box::new([]), Box::new([x])))
        };
        let mut g = run(g);
        let mut deep = a;
        for _ in 0..MAX_GENERATION {
            deep = g_of(&g, deep).expect("within the bound");
        }
        assert_eq!(g[deep].data.generation, MAX_GENERATION);
        assert!(g_of(&g, deep).is_none(), "one past the bound is deferred");
        // The program's own `f(b)`, with `b == g^B(a)`: congruence makes the
        // whole trigger match generation 0.
        let named = g.add(Symbolic::Fresh(1));
        g.add(Symbolic::FuncApp(f, Box::new([]), Box::new([named])));
        g.union(deep, named);
        g.rebuild();
        let g = run(g);
        assert!(g_of(&g, deep).is_some());
    }

    /// A recipe over `n` `Int` binders whose groups are `groups` (terms as
    /// `(func, binder args, must_be_true)`) and whose body builds `mark(x0)`,
    /// in a graph where the quantifier holds.
    fn true_trigger_rule(
        n: usize,
        groups: &[&[(FuncId, &[usize], bool)]],
        mark: FuncId,
    ) -> (Rewrite<Symbolic, ConstFold>, RecipeId) {
        let groups = groups
            .iter()
            .map(|g| {
                g.iter()
                    .map(|&(func, args, must_be_true)| PreparedTrigger {
                        term: PreparedTerm::App {
                            head: TermHead::Func {
                                func,
                                type_args: Box::new([]),
                            },
                            args: args.iter().map(|&i| PreparedTerm::Bound(i)).collect(),
                        },
                        must_be_true,
                    })
                    .collect()
            })
            .collect();
        let (table, rid) = marker_recipe(n, groups, mark);
        (forall_rule(Arc::new(RwLock::new(table))), rid)
    }

    fn marker_recipe(
        n: usize,
        groups: Vec<Vec<PreparedTrigger>>,
        mark: FuncId,
    ) -> (RecipeTable, RecipeId) {
        RecipeTable::of(crate::verify::quant::QuantRecipe {
            n_caps: 0,
            bound: vec![Type::Int; n].into(),
            n_tys: 0,
            own_tys: vec![],
            groups,
            insts: vec![AxiomInst::Val(AxiomPure::App {
                func: mark,
                type_args: vec![],
                args: vec![Val::Temp(0)],
            })],
            res: crate::vmir::TRUE,
            guard: None,
        })
    }

    fn saturate(
        g: EGraph<Symbolic, ConstFold>,
        rule: &Rewrite<Symbolic, ConstFold>,
    ) -> EGraph<Symbolic, ConstFold> {
        let r = egg::Runner::default()
            .with_egraph(g)
            .with_node_limit(usize::MAX)
            .with_iter_limit(20)
            .run(std::slice::from_ref(rule));
        assert!(matches!(r.stop_reason, Some(egg::StopReason::Saturated)));

        // At a fixpoint a fresh search must add neither nodes nor equalities.
        // Give the full search its own memo and keep its cost out of delta tests.
        let mut full = r.egraph.clone();
        full.analysis.forall_index = ForallIndex::default();
        full.analysis.pending.get_mut().triggers = TriggerChanges::default();
        let _scope = ScratchScope::resume(new_scope_id());
        let saved = stats::with_stats(std::mem::take);
        let matches = rule.search(&full);
        rule.apply(&mut full, &matches);
        full.rebuild();
        stats::with_stats(|stats| *stats = saved);
        assert_eq!(full.nodes().len(), r.egraph.nodes().len());
        assert_eq!(full.number_of_classes(), r.egraph.number_of_classes());
        r.egraph
    }

    fn holds(g: &mut EGraph<Symbolic, ConstFold>, rid: RecipeId) {
        let q = g.add(Symbolic::Forall(rid, Box::new([]), Box::new([])));
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        g.union(q, t);
        g.rebuild();
    }

    /// `forall x :: {true: p(x)} mark(x)` over `p(a)` unknown, `p(b)` false and
    /// `p(c)` true: only `c` is instantiated. Once `p(a)` becomes true, `a` is
    /// too (a match the true-trigger skipped is not remembered).
    #[test]
    fn true_trigger_matches_only_true_applications() {
        let (p, mark) = (FuncId(0), FuncId(1));
        let (rule, rid) = true_trigger_rule(1, &[&[(p, &[0], true)]], mark);
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let [a, b, c] = [0, 1, 2].map(|i| g.add(Symbolic::Fresh(i)));
        let [pa, pb, pc] =
            [a, b, c].map(|x| g.add(Symbolic::FuncApp(p, Box::new([]), Box::new([x]))));
        let f = g.add(Symbolic::Lit(Literal::Bool(false)));
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        g.union(pb, f);
        g.union(pc, t);
        holds(&mut g, rid);
        let marked = |g: &EGraph<Symbolic, ConstFold>, x| {
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_some()
        };
        let mut g = saturate(g, &rule);
        assert!(marked(&g, c), "a true application matches");
        assert!(!marked(&g, a), "an unknown application does not match");
        assert!(!marked(&g, b), "a false application does not match");

        g.union(pa, t);
        g.rebuild();
        let g = saturate(g, &rule);
        assert!(marked(&g, a), "matched once it is known true");
        assert!(!marked(&g, b));
    }

    /// The same quantifier with an ordinary trigger matches every application.
    #[test]
    fn ordinary_trigger_matches_every_application() {
        let (p, mark) = (FuncId(0), FuncId(1));
        let (rule, rid) = true_trigger_rule(1, &[&[(p, &[0], false)]], mark);
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let [a, b] = [0, 1].map(|i| g.add(Symbolic::Fresh(i)));
        let pb = g.add(Symbolic::FuncApp(p, Box::new([]), Box::new([b])));
        g.add(Symbolic::FuncApp(p, Box::new([]), Box::new([a])));
        let f = g.add(Symbolic::Lit(Literal::Bool(false)));
        g.union(pb, f);
        holds(&mut g, rid);
        let g = saturate(g, &rule);
        for x in [a, b] {
            assert!(
                g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                    .is_some()
            );
        }
    }

    /// In `{r(x, y), true: p(y)}`, only pairs with a known true `p(y)` qualify.
    #[test]
    fn true_trigger_in_a_multi_pattern() {
        let (r, p, mark) = (FuncId(0), FuncId(1), FuncId(2));
        let (rule, rid) = true_trigger_rule(2, &[&[(r, &[0, 1], false), (p, &[1], true)]], mark);
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let [x1, x2, y1, y2] = [0, 1, 2, 3].map(|i| g.add(Symbolic::Fresh(i)));
        g.add(Symbolic::FuncApp(r, Box::new([]), Box::new([x1, y1])));
        g.add(Symbolic::FuncApp(r, Box::new([]), Box::new([x2, y2])));
        let py1 = g.add(Symbolic::FuncApp(p, Box::new([]), Box::new([y1])));
        g.add(Symbolic::FuncApp(p, Box::new([]), Box::new([y2])));
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        g.union(py1, t);
        holds(&mut g, rid);
        // Only p(y1) contributes to the cost, even though true also holds
        // the quantifier and the literal itself.
        let head = TermHead::Func {
            func: p,
            type_args: Box::new([]),
        };
        assert_eq!(head.class_filter(&g, &[])(t).len(), 1);
        let g = saturate(g, &rule);
        let marked = |x| {
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_some()
        };
        assert!(marked(x1), "`r(x1, y1)` with `p(y1)` true");
        assert!(!marked(x2), "`p(y2)` is not known");
    }

    fn fn_term(func: FuncId, args: Vec<PreparedTerm>) -> PreparedTerm {
        PreparedTerm::App {
            head: TermHead::Func {
                func,
                type_args: Box::new([]),
            },
            args,
        }
    }

    fn app_node(g: &mut EGraph<Symbolic, ConstFold>, func: FuncId, args: &[Id]) -> Id {
        g.add(Symbolic::FuncApp(func, Box::new([]), args.into()))
    }

    #[test]
    fn congruent_applications_join_once() {
        let (f, h, mark) = (FuncId(0), FuncId(1), FuncId(2));
        for wait_for_truth in [false, true] {
            let (rule, rid) =
                true_trigger_rule(1, &[&[(f, &[0], wait_for_truth), (h, &[0], false)]], mark);
            let mut g = Graph::default();
            let keys = [0, 1, 2].map(|i| g.add(Symbolic::Fresh(i)));
            for x in keys {
                app_node(&mut g, f, &[x]);
                // To isolate retries, keep h unchanged when f wakes.
                if !wait_for_truth || x == keys[0] {
                    app_node(&mut g, h, &[x]);
                }
            }
            holds(&mut g, rid);
            if wait_for_truth {
                // Subscribe to truth changes before the applications coalesce.
                g = saturate(g, &rule);
                let fx = app_node(&mut g, f, &[keys[0]]);
                let truth = g.add(Symbolic::Lit(Literal::Bool(true)));
                g.union(fx, truth);
            }
            for x in &keys[1..] {
                g.union(keys[0], *x);
            }
            g.rebuild();
            let before = stats::with_stats(|s| s.inst_matches);
            let matches = rule.search(&g);
            rule.apply(&mut g, &matches);
            assert_eq!(stats::with_stats(|s| s.inst_matches) - before, 1);
        }
    }

    /// When many map agreements share a batch of new reads, starting
    /// each join at the changed map would repeat that batch per agreement.
    #[test]
    fn direct_and_nested_captures_restrict_map_reads() {
        let mut g = Graph::default();
        let [a, b] = [0, 1].map(|i| g.add(Symbolic::Fresh(i)));
        let lookup = FuncId(0);
        for i in 2..10 {
            let x = g.add(Symbolic::Fresh(i));
            app_node(&mut g, lookup, &[b, x]);
            if i == 2 {
                app_node(&mut g, lookup, &[a, x]);
            }
        }
        let c = g.add(Symbolic::Fresh(10));
        let alias = app_node(&mut g, FuncId(1), &[c]);
        g.union(a, alias);
        g.rebuild();
        let reads = |map| {
            let term = fn_term(lookup, vec![map, PreparedTerm::Bound(0)]);
            let empty = Sigma {
                vals: vec![None],
                ..Default::default()
            };
            match_term_anywhere(&g, &term, &[g.find(a), b, c], &empty).len()
        };
        use PreparedTerm::Capture;
        assert_eq!(reads(fn_term(FuncId(1), vec![Capture(1)])), 0);
        assert_eq!(reads(fn_term(FuncId(1), vec![Capture(2)])), 1);
        assert_eq!(reads(Capture(0)), 1);
        assert_eq!(reads(Capture(1)), 8);
    }

    /// A fixed second argument rules out the popular default result.
    #[test]
    fn nested_search_respects_bound_and_captured_arguments() {
        let (f, h) = (FuncId(0), FuncId(1));
        let mut g = Graph::default();
        let [key, other, default] = [5001, 5002, 5003].map(|i| g.add(Symbolic::Fresh(i)));
        let mut add = |i| {
            let x = g.add(Symbolic::Fresh(i));
            let hx = app_node(&mut g, h, &[x, key]);
            // The wrong key leads to a popular default. Following it would
            // make the matcher abandon the short path through h(x, key).
            let wrong = app_node(&mut g, h, &[x, other]);
            g.union(default, wrong);
            app_node(&mut g, FuncId(2), &[default, x]);
            (x, app_node(&mut g, f, &[hx]))
        };
        let (target, expected) = add(0);
        let others: Vec<_> = (1..=5_000).map(|i| add(i).1).collect();
        g.rebuild();
        // Each of the distinct f(h(x)) applications now has the same result.
        for id in others {
            g.union(expected, id);
        }
        g.rebuild();
        use PreparedTerm::{Bound, Capture};
        for k in [Bound(1), Capture(0)] {
            let term = fn_term(f, vec![fn_term(h, vec![Bound(0), k])]);
            let s = Sigma {
                vals: vec![Some(target), Some(key)],
                ..Default::default()
            };
            let matches = match_term_anywhere(&g, &term, &[key], &s);
            assert_eq!(matches.len(), 1);
            assert!(matches[0].path.contains(&g.find(expected)));
        }
    }

    /// Nested trigger `f(h(x))`: merging `y` with `h(a)` after initial saturation
    /// must fire whether we inspect the surviving or the absorbed class.
    #[test]
    fn incremental_nested_trigger_merges_from_either_side() {
        let (f, h, mark) = (FuncId(0), FuncId(1), FuncId(2));
        for (flip, pad) in [(false, false), (true, false), (false, true), (true, true)] {
            let term = fn_term(f, vec![fn_term(h, vec![PreparedTerm::Bound(0)])]);
            let (table, rid) = marker_recipe(1, vec![vec![PreparedTrigger::any(term)]], mark);
            let rule = forall_rule(Arc::new(RwLock::new(table)));
            let mut g = EGraph::<Symbolic, ConstFold>::default();
            let a = g.add(Symbolic::Fresh(0));
            let y = g.add(Symbolic::Fresh(1));
            let ha = app_node(&mut g, h, &[a]);
            app_node(&mut g, f, &[y]);
            // Give one side extra parents to force both small-to-large directions.
            let extra = if flip { ha } else { y };
            for i in 10..15 {
                app_node(&mut g, FuncId(i), &[extra]);
            }
            // More nodes on the side with fewer parents make the surviving
            // class cheaper to inspect without changing which class egg keeps.
            if pad {
                for i in 20..30 {
                    let alias = g.add(Symbolic::Fresh(i));
                    g.union(if flip { y } else { ha }, alias);
                }
            }
            holds(&mut g, rid);
            let mut g = saturate(g, &rule);
            assert!(
                g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                    .is_none()
            );

            g.union(y, ha);
            g.rebuild();
            let g = saturate(g, &rule);
            assert!(
                g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                    .is_some(),
                "nested trigger must fire (flip={flip})"
            );
        }
    }

    /// Merging the arguments of f(a) and h(b) enables the join on x.
    #[test]
    fn incremental_multi_trigger_merges_shared_binder() {
        let (f, h, mark) = (FuncId(0), FuncId(1), FuncId(2));
        let (rule, rid) = true_trigger_rule(1, &[&[(f, &[0], false), (h, &[0], false)]], mark);
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let a = g.add(Symbolic::Fresh(0));
        let b = g.add(Symbolic::Fresh(1));
        app_node(&mut g, f, &[a]);
        app_node(&mut g, h, &[b]);
        holds(&mut g, rid);
        let mut g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                .is_none()
        );

        g.union(a, b);
        g.rebuild();
        let g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                .is_some()
        );
    }

    /// Capture and literal triggers wake when the captured class or literal merges
    /// after initial saturation.
    #[test]
    fn incremental_capture_and_literal_trigger_merges() {
        use crate::verify::quant::{QuantRecipe, RecipeTable};
        use num::BigInt;
        let (f, mark) = (FuncId(0), FuncId(1));
        let zero = Literal::Int(BigInt::from(0));
        let (table, rid) = RecipeTable::of(QuantRecipe {
            n_caps: 1,
            bound: Box::new([Type::Int]),
            n_tys: 0,
            own_tys: vec![],
            groups: vec![vec![PreparedTrigger::any(fn_term(
                f,
                vec![
                    PreparedTerm::Capture(0),
                    PreparedTerm::Lit(zero.clone()),
                    PreparedTerm::Bound(0),
                ],
            ))]],
            insts: vec![AxiomInst::Val(AxiomPure::App {
                func: mark,
                type_args: vec![],
                args: vec![Val::Temp(1)],
            })],
            res: Val::Literal(Literal::Bool(true)),
            guard: None,
        });
        let rule = forall_rule(Arc::new(RwLock::new(table)));
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let cap = g.add(Symbolic::Fresh(0));
        let other_cap = g.add(Symbolic::Fresh(1));
        let k = g.add(Symbolic::Fresh(2));
        let x = g.add(Symbolic::Fresh(3));
        app_node(&mut g, f, &[other_cap, k, x]);
        let q = g.add(Symbolic::Forall(rid, Box::new([]), Box::new([cap])));
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        g.union(q, t);
        g.rebuild();
        let mut g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_none()
        );

        g.union(cap, other_cap);
        g.rebuild();
        let mut g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_none()
        );

        let z = g.add(Symbolic::Lit(zero));
        g.union(k, z);
        g.rebuild();
        let g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_some()
        );
    }

    /// A guard that fails because its predicate node does not yet exist wakes
    /// once that node is created and merged with `true`.
    #[test]
    fn incremental_guard_wakes_on_create_and_union() {
        use crate::verify::quant::{Guard, QuantRecipe, RecipeTable};
        let (f, p, mark) = (FuncId(0), FuncId(1), FuncId(2));
        let (table, rid) = RecipeTable::of(QuantRecipe {
            n_caps: 0,
            bound: Box::new([Type::Int]),
            n_tys: 0,
            own_tys: vec![],
            groups: vec![vec![PreparedTrigger::any(fn_term(
                f,
                vec![PreparedTerm::Bound(0)],
            ))]],
            insts: vec![AxiomInst::Val(AxiomPure::App {
                func: mark,
                type_args: vec![],
                args: vec![Val::Temp(0)],
            })],
            res: Val::Literal(Literal::Bool(true)),
            guard: Some(Guard {
                insts: vec![AxiomInst::Val(AxiomPure::App {
                    func: p,
                    type_args: vec![],
                    args: vec![Val::Temp(0)],
                })],
                conds: vec![Val::Temp(1)],
            }),
        });
        let rule = forall_rule(Arc::new(RwLock::new(table)));
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let a = g.add(Symbolic::Fresh(0));
        app_node(&mut g, f, &[a]);
        holds(&mut g, rid);
        let mut g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                .is_none()
        );

        let pa = app_node(&mut g, p, &[a]);
        g.rebuild();
        let mut g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                .is_none()
        );

        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        g.union(pa, t);
        g.rebuild();
        let g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([a])))
                .is_some()
        );
    }

    /// After saturation, adding f(target) yields just the new binding.
    #[test]
    fn incremental_delta_matches_only_the_new_application() {
        let (f, mark) = (FuncId(0), FuncId(1));
        let (rule, rid) = true_trigger_rule(1, &[&[(f, &[0], false)]], mark);
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        for i in 0..5_000u32 {
            let x = g.add(Symbolic::Fresh(i));
            app_node(&mut g, f, &[x]);
        }
        holds(&mut g, rid);
        let mut g = saturate(g, &rule);

        let before = stats::with_stats(|s| s.inst_matches);
        let target = g.add(Symbolic::Fresh(99_999));
        app_node(&mut g, f, &[target]);
        g.rebuild();
        let g = saturate(g, &rule);
        let delta_matches = stats::with_stats(|s| s.inst_matches) - before;

        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([target])))
                .is_some()
        );
        assert_eq!(
            delta_matches, 1,
            "must match only the 1 new node, not all 5,001"
        );
    }

    #[test]
    fn work_starts_at_the_first_quantifier_and_includes_older_inputs() {
        let (f, mark) = (FuncId(0), FuncId(1));
        let (rule, rid) = true_trigger_rule(1, &[&[(f, &[0], false)]], mark);
        let mut g = Graph::default();
        let x = g.add(Symbolic::Fresh(0));
        app_node(&mut g, f, &[x]);
        assert!(rule.search(&g).is_empty());
        g.rebuild();
        assert!(rule.search(&g).is_empty());
        holds(&mut g, rid);
        let g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_some()
        );
    }

    #[test]
    fn converging_nested_results_preserve_all_private_bindings() {
        use PreparedTerm::Bound;
        let [h, mid, f] = [0, 1, 2].map(FuncId);
        let mut g = Graph::default();
        let [d, x, y, a, b] = [0, 1, 2, 3, 4].map(|i| g.add(Symbolic::Fresh(i)));
        for v in [x, y] {
            let hv = app_node(&mut g, h, &[v]);
            let m = app_node(&mut g, mid, &[hv]);
            g.union(m, d);
        }
        for v in [a, b] {
            app_node(&mut g, f, &[d, v]);
        }
        g.rebuild();
        let inner = fn_term(mid, vec![fn_term(h, vec![Bound(0)])]);
        let term = fn_term(f, vec![inner, Bound(1)]);
        let mut pairs: Vec<_> = match_term_anywhere(
            &g,
            &term,
            &[],
            &Sigma {
                vals: vec![None; 2],
                ..Default::default()
            },
        )
        .into_iter()
        .map(|s| (s.vals[0].unwrap(), s.vals[1].unwrap()))
        .collect();
        pairs.sort();
        assert_eq!(pairs, [(x, a), (x, b), (y, a), (y, b)]);
    }

    // The runner searches all rules before applying them. An earlier applier
    // can add an application after search and before the next rebuild.
    #[test]
    fn trigger_added_between_search_and_apply() {
        let (f, mark) = (FuncId(0), FuncId(1));
        let (rule, rid) = true_trigger_rule(1, &[&[(f, &[0], false)]], mark);
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let x = g.add(Symbolic::Fresh(0));
        holds(&mut g, rid);
        let matches = rule.search(&g);
        app_node(&mut g, f, &[x]);
        rule.apply(&mut g, &matches);
        g.rebuild();
        let g = saturate(g, &rule);
        assert!(
            g.lookup(Symbolic::FuncApp(mark, Box::new([]), Box::new([x])))
                .is_some()
        );
    }

    /// Merging h(x) into a completes f(g(h(x)), y) at one root. Other
    /// f applications use k(a), put g(a) in the wrong slot, or avoid a.
    fn merge_case(n: u32, paths: usize, noise: &str) -> (Graph, RecipeTable, Id) {
        use PreparedTerm::Bound;
        let [f, g, k] = [0, 1, 2].map(FuncId);
        let groups = (0..paths)
            .map(|i| {
                let inner = fn_term(g, vec![fn_term(H, vec![Bound(0)])]);
                let root = if i == 0 { f } else { FuncId(5 + i) };
                vec![PreparedTrigger::any(fn_term(root, vec![inner, Bound(1)]))]
            })
            .collect();
        let (table, rid) = marker_recipe(2, groups, MARK);
        let mut graph = Graph::default();
        let [a, b] = [n, n + 1].map(|i| graph.add(Symbolic::Fresh(i)));
        let ga = app_node(&mut graph, g, &[a]);
        let ka = app_node(&mut graph, k, &[a]);
        app_node(&mut graph, f, &[ga, b]);
        for i in 0..n {
            let v = graph.add(Symbolic::Fresh(i));
            let args = match noise {
                "operator" => [ka, v],
                "position" => [v, ga],
                _ => [b, v],
            };
            app_node(&mut graph, f, &args);
        }
        holds(&mut graph, rid);
        (graph, table, a)
    }

    const H: FuncId = FuncId(3);
    const MARK: FuncId = FuncId(4);

    #[test]
    fn nested_positions_can_differ_between_groups() {
        use PreparedTerm::Bound;
        let f = FuncId(0);
        let inner = fn_term(H, vec![Bound(1)]);
        let groups = [vec![inner.clone(), Bound(0)], vec![Bound(0), inner]]
            .map(|args| vec![PreparedTrigger::any(fn_term(f, args))]);
        let (table, rid) = marker_recipe(2, groups.into(), MARK);
        let rule = forall_rule(Arc::new(RwLock::new(table)));
        let mut g = Graph::default();
        let [a, x, y, z] = [0, 1, 2, 3].map(|i| g.add(Symbolic::Fresh(i)));
        let hz = app_node(&mut g, H, &[z]);
        app_node(&mut g, f, &[a, x]);
        app_node(&mut g, f, &[y, a]);
        holds(&mut g, rid);
        let mut g = saturate(g, &rule);
        g.union(a, hz);
        let g = saturate(g, &rule);
        for v in [x, y] {
            assert!(
                g.lookup(Symbolic::FuncApp(MARK, Box::new([]), Box::new([v])))
                    .is_some()
            );
        }
    }

    #[test]
    fn nested_merge_only_schedules_reachable_roots() {
        for noise in ["operator", "position"] {
            let (mut graph, table, a) = merge_case(8, 2, noise);
            let x = graph.add(Symbolic::Fresh(10));
            let hx = app_node(&mut graph, H, &[x]);
            ForallIndex::with_batch::<()>(&mut graph, &table, |_, _, _| vec![]);
            graph.union(a, hx);
            ForallIndex::with_batch::<()>(&mut graph, &table, |_, _, batch| {
                assert_eq!(batch.groups.len(), 1);
                assert_eq!(
                    batch.deltas.values().map(index::Delta::len).sum::<usize>(),
                    1
                );
                vec![]
            });
        }
    }

    #[test]
    #[ignore = "perf benchmark; run in release mode with --ignored --nocapture"]
    fn nested_merge_paths() {
        for (n, paths) in [(1_000, 1), (10_000, 1), (100_000, 1), (10_000, 256)] {
            for noise in ["control", "operator", "position"] {
                let (mut graph, table, a) = merge_case(n, paths, noise);
                let rule = forall_rule(Arc::new(RwLock::new(table)));
                let mut samples = [0; 11];
                for (i, sample) in samples.iter_mut().enumerate() {
                    let x = graph.add(Symbolic::Fresh(n + 2 + i as u32));
                    let hx = app_node(&mut graph, H, &[x]);
                    graph.rebuild();
                    let initial = rule.search(&graph);
                    rule.apply(&mut graph, &initial);
                    graph.union(a, hx);
                    graph.rebuild();
                    let start = std::time::Instant::now();
                    let matches = rule.search(&graph);
                    rule.apply(&mut graph, &matches);
                    *sample = start.elapsed().as_nanos();
                    graph.rebuild();
                    assert!(
                        graph
                            .lookup(Symbolic::FuncApp(MARK, Box::new([]), Box::new([x])))
                            .is_some()
                    );
                }
                samples.sort_unstable();
                eprintln!(
                    "MERGE {noise} {n} paths={paths} median_ns={}",
                    samples[samples.len() / 2]
                );
            }
        }
    }
}
