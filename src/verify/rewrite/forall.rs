//! Pure `forall` quantifiers: trigger matching against a prepared term and the
//! rule that instantiates a quantifier body.
//!
//! Builds its instances through `super::recipe`; nothing here flows back the
//! other way.

use std::sync::{Arc, RwLock};

use egg::{
    Applier, EGraph, Id, Language, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var,
};

use crate::verify::analysis::{Building, ConstFold, Data};
use crate::verify::lang::{Discriminant, FuncId, RecipeId, Symbolic};
use crate::verify::provenance::ProvId;
use crate::verify::quant::{Guard, RecipeTable};
use crate::verify::stats;
use crate::vmir::{BinOp, CollKind, CollOp, Literal, Type, Val};

use super::*;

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
    /// The `classes_by_op` bucket holding this head's applications.
    fn discriminant(&self) -> Discriminant {
        match self {
            TermHead::Func { func, .. } => Discriminant::FuncApp(*func),
            TermHead::Coll(_, op) => Discriminant::Coll(*op),
            TermHead::CollLit(kind, _) => Discriminant::CollLit(*kind),
        }
    }

    /// When `node` is an application of this head: the head's pattern types, the
    /// node's types (to be matched by [`match_types`], which binds a generic
    /// quantifier's open type parameters), and the node's children.
    fn children_of<'s, 'a>(
        &'s self,
        node: &'a Symbolic,
    ) -> Option<(&'s [Type], &'a [Type], &'a [Id])> {
        match (self, node) {
            (TermHead::Func { func, type_args }, Symbolic::FuncApp(f, tys, children))
                if f == func =>
            {
                Some((type_args, tys, children))
            }
            (TermHead::Coll(pat, op), Symbolic::Coll(tys, o, children)) if o == op => {
                Some((pat, tys, children))
            }
            (TermHead::CollLit(kind, elem_ty), Symbolic::CollLit(k, e, elem)) if k == kind => {
                Some((
                    std::slice::from_ref(elem_ty),
                    std::slice::from_ref(&**e),
                    std::slice::from_ref(elem),
                ))
            }
            _ => None,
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

/// Match `term` against e-class `class` under the forall node's capture children,
/// calling `out` with every consistent extension of `sigma` in turn (an e-class
/// may hold several nodes matching the pattern's head, each binding σ
/// differently). `sigma` is extended in place and restored before this returns,
/// so a partial match allocates nothing. An application also fixes the generic
/// quantifier's open type parameters its type arguments mention. Each extension
/// is at least as deep as every class it matched (see [`Sigma::generation`]),
/// and records the provenance of every class it matched other than a capture
/// (see [`Sigma::provenance`]). A class `repeat` refuses is not matched at all.
fn match_term(
    egraph: &EGraph<Symbolic, ConstFold>,
    term: &PreparedTerm,
    class: Id,
    caps: &[Id],
    repeat: &RepeatGuard,
    sigma: &mut Sigma,
    out: &mut dyn FnMut(&mut Sigma),
) {
    let class = egraph.find(class);
    let data = &egraph[class].data;
    // A capture is the enclosing instance's, not this match's: an inner
    // quantifier's instances do not inherit the outer one's provenance.
    let recorded = !matches!(term, PreparedTerm::Capture(_))
        && !data.provenance.is_empty()
        && !sigma.provenance.contains(&data.provenance);
    if recorded {
        if !repeat.admits(egraph, data.provenance) {
            return;
        }
        sigma.provenance.push(data.provenance);
    }
    let outer_generation = sigma.generation;
    sigma.generation = outer_generation.max(data.generation);
    match term {
        PreparedTerm::Bound(i) => match sigma.vals[*i] {
            // A repeated binder must land on the same e-class.
            Some(prev) if egraph.find(prev) != class => {}
            Some(_) => out(sigma),
            None => {
                sigma.vals[*i] = Some(class);
                out(sigma);
                sigma.vals[*i] = None;
            }
        },
        PreparedTerm::Capture(c) if egraph.find(caps[*c]) != class => {}
        PreparedTerm::Lit(lit)
            if !egraph[class]
                .nodes
                .iter()
                .any(|n| matches!(n, Symbolic::Lit(l) if l == lit)) => {}
        PreparedTerm::Capture(_) | PreparedTerm::Lit(_) | PreparedTerm::Wild => out(sigma),
        PreparedTerm::App { head, args } => {
            for node in &egraph[class].nodes {
                let Some((pats, tys, children)) = head.children_of(node) else {
                    continue;
                };
                if children.len() != args.len() {
                    continue;
                }
                let Some(tys) = match_types(pats, tys, &sigma.tys) else {
                    continue;
                };
                let outer_tys = std::mem::replace(&mut sigma.tys, tys);
                match_args(egraph, args, children, caps, repeat, sigma, out);
                sigma.tys = outer_tys;
            }
        }
    }
    sigma.generation = outer_generation;
    if recorded {
        sigma.provenance.pop();
    }
}

/// Thread σ left to right across an application's arguments, branching on every
/// consistent way each of them matches.
fn match_args(
    egraph: &EGraph<Symbolic, ConstFold>,
    args: &[PreparedTerm],
    children: &[Id],
    caps: &[Id],
    repeat: &RepeatGuard,
    sigma: &mut Sigma,
    out: &mut dyn FnMut(&mut Sigma),
) {
    let Some((arg, rest)) = args.split_first() else {
        return out(sigma);
    };
    match_term(egraph, arg, children[0], caps, repeat, sigma, &mut |s| {
        match_args(egraph, rest, &children[1..], caps, repeat, s, out)
    });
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
    let mut bound: Vec<Option<Type>> = vec![None; tys.len()];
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

/// The `classes_by_op` buckets read while one forall application collects its
/// matches, each as a set of canonical classes, so that a candidate class can be
/// tested for membership. Valid only while the e-graph is unchanged: the applier
/// collects every match before it builds any instance.
#[derive(Default)]
pub(super) struct Buckets(crate::dhash::HashMap<Discriminant, HashSet<Id>>);

impl Buckets {
    fn get(&mut self, egraph: &EGraph<Symbolic, ConstFold>, op: &Discriminant) -> &HashSet<Id> {
        self.0.entry(op.clone()).or_insert_with(|| {
            egraph
                .classes_for_op(op)
                .map(|classes| classes.map(|c| egraph.find(c)).collect())
                .unwrap_or_default()
        })
    }
}

/// Every σ that matches `term` somewhere in the e-graph, extending `sigma`.
#[cfg(test)]
fn match_term_anywhere(
    egraph: &EGraph<Symbolic, ConstFold>,
    term: &PreparedTerm,
    caps: &[Id],
    sigma: &Sigma,
) -> Vec<Sigma> {
    let repeat = RepeatGuard::new(RecipeId(usize::MAX), NO_REPEAT_LIMIT);
    match_term_indexed(egraph, term, caps, &repeat, sigma, &mut Buckets::default())
}

/// [`match_term_anywhere`], reading the op index through `buckets`.
///
/// The candidates are the classes holding an application of the term's root
/// head: its op bucket, or, when [`candidates`] finds fewer, only the classes an
/// application with the already-fixed arguments can lie in. Only bucket members
/// are matched either way, so the matches are exactly the bucket scan's.
fn match_term_indexed(
    egraph: &EGraph<Symbolic, ConstFold>,
    term: &PreparedTerm,
    caps: &[Id],
    repeat: &RepeatGuard,
    sigma: &Sigma,
    buckets: &mut Buckets,
) -> Vec<Sigma> {
    let mut out = Vec::new();
    // Only an `App` can be a top-level trigger term (typecheck-enforced).
    let PreparedTerm::App { head, .. } = term else {
        return out;
    };
    let op = head.discriminant();
    let bucket = buckets.get(egraph, &op);
    if bucket.is_empty() {
        return out;
    }
    let mut sigma = sigma.clone();
    let mut seen = HashSet::default();
    let mut visit = |class: Id, sigma: &mut Sigma| {
        if seen.insert(class) {
            match_term(egraph, term, class, caps, repeat, sigma, &mut |s| {
                out.push(s.clone())
            });
        }
    };
    match candidates(egraph, term, caps, &sigma, bucket.len()) {
        Some(classes) => {
            for class in classes {
                if bucket.contains(&class) {
                    visit(class, &mut sigma);
                }
            }
        }
        None => {
            for class in egraph.classes_for_op(&op).into_iter().flatten() {
                visit(egraph.find(class), &mut sigma);
            }
        }
    }
    out
}

/// The canonical classes every match of the application `term` under `sigma`
/// lies in (a superset: [`match_term`] still checks each), found by walking up
/// from an argument whose class is already known; `None` when no argument is,
/// or when the walk would read `limit` parent entries or more (a scan of `limit`
/// classes is then no dearer).
///
/// An argument's classes are known when it is a capture or a binder `sigma`
/// binds (one class), or an application whose own candidates are known
/// (recursively: `n.left.is_marked`, lowered to
/// `loc_is_marked(lookup(map, loc_left(n)))`, walks up from `n`). Every
/// application whose child at a position lies in class `x` is on `x`'s parent
/// list (`add` pushes it and `union` concatenates the absorbed class's list); a
/// parent entry names the node as added, whose children `find` canonicalizes.
/// Of those parents, only the ones of the term's head that also agree with every
/// other capture and bound binder among the arguments are kept.
fn candidates(
    egraph: &EGraph<Symbolic, ConstFold>,
    term: &PreparedTerm,
    caps: &[Id],
    sigma: &Sigma,
    limit: usize,
) -> Option<Vec<Id>> {
    let PreparedTerm::App { head, args } = term else {
        return None;
    };
    let fixed_at = |arg: &PreparedTerm| match arg {
        PreparedTerm::Capture(c) => Some(egraph.find(caps[*c])),
        PreparedTerm::Bound(i) => sigma.vals[*i].map(|v| egraph.find(v)),
        _ => None,
    };
    let parents = |x: Id| egraph[x].parents().len();
    // The argument whose known classes have the fewest parents in total: a
    // fixed leaf, or a nested application. A captured map, for one, can have
    // far more parents than the location read from it.
    let mut best: Option<(usize, Vec<Id>, usize)> = None;
    for (pos, arg) in args.iter().enumerate() {
        let seeds = match fixed_at(arg) {
            Some(x) => vec![x],
            None => match candidates(egraph, arg, caps, sigma, limit) {
                Some(seeds) => seeds,
                None => continue,
            },
        };
        let cost = seeds.iter().map(|&x| parents(x)).sum::<usize>();
        if best.as_ref().is_none_or(|b| cost < b.2) {
            best = Some((pos, seeds, cost));
        }
    }
    let (pos, seeds, cost) = best?;
    if cost >= limit {
        return None;
    }
    let mut out = Vec::new();
    let mut seen = HashSet::default();
    for &x in &seeds {
        for p in egraph[x].parents() {
            let Some((_, _, children)) = head.children_of(egraph.id_to_node(p)) else {
                continue;
            };
            if children.len() != args.len() || egraph.find(children[pos]) != x {
                continue;
            }
            let agrees = args
                .iter()
                .zip(children.iter())
                .all(|(arg, &child)| fixed_at(arg).is_none_or(|y| egraph.find(child) == y));
            let class = egraph.find(p);
            if agrees && seen.insert(class) {
                out.push(class);
            }
        }
    }
    Some(out)
}

/// Searcher for the **single** quantifier-instantiation rule: every e-class
/// holding a `Forall` node, found through `classes_for_op` (one bucket per
/// recipe — indexed, no whole-graph scan). Quantifiers are *data*, not rules, so
/// a `forall` materialized mid-run is picked up on the next iteration; egg
/// forbids injecting rules mid-`Runner`.
pub(super) struct ForallSearcher;

impl Searcher<Symbolic, ConstFold> for ForallSearcher {
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        // Every quantifier shares one `classes_by_op` bucket, so the scan is
        // proportional to the `forall`s *present in this graph* — not to the
        // recipes the program happens to contain.
        let Some(classes) = egraph.classes_for_op(&Discriminant::Forall) else {
            return Vec::new();
        };
        classes
            .take(limit)
            .map(|eclass| SearchMatches {
                eclass,
                // One empty subst: the applier reads the node itself (recipe
                // + captures), which an egg `Subst` cannot carry.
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
            .any(|n| matches!(n, Symbolic::Forall(..)))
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

/// Applier: for the matched forall e-class, take each `Forall(recipe, caps)` node
/// in it and pair it with every σ under which one of its recipe's trigger groups
/// matches the graph. Instantiate the body at `caps ++ σ` and add the **guarded**
/// clause `Ite(forall, res[caps, σ], true) == true`: the instance is released only
/// once that forall e-class merges `true` (existing `ite-true` rule), so
/// instantiating is sound regardless of the quantifier's truth.
///
/// A generic quantifier (non-empty type payload) is instantiated at the types
/// its payload and the matched trigger terms fix: its body is built with them
/// substituted in, so every node it adds is ground (or, for a nested quantifier,
/// carries the fixed types in its own payload).
///
/// Memoized per `(recipe, types, caps ++ σ)` (canonicalized at insert) — a
/// saturation-cost guard only, since instances are idempotent.
///
/// An instance's generation is one more than the deepest class its trigger
/// matched (captures included); one deeper than [`MAX_GENERATION`] is deferred:
/// not built and not memoized, so it is built once a union makes a matched class
/// shallower.
///
/// Likewise an instance of a quantifier whose match reads a class that
/// quantifier already built `repeat_limit` levels of (its
/// [provenance](crate::verify::provenance) counts it that often): it would only
/// continue a matching loop through the quantifier. The match is cut where it
/// reads that class, and nothing is memoized, so a union that lowers the count
/// lets it be built.
///
/// The table is interned into as bodies are walked, so this holds it behind the
/// shared lock rather than a snapshot. Only reads happen here: a nested recipe is
/// interned innermost-first with its encloser, on the eval walk, never from inside
/// a rule.
pub(super) struct ForallApplier {
    pub(super) table: Arc<RwLock<RecipeTable>>,
    pub(super) memo: Arc<Memo<(RecipeId, Vec<Type>, Vec<Id>)>>,
    /// How many instances of one quantifier a chain of instances may hold (see
    /// [`repeat_limit`]).
    pub(super) repeat_limit: u32,
}

/// One body step evaluated against the e-graph **without adding to it**: the
/// e-class that already holds it, if any, and the value it folds to.
struct Probe {
    class: Option<Id>,
    value: Data,
}

impl Probe {
    fn of_class(egraph: &EGraph<Symbolic, ConstFold>, class: Id) -> Self {
        Probe {
            class: Some(egraph.find(class)),
            value: egraph[class].data.value.clone(),
        }
    }

    fn of_lit(egraph: &EGraph<Symbolic, ConstFold>, lit: &Literal) -> Self {
        Probe {
            class: egraph.lookup(Symbolic::Lit(lit.clone())),
            value: Data::Known(lit.clone()),
        }
    }

    /// The probe of `node`, whose child `i` is `ops[i]`: the existing class when
    /// every child has one and the graph already holds the node, else just the
    /// folded value (so `5 > 0` is true at σ = 5 even though the comparison
    /// has never been built).
    fn of_node(egraph: &EGraph<Symbolic, ConstFold>, node: Symbolic, ops: &[&Probe]) -> Self {
        // `x == x` holds and `x < x` fails whether or not the comparison was
        // ever built.
        if let Symbolic::Binary(op @ (BinOp::Eq | BinOp::LtI | BinOp::LtR), _) = node
            && let [Probe { class: Some(l), .. }, Probe { class: Some(r), .. }] = ops
            && l == r
        {
            return Probe::of_lit(egraph, &Literal::Bool(op == BinOp::Eq));
        }
        let real: Option<Vec<Id>> = ops.iter().map(|p| p.class).collect();
        let class = real
            .and_then(|real| egraph.lookup(node.clone().map_children(|i| real[usize::from(i)])));
        match class {
            // The class's own value also reflects the unions it took part in
            // (a guard assumed elsewhere is merged with `true`).
            Some(class) if !matches!(egraph[class].data.value, Data::Unknown) => {
                Probe::of_class(egraph, class)
            }
            class => Probe {
                class: class.map(|c| egraph.find(c)),
                value: egraph
                    .analysis
                    .fold_value(&node, |i: &Id| &ops[usize::from(*i)].value),
            },
        }
    }
}

/// Whether every conjunct of `guard` is already `true` at the seed `vals`
/// (captures ++ σ) and the types `tys` the match fixed. Evaluates the guard's
/// steps with lookups only: a step is known when the graph already holds it or
/// when it constant-folds from known operands, and a conjunct holds when it is
/// known to be `true`.
fn guard_holds(
    egraph: &EGraph<Symbolic, ConstFold>,
    guard: &Guard,
    vals: &[Id],
    tys: &[Type],
) -> bool {
    let mut probes: Vec<Probe> = vals.iter().map(|&c| Probe::of_class(egraph, c)).collect();
    for inst in &guard.insts {
        let Some((node, args)) = probe_shape(inst, tys) else {
            continue;
        };
        // A literal operand gets a probe of its own; a temp reads its slot.
        let lits: Vec<Probe> = args
            .iter()
            .filter_map(|v| match v {
                Val::Literal(l) => Some(Probe::of_lit(egraph, l)),
                Val::Temp(_) => None,
            })
            .collect();
        let mut lits = lits.iter();
        let ops: Vec<&Probe> = args
            .iter()
            .map(|v| match v {
                Val::Temp(n) => &probes[*n],
                Val::Literal(_) => lits.next().expect("one probe per literal operand"),
            })
            .collect();
        let probe = Probe::of_node(egraph, node, &ops);
        probes.push(probe);
    }
    guard.conds.iter().all(|c| {
        let value = match c {
            Val::Temp(n) => probes[*n].value.clone(),
            Val::Literal(l) => Data::Known(l.clone()),
        };
        matches!(value, Data::Known(Literal::Bool(true)))
    })
}

/// The e-node a value-producing step adds, at the types `tys`, with its
/// children numbered `0..n` as indices into the returned operands; `None` for a
/// step that occupies no temp. Mirrors `build_instance_vals_impl`.
fn probe_shape<'a>(inst: &'a AxiomInst, tys: &[Type]) -> Option<(Symbolic, Vec<&'a Val>)> {
    let ix = |n: usize| -> Box<[Id]> { (0..n).map(Id::from).collect() };
    let ty = |t: &Type| Box::new(t.subst_generics(tys));
    let coll_tys =
        |ts: &[Type]| -> Box<[Type]> { ts.iter().map(|t| t.subst_generics(tys)).collect() };
    let [i0, i1, i2] = [0, 1, 2].map(Id::from);
    Some(match inst {
        AxiomInst::Val(p) => match p {
            AxiomPure::Binary(op, l, r) => (Symbolic::Binary(*op, [i0, i1]), vec![l, r]),
            AxiomPure::Ternary(c, t, e) => (Symbolic::Ite([i0, i1, i2]), vec![c, t, e]),
            AxiomPure::RealCast(v) => (Symbolic::RealCast(i0), vec![v]),
            AxiomPure::App {
                func,
                type_args,
                args,
            } => (
                Symbolic::FuncApp(
                    *func,
                    type_args.iter().map(|t| t.subst_generics(tys)).collect(),
                    ix(args.len()),
                ),
                args.iter().collect(),
            ),
            // Its value is the untyped equality's, which the probe can fold.
            AxiomPure::Coll { op, args, .. } if op.is_eq() => {
                (Symbolic::Binary(BinOp::Eq, [i0, i1]), args.iter().collect())
            }
            AxiomPure::Coll { tys: ts, op, args } => (
                Symbolic::Coll(coll_tys(ts), *op, ix(args.len())),
                args.iter().collect(),
            ),
            AxiomPure::CollLit {
                kind,
                elem_ty,
                elem,
            } => (Symbolic::CollLit(*kind, ty(elem_ty), i0), vec![elem]),
        },
        AxiomInst::Forall {
            recipe,
            type_args,
            caps,
        } => (
            Symbolic::Forall(
                *recipe,
                type_args.iter().map(|t| t.subst_generics(tys)).collect(),
                ix(caps.len()),
            ),
            caps.iter().collect(),
        ),
        AxiomInst::Assume(_) | AxiomInst::Token { .. } => return None,
    })
}

impl Applier<Symbolic, ConstFold> for ForallApplier {
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        // Distinct capture tuples in one e-class are distinct quantifiers (each
        // yields its own instances); the guard is this e-class either way.
        let quants: Vec<(RecipeId, Box<[Type]>, Box<[Id]>)> = egraph[eclass]
            .nodes
            .iter()
            .filter_map(|n| match n {
                Symbolic::Forall(rid, tys, caps) => Some((*rid, tys.clone(), caps.clone())),
                _ => None,
            })
            .collect();

        let table = self.table.read().expect("recipe table lock");
        // Collect the instances first: `build_instance` needs `&mut egraph`.
        let mut instances: Vec<(RecipeId, Vec<Type>, Vec<Id>, u32, Vec<ProvId>)> = Vec::new();
        let mut deferred = 0;
        let mut repeats = 0;
        let mut skipped = 0;
        let mut matches = 0;
        let mut memo_hits = 0;
        // Wall clock per phase (`verify --breakdown`): trigger matching, guard
        // evaluation, and instance building. Together they are this rule's apply
        // time, minus the memo and bookkeeping between them.
        let start = std::time::Instant::now();
        let mut guard_time = std::time::Duration::ZERO;
        // Nothing below adds to the graph until every match is collected.
        let mut buckets = Buckets::default();
        for (rid, tys, caps) in &quants {
            // A recognized relation axiom: `relation-closure` derives its
            // consequences without instantiating it.
            if table.is_relation_handled(*rid) {
                continue;
            }
            let recipe = table.get(*rid);
            let trace = crate::verify::qp_trace::wants_instances(*rid);
            let caps: Vec<Id> = caps.iter().map(|&c| egraph.find(c)).collect();
            let empty = caps.iter().fold(
                Sigma {
                    vals: vec![None; recipe.bound.len()],
                    tys: tys.to_vec(),
                    generation: 0,
                    provenance: Vec::new(),
                },
                |s, &c| s.through(egraph, c),
            );
            let repeat = RepeatGuard::new(*rid, self.repeat_limit);
            for group in &recipe.groups {
                let Some((anchor, rest)) = group.split_first() else {
                    continue;
                };
                let mut sigmas =
                    match_term_indexed(egraph, anchor, &caps, &repeat, &empty, &mut buckets);
                for term in rest {
                    sigmas = sigmas
                        .iter()
                        .flat_map(|s| {
                            match_term_indexed(egraph, term, &caps, &repeat, s, &mut buckets)
                        })
                        .collect();
                    if sigmas.is_empty() {
                        break;
                    }
                }
                for sigma in sigmas {
                    let generation = sigma.generation + 1;
                    // A group covers every binder (typecheck-enforced), so a
                    // complete match leaves no slot open.
                    let Some(bound): Option<Vec<Id>> = sigma.vals.into_iter().collect() else {
                        continue;
                    };
                    // Each group, with what the payload already fixes, binds every
                    // type parameter this level uses (translation-enforced,
                    // `check_typed`); one only a nested quantifier uses may stay open.
                    assert!(
                        recipe.own_tys.iter().all(|&i| is_ground(&sigma.tys[i])),
                        "a trigger match of a generic quantifier must fix the types it uses"
                    );
                    if generation > MAX_GENERATION {
                        deferred += 1;
                        continue;
                    }
                    matches += 1;
                    // The seed is the body's leading temps: captures then binders.
                    let mut vals = caps.clone();
                    vals.extend(bound);
                    let key = (*rid, sigma.tys, vals);
                    // An instance already built needs neither its guard nor a
                    // build: only a match not yet built pays for the guard.
                    if self.memo.contains(&key) {
                        memo_hits += 1;
                        continue;
                    }
                    // Like a deferred instance, a skipped one is not memoized:
                    // it is built once its guard becomes true.
                    if let Some(guard) = &recipe.guard {
                        let guard_start = std::time::Instant::now();
                        let holds = guard_holds(egraph, guard, &key.2, &key.1);
                        guard_time += guard_start.elapsed();
                        if !holds {
                            skipped += 1;
                            continue;
                        }
                    }
                    let (_, tys, vals) = key.clone();
                    let inserted = self.memo.insert(key);
                    debug_assert!(inserted, "memo checked just above");
                    if trace {
                        let binders = &vals[caps.len()..];
                        crate::verify::qp_trace::record_instance(egraph, *rid, binders, generation);
                    }
                    instances.push((*rid, tys, vals, generation, sigma.provenance));
                }
            }
            repeats += repeat.refused.get();
        }
        if deferred > 0 {
            stats::bump(|s| s.inst_deferred += deferred);
        }
        if skipped > 0 {
            stats::bump(|s| s.inst_guard_skips += skipped);
        }
        if repeats > 0 {
            stats::bump(|s| s.inst_repeat_refusals += repeats);
        }
        if matches > 0 {
            stats::bump(|s| {
                s.inst_matches += matches;
                s.inst_memo_hits += memo_hits;
            });
        }
        let collect_time = start.elapsed();
        note_phase("forall-instantiate:match", collect_time - guard_time);
        note_phase("forall-instantiate:guard", guard_time);
        let build_start = std::time::Instant::now();
        if let Some(peak) = instances.iter().map(|i| i.3).max() {
            stats::bump(|s| s.inst_generation_peak = s.inst_generation_peak.max(peak.into()));
        }

        let mut changed = Vec::new();
        for (rid, tys, vals, generation, matched) in instances {
            let recipe = table.get(rid);
            let insts = if tys.is_empty() {
                std::borrow::Cow::Borrowed(&recipe.insts)
            } else {
                std::borrow::Cow::Owned(subst_types(&recipe.insts, &tys))
            };
            debug_assert_eq!(
                vals.len(),
                recipe.n_caps + recipe.bound.len(),
                "instance seed is captures ++ sigma"
            );
            // Every node the instance adds is created at its generation, and at
            // the provenance of what it matched plus itself.
            let prov = &mut egraph.analysis.provenance;
            let provenance = matched
                .into_iter()
                .fold(ProvId::EMPTY, |p, q| prov.join(p, q));
            let provenance = prov.bump(provenance, rid);
            let outer = egraph.analysis.building.replace(Building {
                generation,
                provenance,
            });
            // `eclass` as the token guard: a `g%pre` token this body propagates is
            // released only under the quantifier's own truth, the same gate the
            // instance itself sits behind below. A quantifier that is merely
            // *present* materializes its body but activates no callee's axioms.
            let instance_vals =
                build_instance_vals_guarded(egraph, &insts, &vals, &mut changed, Some(eclass));
            let res = resolve_val(egraph, &instance_vals, &recipe.res);
            let true_ = egraph.add(Symbolic::Lit(Literal::Bool(true)));
            let guard = egraph.add(Symbolic::Ite([eclass, res, true_]));
            egraph.analysis.building.set(outer);
            if egraph.union(guard, true_) {
                changed.push(egraph.find(guard));
            }
        }
        note_phase("forall-instantiate:build", build_start.elapsed());
        changed
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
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
        memo: Arc::new(Memo::new()),
        repeat_limit: repeat_limit(),
    };
    timed(Rewrite::new("forall-instantiate", searcher, applier).expect("forall rule"))
}

/// A partial substitution: one slot per binder, and the quantifier's type
/// payload being fixed (see [`Symbolic::Forall`]: entry `i` is open while it is
/// `Generic(i)`; empty for a ground quantifier).
#[derive(Clone)]
pub(super) struct Sigma {
    pub(super) vals: Vec<Option<Id>>,
    pub(super) tys: Vec<Type>,
    /// The deepest [generation](crate::verify::analysis::ClassData::generation) of
    /// the classes matched so far.
    pub(super) generation: u32,
    /// The distinct, non-empty
    /// [provenances](crate::verify::analysis::ClassData::provenance) of the
    /// classes matched so far, captures excepted. Their join, plus the
    /// quantifier itself, is the provenance its instance builds at. Empty in
    /// the common case of a match on the program's own terms.
    pub(super) provenance: Vec<ProvId>,
}

impl Sigma {
    /// This substitution, having also matched `class`.
    fn through(&self, egraph: &EGraph<Symbolic, ConstFold>, class: Id) -> Sigma {
        Sigma {
            vals: self.vals.clone(),
            tys: self.tys.clone(),
            generation: self.generation.max(egraph[class].data.generation),
            provenance: self.provenance.clone(),
        }
    }
}

/// Which classes a match of one quantifier may read: those whose provenance
/// counts the quantifier fewer than `limit` times. Counts the classes it
/// refuses.
pub(super) struct RepeatGuard {
    recipe: RecipeId,
    limit: u32,
    refused: std::cell::Cell<u64>,
}

impl RepeatGuard {
    fn new(recipe: RecipeId, limit: u32) -> Self {
        RepeatGuard {
            recipe,
            limit,
            refused: Default::default(),
        }
    }

    /// Whether a match may read a class of provenance `provenance`.
    fn admits(&self, egraph: &EGraph<Symbolic, ConstFold>, provenance: ProvId) -> bool {
        let admits = egraph.analysis.provenance.count(provenance, self.recipe) < self.limit;
        if !admits {
            self.refused.set(self.refused.get() + 1);
        }
        admits
    }
}

/// The repeat limit meaning "no limit".
pub(crate) const NO_REPEAT_LIMIT: u32 = u32::MAX;

/// The default [`repeat_limit`].
pub(crate) const DEFAULT_REPEAT_LIMIT: u32 = 4;

thread_local! {
    /// A test's [`with_repeat_limit`] override.
    static REPEAT_LIMIT_OVERRIDE: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
}

/// How many instances of one quantifier a chain of instances may hold: an
/// instance of `Q` is built only when every class its trigger matched was built
/// by fewer than this many instances of `Q` (captures excepted). Loop detection:
/// with limit 1, `Q` never matches a term its own instances (directly or through
/// other quantifiers') built. [`MAX_GENERATION`] still bounds chains through
/// many distinct quantifiers.
///
/// `SILVER_OXIDE_QUANT_REPEAT_LIMIT`, default [`DEFAULT_REPEAT_LIMIT`]; `0` or
/// `off` means no limit.
pub(crate) fn repeat_limit() -> u32 {
    if let Some(limit) = REPEAT_LIMIT_OVERRIDE.get() {
        return limit;
    }
    static LIMIT: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| match std::env::var("SILVER_OXIDE_QUANT_REPEAT_LIMIT") {
        Err(_) => DEFAULT_REPEAT_LIMIT,
        Ok(v) if v == "0" || v.eq_ignore_ascii_case("off") => NO_REPEAT_LIMIT,
        Ok(v) => v.parse().unwrap_or_else(|_| {
            panic!("SILVER_OXIDE_QUANT_REPEAT_LIMIT={v}: not a count or `off`")
        }),
    })
}

/// Run `f` with [`repeat_limit`] set to `limit` on this thread.
#[cfg(test)]
pub(crate) fn with_repeat_limit<R>(limit: u32, f: impl FnOnce() -> R) -> R {
    let outer = REPEAT_LIMIT_OVERRIDE.replace(Some(limit));
    let r = f();
    REPEAT_LIMIT_OVERRIDE.set(outer);
    r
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

    /// After many applications' classes merge, and before the rebuild that
    /// repairs them, a trigger still matches each application once: the merged
    /// class is matched once, every one of its nodes yielding its own σ.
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
            generation: 0,
            provenance: vec![],
        };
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
            generation: 0,
            provenance: vec![],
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
            groups: vec![vec![PreparedTerm::App {
                head: TermHead::Func {
                    func: f,
                    type_args: Box::new([]),
                },
                args: vec![PreparedTerm::Bound(0)],
            }]],
            insts: vec![app(g_, vec![Val::Temp(0)]), app(f, vec![Val::Temp(1)])],
            res: Val::Literal(Literal::Bool(true)),
            guard: None,
        });
        // A self-loop: only the generation bound, not the repeat limit, is
        // under test.
        let rules = [with_repeat_limit(NO_REPEAT_LIMIT, || {
            forall_rule(Arc::new(RwLock::new(table)))
        })];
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
    /// `forall x :: {head(x)} body(x)`: one binder, a trigger on `head`, and a
    /// body that builds `body` applied to `x` innermost-first.
    fn chain_recipe(head: FuncId, body: &[FuncId]) -> crate::verify::quant::QuantRecipe {
        let insts = body
            .iter()
            .enumerate()
            .map(|(i, &func)| {
                AxiomInst::Val(AxiomPure::App {
                    func,
                    type_args: vec![],
                    args: vec![Val::Temp(i)],
                })
            })
            .collect();
        crate::verify::quant::QuantRecipe {
            n_caps: 0,
            bound: Box::new([Type::Int]),
            n_tys: 0,
            own_tys: vec![],
            groups: vec![vec![PreparedTerm::App {
                head: TermHead::Func {
                    func: head,
                    type_args: Box::new([]),
                },
                args: vec![PreparedTerm::Bound(0)],
            }]],
            insts,
            res: Val::Literal(Literal::Bool(true)),
            guard: None,
        }
    }

    /// Saturate `g` under the quantifiers `recipes` (asserted), with repeat
    /// limit `limit`.
    fn saturate_with(
        recipes: Vec<crate::verify::quant::QuantRecipe>,
        limit: u32,
        mut g: EGraph<Symbolic, ConstFold>,
    ) -> EGraph<Symbolic, ConstFold> {
        let mut table = RecipeTable::default();
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        for recipe in recipes {
            let rid = table.push_fresh(recipe);
            let q = g.add(Symbolic::Forall(rid, Box::new([]), Box::new([])));
            g.union(q, t);
        }
        g.rebuild();
        let rules = [with_repeat_limit(limit, || {
            forall_rule(Arc::new(RwLock::new(table)))
        })];
        let r = egg::Runner::default()
            .with_egraph(g)
            .with_iter_limit(10 * MAX_GENERATION as usize)
            .run(&rules);
        assert!(matches!(r.stop_reason, Some(egg::StopReason::Saturated)));
        r.egraph
    }

    fn apply(g: &EGraph<Symbolic, ConstFold>, f: FuncId, x: Id) -> Option<Id> {
        g.lookup(Symbolic::FuncApp(f, Box::new([]), Box::new([x])))
    }

    /// Q1 `{f(x)} g(x)` and Q2 `{g(y)} f(k(y))` from the program's `f(a)`: Q1
    /// builds `g(a)`, Q2 matches it and builds `f(k(a))`, and Q1 matching that
    /// reads `k(a)`, which Q1 itself built (through Q2). With limit 1 the loop is
    /// cut there; limit 2 allows exactly one more round.
    #[test]
    fn repeat_limit_cuts_a_loop_through_two_quantifiers() {
        let (f, g_, k) = (FuncId(0), FuncId(1), FuncId(2));
        let program = || {
            let mut g = EGraph::<Symbolic, ConstFold>::default();
            let a = g.add(Symbolic::Fresh(0));
            g.add(Symbolic::FuncApp(f, Box::new([]), Box::new([a])));
            (g, a)
        };
        let recipes = || vec![chain_recipe(f, &[g_]), chain_recipe(g_, &[k, f])];
        for limit in [1, 2] {
            let (g, mut x) = program();
            let g = saturate_with(recipes(), limit, g);
            for round in 0..limit {
                apply(&g, g_, x).unwrap_or_else(|| panic!("Q1 round {round}"));
                x = apply(&g, k, x).unwrap_or_else(|| panic!("Q2 round {round}"));
                assert!(apply(&g, f, x).is_some());
            }
            assert!(apply(&g, g_, x).is_none(), "limit {limit}: Q1 refused");
            let p = g[x].data.provenance;
            assert_eq!(g.analysis.provenance.counts(p).len(), 2);
        }
    }

    /// A refused instance is not remembered as done: once a union with a
    /// program term empties its binding's provenance, it is built.
    #[test]
    fn refused_instance_is_built_once_its_binding_is_the_programs() {
        let (f, g_) = (FuncId(0), FuncId(1));
        let mut g = EGraph::<Symbolic, ConstFold>::default();
        let a = g.add(Symbolic::Fresh(0));
        g.add(Symbolic::FuncApp(f, Box::new([]), Box::new([a])));
        // `{f(x)} f(g(x))`: a self-loop, cut after one instance at limit 1.
        let g = saturate_with(vec![chain_recipe(f, &[g_, f])], 1, g);
        let ga = apply(&g, g_, a).expect("first instance");
        assert!(apply(&g, g_, ga).is_none(), "the loop is cut");
        let mut g = g;
        let b = g.add(Symbolic::Fresh(1));
        g.add(Symbolic::FuncApp(f, Box::new([]), Box::new([b])));
        g.union(ga, b);
        g.rebuild();
        assert!(g[ga].data.provenance.is_empty());
        let g = saturate_with(vec![chain_recipe(f, &[g_, f])], 1, g);
        assert!(apply(&g, g_, ga).is_some());
    }
}
