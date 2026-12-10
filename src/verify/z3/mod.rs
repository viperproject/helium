use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use itertools::Itertools;

use crate::verify::context::VerifyContext;
use crate::verify::func_registry::{BUILTIN_OPTION_HEAD, FuncKind};
use crate::verify::quant::RecipeTable;
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, TermHead};
use crate::verify::stats;
use crate::vmir::{BinOp, CollKind, CollOp, Literal, MemberId, Polarity, Type, Val};
use crate::{HashMap, vmir};
use egg::Id;

pub(crate) mod log;
use std::borrow::Cow;
use z3::ast::{Ast, Bool, Dynamic};
use z3::datatype_builder::create_datatypes;
use z3::{DatatypeAccessor, DatatypeBuilder, DatatypeSort, FuncDecl, Solver, Sort};

/// The translator's caches, kept in `VerifyContext::z3translator` so sorts and
/// datatypes are created once per context. The translation itself is the free
/// functions below, which reach these through the context.
pub(crate) struct Z3Translation {
    sorts: HashMap<Type, Sort>,
    adts: HashMap<Type, DatatypeSort>,
    class_types: HashMap<Id, Type>,
    func_cache: HashMap<FuncId, HashMap<Box<[Type]>, FuncDecl>>,
    /// The collection functions declared so far, by element type (see
    /// `coll_apply`).
    coll_funcs: HashMap<(CollFn, Box<[Type]>), FuncDecl>,
    /// The enumeration `Unique@T` and tag function `T -> Unique@T` of each
    /// sort `T` that has unique constants (see [`assert_unique_sort`]).
    /// Declarations only, so they survive a scratch scope; the facts over them
    /// do not, which `unique_sorts_asserted` tracks.
    unique_sorts: HashMap<Type, UniqueSort>,
    /// The sorts whose unique-constant facts are asserted in the current
    /// solver scope.
    unique_sorts_asserted: crate::dhash::HashSet<Type>,
    max_node_id: usize,
    max_merges_is: usize,
    /// The program's `Forall` nodes, by node index. Never asserted for good: a
    /// query the solver fails without them is retried once with them, in a
    /// solver scope of its own ([`assert_program_foralls`]).
    program_foralls: Vec<usize>,
    /// The built-in collection axioms' `Forall` nodes, by node index, and the
    /// instances of them asserted so far ([`instantiate_coll_axioms`]).
    coll_axiom_nodes: Vec<usize>,
    coll_axiom_instances: crate::dhash::HashSet<(usize, Box<[Type]>)>,
    /// The queries Z3 failed on the current facts ([`FailedQueries`]).
    failed: FailedQueries,
    /// The constant `c_{id}` at the class's sort of every id that has had
    /// one, by id index (see [`class_const_given_sort`]): made once per id
    /// rather than per use. An entry also records that facts may mention the
    /// id, which decides whether a later merge of it has to reach Z3 (see
    /// [`sync_facts`]).
    consts: Vec<Option<Dynamic>>,
    pub(crate) solver: Solver,
}

/// A query Z3 failed: its goal's class and its path condition (cube included),
/// each by canonical class.
pub(crate) type QueryKey = (Id, Box<[(Id, Polarity)]>);

/// The queries Z3 failed on the facts it has now, so the same query is not
/// sent again until the facts change.
///
/// Only unions, quantifiers and axiom instances change what the facts say: a
/// new node only defines a fresh class constant (`c == f(..)`), which any model
/// extends to, so it cannot turn a satisfiable query unsatisfiable. The
/// generation counts those; the set is dropped whenever it moves. A new node
/// can still give Z3's instantiation a term to match where none was, so a
/// skipped query could in principle have been proven: a completeness loss,
/// never a soundness one, since a skip answers "not proven".
///
/// Class ids name other terms once a throwaway graph's scope is left (see
/// [`enter_scratch`]), so the set does not survive a scope change either way.
#[derive(Default)]
struct FailedQueries {
    generation: (usize, usize, usize),
    queries: crate::dhash::HashSet<QueryKey>,
}

impl Z3Translation {
    /// What the facts say, up to new term definitions (see [`FailedQueries`]).
    fn fact_generation(&self) -> (usize, usize, usize) {
        (
            self.max_merges_is,
            self.program_foralls.len(),
            self.coll_axiom_instances.len(),
        )
    }

    /// Whether Z3 already failed `key` on the current facts. Call after
    /// [`sync_facts`].
    pub(crate) fn failed_before(&mut self, key: &QueryKey) -> bool {
        let generation = self.fact_generation();
        if self.failed.generation != generation {
            self.failed = FailedQueries {
                generation,
                queries: Default::default(),
            };
            return false;
        }
        self.failed.queries.contains(key)
    }

    /// Record that Z3 failed `key` on the current facts.
    pub(crate) fn record_failed(&mut self, key: QueryKey) {
        let generation = self.fact_generation();
        if self.failed.generation != generation {
            self.failed = FailedQueries {
                generation,
                queries: Default::default(),
            };
        }
        self.failed.queries.insert(key);
    }
}

impl Default for Z3Translation {
    fn default() -> Self {
        Self {
            sorts: HashMap::default(),
            adts: HashMap::default(),
            class_types: HashMap::default(),
            func_cache: HashMap::default(),
            coll_funcs: HashMap::default(),
            unique_sorts: HashMap::default(),
            unique_sorts_asserted: Default::default(),
            max_node_id: 0,
            max_merges_is: 0,
            program_foralls: vec![],
            coll_axiom_nodes: vec![],
            coll_axiom_instances: Default::default(),
            failed: FailedQueries::default(),
            consts: Vec::new(),
            solver: new_solver(),
        }
    }
}

thread_local! {
    /// Set by [`without_z3`] for the duration of one run. Thread-local for the
    /// same reason the stats sink is (`verify::stats`): one verification runs on
    /// one thread, and parallel tests must not bleed into each other.
    static DISABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether the Z3 rung may run. Off when `SILVER_OXIDE_NO_Z3` is set, or inside
/// [`without_z3`]; then the rung answers "not proven", like an `unknown`, and
/// only the e-graph tiers decide.
pub(crate) fn enabled() -> bool {
    !DISABLED.get() && std::env::var_os("SILVER_OXIDE_NO_Z3").is_none()
}

/// Run `f` with the Z3 rung off on this thread, to see what the e-graph tiers
/// prove on their own (the per-run form of `SILVER_OXIDE_NO_Z3`, which the test
/// suite uses for cases marked `// suite: no-z3`).
pub fn without_z3<T>(f: impl FnOnce() -> T) -> T {
    /// Restores the previous setting even if `f` panics.
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            DISABLED.set(self.0);
        }
    }
    let _restore = Restore(DISABLED.replace(true));
    f()
}

/// The options Silicon sets in its preamble (`z3config.smt2`) that change how
/// Z3 solves. MBQI is off, so quantifiers are instantiated only through their
/// triggers, and arithmetic uses the old simplex solver (2) rather than Z3's
/// default (6). `auto_config false` keeps Z3 from choosing its own settings per
/// query over these. Silicon's other options only concern its SMT-LIB pipe
/// (`print-success`, `global-decls`, `type_check`) or how models and numbers
/// are printed (`model.*`, `pp.*`).
const SILICON_PARAMS: &[(&str, &str)] = &[
    ("auto_config", "false"),
    ("smt.case_split", "3"),
    ("smt.delay_units", "true"),
    ("smt.mbqi", "false"),
    ("smt.qi.eager_threshold", "100"),
    ("smt.arith.solver", "2"),
    ("smt.qi.max_multi_patterns", "1000"),
];

/// Set [`SILICON_PARAMS`] once per process. They are global parameters, and
/// `auto_config` is read when a context is made, so this has to run before the
/// first z3 call on any thread creates that thread's context.
fn set_silicon_params() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        for (k, v) in SILICON_PARAMS {
            z3::set_global_param(k, v);
        }
    });
}

/// The solver one context keeps for all its queries; its creation is counted as
/// `z3_timing.init`.
///
/// Every check is limited to `SILVER_OXIDE_Z3_RLIMIT` resource units (default
/// 1,500,000, about 2 s on the benchmark suite). The persistent solver can get
/// stuck on one query for minutes; running out of units ends it as `unknown`,
/// which the rung treats as "not proven". Unlike a timeout, the limit gives the
/// same verdict on every machine. Z3 applies `rlimit` to each check, although
/// its `rlimit count` statistic keeps running over the solver's life.
/// The per-check resource limit: `SILVER_OXIDE_Z3_RLIMIT`, default 1,500,000.
pub(crate) fn rlimit() -> u32 {
    static RLIMIT: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *RLIMIT.get_or_init(|| {
        std::env::var("SILVER_OXIDE_Z3_RLIMIT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1_500_000)
    })
}

pub(crate) fn new_solver() -> Solver {
    let t = std::time::Instant::now();
    set_silicon_params();
    let solver = Solver::new();
    let mut params = z3::Params::new();
    params.set_u32("rlimit", rlimit());
    solver.set_params(&params);
    crate::verify::stats::bump(|s| s.z3_timing.0.init += t.elapsed().as_secs_f64());
    solver
}

/// The translator state that names e-graph ids, saved while a throwaway graph
/// stands in for the live one (`VerifyContext::with_scratch_graph`).
pub(crate) struct ScratchScope {
    max_node_id: usize,
    max_merges_is: usize,
    class_types: HashMap<Id, Type>,
    program_foralls: Vec<usize>,
    coll_axiom_nodes: Vec<usize>,
    coll_axiom_instances: crate::dhash::HashSet<(usize, Box<[Type]>)>,
    unique_sorts_asserted: crate::dhash::HashSet<Type>,
    /// The live graph's id count: the clone's ids start here.
    live_ids: usize,
}

/// Open a solver scope before the live graph is swapped for a throwaway clone.
/// The clone hands out ids past the live graph's, and those ids are handed out
/// again once the live graph is back, for different terms. Everything Z3 learns
/// about them has to go with the clone.
pub(crate) fn enter_scratch(ctxt: &mut VerifyContext) -> ScratchScope {
    ctxt.z3translator.solver.push();
    ctxt.z3translator.failed = FailedQueries::default();
    let tr = &ctxt.z3translator;
    ScratchScope {
        max_node_id: tr.max_node_id,
        max_merges_is: tr.max_merges_is,
        class_types: tr.class_types.clone(),
        program_foralls: tr.program_foralls.clone(),
        coll_axiom_nodes: tr.coll_axiom_nodes.clone(),
        coll_axiom_instances: tr.coll_axiom_instances.clone(),
        unique_sorts_asserted: tr.unique_sorts_asserted.clone(),
        live_ids: ctxt.egraph.nodes().len(),
    }
}

/// Drop what Z3 learned on the throwaway graph: its facts (`pop`), the
/// watermarks past the live graph, and the sorts and constants cached for its
/// ids (a reused id may name a term of another sort). The
/// quantifier lists and the asserted axiom instances go back to the live
/// graph's: the clone's ids are reused, and an instance asserted inside the
/// scope was popped with it.
pub(crate) fn leave_scratch(ctxt: &mut VerifyContext, scope: ScratchScope) {
    let tr = &mut ctxt.z3translator;
    tr.solver.pop(1);
    tr.failed = FailedQueries::default();
    if tr.max_node_id != scope.max_node_id || tr.max_merges_is != scope.max_merges_is {
        stats::bump(|s| s.z3_timing.0.scratch_scopes += 1);
    }
    tr.max_node_id = scope.max_node_id;
    tr.max_merges_is = scope.max_merges_is;
    tr.class_types = scope.class_types;
    tr.program_foralls = scope.program_foralls;
    tr.coll_axiom_nodes = scope.coll_axiom_nodes;
    tr.coll_axiom_instances = scope.coll_axiom_instances;
    tr.unique_sorts_asserted = scope.unique_sorts_asserted;
    // A live id that got its constant inside the scope keeps it: the
    // constant still names that id, and a link equation it later causes (see
    // `sync_facts`) is merely redundant.
    tr.consts.truncate(scope.live_ids);
}

/// `solver.assert(fact)`, timed as `z3_timing.assert` and counted as a fact.
pub(crate) fn assert_fact(solver: &Solver, fact: &Bool) {
    let t = std::time::Instant::now();
    solver.assert(fact);
    crate::verify::stats::bump(|s| {
        s.z3_timing.0.assert += t.elapsed().as_secs_f64();
        s.z3_timing.0.facts += 1;
    });
}

/// The type of e-class `id` (translation.typ, "Class sorts"), or `None` when no
/// node of the class has a certain type. Unlike `types::infer_type` this never
/// guesses: without a sort the class cannot be declared to Z3, so its facts are
/// left out instead.
///
/// Cached per canonical id. Only `Some` is cached: a type survives merges,
/// "unknown" may not.
fn class_type(ctxt: &mut VerifyContext, id: Id) -> Option<Type> {
    // Take the cache out so `ctxt` can be borrowed immutably (and the class's
    // nodes iterated in place) while the cache is filled.
    let mut cache = std::mem::take(&mut ctxt.z3translator.class_types);
    let ty = cached_class_type(ctxt, &mut cache, &mut Vec::new(), id);
    ctxt.z3translator.class_types = cache;
    ty
}

/// `visiting` holds the classes whose `Ite` nodes are being followed, so an
/// `Ite` cycle back into one of them counts as uncertain instead of looping.
fn cached_class_type(
    ctxt: &VerifyContext,
    cache: &mut HashMap<Id, Type>,
    visiting: &mut Vec<Id>,
    id: Id,
) -> Option<Type> {
    let id = ctxt.egraph.find(id);
    if let Some(ty) = cache.get(&id) {
        return Some(ty.clone());
    }
    if visiting.contains(&id) {
        return None;
    }
    let nodes = &ctxt.egraph[id].nodes;
    // Nodes with a type of their own first: no recursion, and nearly every
    // class has one.
    let ty = nodes
        .iter()
        .find_map(|n| local_node_type(ctxt, n))
        .or_else(|| {
            visiting.push(id);
            let ty = nodes.iter().find_map(|n| match n {
                Symbolic::Ite([_, then, els]) => cached_class_type(ctxt, cache, visiting, *then)
                    .or_else(|| cached_class_type(ctxt, cache, visiting, *els)),
                _ => None,
            });
            visiting.pop();
            ty
        });
    debug_assert!(
        ty.as_ref().is_none_or(|ty| nodes
            .iter()
            .filter_map(|n| local_node_type(ctxt, n))
            .all(|other| other == *ty)),
        "e-class {id} mixes types"
    );
    if let Some(ty) = &ty {
        cache.insert(id, ty.clone());
    }
    ty
}

/// The type of one e-node from the node alone, or `None` when it is not
/// certain. An `Ite` takes its branches' type, so it is `None` here and left to
/// [`cached_class_type`].
fn local_node_type(ctxt: &VerifyContext, node: &Symbolic) -> Option<Type> {
    match node {
        Symbolic::Lit(lit) => Some(crate::verify::types::lit_type(lit)),
        Symbolic::Fresh(u) => ctxt.fresh_types.get(u).cloned(),
        Symbolic::Binary(op, _) => match op {
            BinOp::Eq | BinOp::LtI | BinOp::LtR => Some(Type::Bool),
            // Arithmetic yields its operand type.
            _ => op.sort(),
        },
        Symbolic::RealCast(_) => Some(Type::Real),
        Symbolic::Forall(..) => Some(Type::Bool),
        Symbolic::Ite(_) => None,
        Symbolic::FuncApp(f, tys, _) => match ctxt.alloc.kind(f) {
            FuncKind::Decl(m) | FuncKind::Limited(m) => Some(ctxt.function_signature(m, tys).1),
            FuncKind::PreToken(_) => Some(Type::Bool),
            FuncKind::Cons { head, .. } => Some(adt_type(ctxt, head, tys)),
            FuncKind::Proj {
                head,
                variant,
                field,
            } => Some(field_types(ctxt, head, variant, tys).swap_remove(field)),
            FuncKind::IsVariant { .. } => Some(Type::Bool),
            FuncKind::Skolem(i) => Some(ctxt.alloc.skolem_signature(i, tys).1),
        },
        Symbolic::CollLit(kind, elem_ty, _) => Some(Type::coll(*kind, [(**elem_ty).clone()])),
        Symbolic::Coll(tys, op, _) => Some(op.result_type(tys)),
    }
}

/// The weight of a collection axiom's Z3 quantifier: an instance costs this
/// much more than its generation, so Z3 stops instantiating sooner along a
/// chain. Z3 has no generation bound like the e-graph's, and the
/// concatenation-index axioms build an index term the next one matches
/// (`t[i - |s|]`, then `(s ++ t)[n + |s|]`, ...); each new index on a sorted
/// sequence then pairs with every other one in a `{s[i], s[j]}` trigger. At
/// weight 0 `insert_sorted` runs out of resources after 18k instances; at 10
/// it is proved with 2.5k. The set axioms get the same weight: their
/// membership axioms feed each other new `x in s` terms the same way.
const COLL_AXIOM_WEIGHT: u32 = 10;

/// One equation `c_{class} == ⟦node⟧` per e-node (translation.typ, "The e-graph").
/// An equation that needs a sort we cannot determine is dropped with a warning:
/// leaving out an assumption only weakens what Z3 knows, so it stays sound.
///
/// Every fact is stated over the current roots, so of the merges since the
/// last sync only those whose absorbed id Z3 may already have seen need to
/// reach it: those get `c_absorbed == c_root`. The constant of an id absorbed
/// before any fact mentioned it occurs in no fact, and never will (`find`
/// skips it from now on), so an equation for it would say nothing. On the
/// benchmarks that is nearly every merge, a third of all facts.
pub(crate) fn sync_facts(ctxt: &mut VerifyContext) {
    assert_global_unique_sorts(ctxt);
    let start = ctxt.z3translator.max_node_id;
    let end = ctxt.egraph.nodes().len();
    for i in start..end {
        let id = Id::from(i);
        // Clone just this node: translating needs `ctxt` mutably (the caches),
        // so the node list cannot stay borrowed across the call.
        let node = ctxt.egraph.id_to_node(id).clone();
        // A quantifier is asserted per instance, after the ground facts: a
        // collection axiom for good, a program's only on a retry.
        if let Symbolic::Forall(rid, ..) = node {
            let coll_axiom = ctxt
                .alloc
                .quant_table()
                .read()
                .expect("recipe table lock")
                .is_coll_axiom(rid);
            let tr = &mut ctxt.z3translator;
            if coll_axiom {
                tr.coll_axiom_nodes.push(i);
            } else {
                tr.program_foralls.push(i);
            }
            continue;
        }
        let Some(expr) = symbol_to_z3(ctxt, &node) else {
            eprintln!(
                "[z3] warning: an operand of `{node}` has no certain type; dropping its fact"
            );
            continue;
        };
        // A generic unique constant: its sort at this instantiation is met
        // here first (a non-generic one's is already asserted, see
        // `assert_global_unique_sorts`).
        if let Symbolic::FuncApp(f, tys, _) = &node
            && !tys.is_empty()
            && ctxt.alloc.is_unique(*f)
        {
            let ret = unique_ret_type(ctxt, *f, tys);
            assert_unique_sort(ctxt, &ret);
        }
        let class = ctxt.egraph.find(id);
        let Some(c) = class_const(ctxt, class) else {
            eprintln!("[z3] warning: could not create the class_const for {class}");
            continue;
        };
        assert_fact(&ctxt.z3translator.solver, &c.eq(expr));
    }
    ctxt.z3translator.max_node_id = end;

    // The node facts above made constants for current roots only, so an
    // absorbed id with a constant got it before this sync, or from a query
    // since (goal, path condition, retry), and facts may mention it. Linked
    // to its root now rather than to its absorber, so a chain of merges since
    // the last sync needs no constants for the ids in between.
    let start = ctxt.z3translator.max_merges_is;
    let end = ctxt.egraph.union_log().len();
    for i in start..end {
        let (_, absorbed) = ctxt.egraph.union_log()[i];
        let Some(Some(c_absorbed)) = ctxt.z3translator.consts.get(usize::from(absorbed)).cloned()
        else {
            continue;
        };
        let c_root = class_const_given_sort(ctxt, absorbed, &c_absorbed.get_sort());
        assert_fact(&ctxt.z3translator.solver, &c_absorbed.eq(c_root));
    }
    ctxt.z3translator.max_merges_is = end;
    instantiate_coll_axioms(ctxt);
}

/// A sort's unique constants in Z3: the enumeration `Unique@T`, one nullary
/// constructor per unique constant of sort `T`, and the tag function
/// `unique@T: T -> Unique@T`.
struct UniqueSort {
    tag: FuncDecl,
    enumeration: DatatypeSort,
    /// The constant behind each constructor, by constructor index.
    members: Vec<(FuncId, Box<[Type]>)>,
}

/// The return type of the unique function `f` at `tys`.
fn unique_ret_type(ctxt: &VerifyContext, f: FuncId, tys: &[Type]) -> Type {
    let FuncKind::Decl(member) = ctxt.alloc.kind(&f) else {
        panic!("unique function fn{} is not a declared function", f.0);
    };
    let (params, ret) = ctxt.function_signature(member, tys);
    assert!(
        params.is_empty(),
        "unique function fn{} must be nullary",
        f.0
    );
    ret
}

/// The unique constants of sort `ty`: every unique function whose return type
/// matches `ty`, at the instantiation that match fixes. A unique function is
/// nullary, so its return type mentions each of its type parameters and the
/// match binds them all.
fn unique_members(ctxt: &VerifyContext, ty: &Type) -> Vec<(FuncId, Box<[Type]>)> {
    let mut members = Vec::new();
    for f in ctxt.alloc.unique_fns() {
        let FuncKind::Decl(member) = ctxt.alloc.kind(&f) else {
            panic!("unique function fn{} is not a declared function", f.0);
        };
        let vmir::Declaration::Function(fun) = &ctxt.decls[member] else {
            panic!("unique function fn{} is not a `Function` declaration", f.0);
        };
        let mut out = vec![None; fun.ty_params.count()];
        if fun.ret.match_generics(ty, &mut out) {
            let tys = out
                .into_iter()
                .map(|t| t.expect("a nullary function's return type binds every type parameter"))
                .collect();
            members.push((f, tys));
        }
    }
    members
}

/// Every non-generic unique constant's sort, asserted up front: Silicon states
/// `(distinct …)` per sort as a global background fact, so it holds whether or
/// not the unit mentions the constants (three unique `Bool` constants make
/// every unit vacuous). Asserted here, in Z3 only, rather than by adding the
/// constants to the e-graph.
fn assert_global_unique_sorts(ctxt: &mut VerifyContext) {
    for f in ctxt.alloc.unique_fns() {
        let FuncKind::Decl(member) = ctxt.alloc.kind(&f) else {
            panic!("unique function fn{} is not a declared function", f.0);
        };
        let vmir::Declaration::Function(fun) = &ctxt.decls[member] else {
            panic!("unique function fn{} is not a `Function` declaration", f.0);
        };
        if fun.ty_params.count() == 0 {
            let ret = fun.ret.clone();
            assert_unique_sort(ctxt, &ret);
        }
    }
}

/// `unique@T(cᵢ) == Unique@T::cᵢ` for every unique constant `cᵢ` of sort `ty`,
/// once per solver scope. The enumeration's constructors are pairwise
/// distinct, so the constants are: Silicon's `(distinct …)` for the sort, one
/// fact per constant. Only `Unique@T` is finite, never `T`: a value of `T`
/// need not be a unique constant, and `unique@T` says nothing about one that
/// is not.
///
/// A generic unique function is asserted per instantiation, with all the
/// constants of that sort, the first time a unit meets the sort.
fn assert_unique_sort(ctxt: &mut VerifyContext, ty: &Type) {
    if ctxt.z3translator.unique_sorts_asserted.contains(ty) {
        return;
    }
    if !ctxt.z3translator.unique_sorts.contains_key(ty) {
        let members = unique_members(ctxt, ty);
        assert!(!members.is_empty(), "no unique constant has sort {ty}");
        let mut builder = DatatypeBuilder::new(format!("Unique@{ty}"));
        for (f, _) in &members {
            let FuncKind::Decl(member) = ctxt.alloc.kind(f) else {
                unreachable!("checked by `unique_members`")
            };
            let name = ctxt
                .interner
                .resolve(&ctxt.decls[member].name())
                .to_string();
            builder = builder.variant(&format!("Unique@{ty}::{name}#{}", f.0), vec![]);
        }
        let enumeration = create_datatypes(vec![builder])
            .pop()
            .expect("one builder, one datatype");
        let domain = sort(ctxt, ty);
        let tag = FuncDecl::new(format!("unique@{ty}"), &[&domain], &enumeration.sort);
        ctxt.z3translator.unique_sorts.insert(
            ty.clone(),
            UniqueSort {
                tag,
                enumeration,
                members,
            },
        );
    }
    let members = ctxt.z3translator.unique_sorts[ty].members.clone();
    for (i, (f, tys)) in members.iter().enumerate() {
        let constant = apply_function(ctxt, f, tys, &[]);
        let unique = &ctxt.z3translator.unique_sorts[ty];
        let fact = unique
            .tag
            .apply(&[&constant])
            .eq(unique.enumeration.variants[i].constructor.apply(&[]));
        assert_fact(&ctxt.z3translator.solver, &fact);
    }
    ctxt.z3translator.unique_sorts_asserted.insert(ty.clone());
}

/// Assert each collection axiom at every type it has not been asserted at yet
/// among those [`forall_type_args`] finds. The axioms are all Z3 knows about
/// collections (see `coll_apply`), so they are asserted for good, unlike a
/// program's quantifiers. A new element type shows up as the translation
/// meets it, so every sync looks again.
fn instantiate_coll_axioms(ctxt: &mut VerifyContext) {
    for i in ctxt.z3translator.coll_axiom_nodes.clone() {
        for tys in forall_type_args(ctxt, i) {
            let key = (i, tys);
            if ctxt.z3translator.coll_axiom_instances.contains(&key) {
                continue;
            }
            if let Some(fact) = forall_fact(ctxt, i, &key.1) {
                assert_fact(&ctxt.z3translator.solver, &fact);
            }
            ctxt.z3translator.coll_axiom_instances.insert(key);
        }
    }
}

/// Whether the context has a program quantifier for [`assert_program_foralls`].
pub(crate) fn has_program_foralls(ctxt: &VerifyContext) -> bool {
    !ctxt.z3translator.program_foralls.is_empty()
}

/// Assert every program quantifier, at every type [`forall_type_args`] finds:
/// the retry of a query the solver failed without them. The caller opens a
/// solver scope first and closes it after the query, so a quantifier that
/// loops costs only the queries that needed it.
pub(crate) fn assert_program_foralls(ctxt: &mut VerifyContext) {
    for i in ctxt.z3translator.program_foralls.clone() {
        for tys in forall_type_args(ctxt, i) {
            if let Some(fact) = forall_fact(ctxt, i, &tys) {
                assert_fact(&ctxt.z3translator.solver, &fact);
            }
        }
    }
}

/// `c == ∀…` for the `Forall` node with index `i` at the ground type
/// arguments `tys`, its class constant `c`. `None`, with a warning, when the
/// quantifier does not translate (see [`forall_to_z3`]).
fn forall_fact(ctxt: &mut VerifyContext, i: usize, tys: &[Type]) -> Option<Bool> {
    let id = Id::from(i);
    let Symbolic::Forall(rid, _, caps) = ctxt.egraph.id_to_node(id).clone() else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    let Some(q) = forall_to_z3(ctxt, rid, tys, &caps) else {
        eprintln!(
            "[z3] warning: forall#{} does not translate; dropping it",
            rid.0
        );
        return None;
    };
    let class = ctxt.egraph.find(id);
    Some(class_const(ctxt, class)?.eq(q))
}

/// The ground type arguments to instantiate the `Forall` node with index `i`
/// at: its own payload when that is ground, and otherwise every completion of
/// it under which one of the quantifier's type patterns names a type the
/// translation has met, which are the only types Z3 could ever match its
/// triggers at. The patterns are its binder types and the collection types its
/// trigger heads apply to (matched against the declared sorts), and the type
/// arguments of its function heads (matched against the declared
/// instantiations). A bare type parameter is no pattern: it would match every
/// sort, and an instance at `Seq<T>` declares `Seq<Seq<T>>`, so the set would
/// never stop growing.
fn forall_type_args(ctxt: &VerifyContext, i: usize) -> Vec<Box<[Type]>> {
    let Symbolic::Forall(rid, payload, _) = ctxt.egraph.id_to_node(Id::from(i)) else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    let open = |t: &Type| {
        let mut g = crate::dhash::HashSet::default();
        t.collect_generics(&mut g);
        !g.is_empty()
    };
    if !payload.iter().any(open) {
        return vec![payload.clone()];
    }
    let table = ctxt.alloc.quant_table().read().expect("recipe table lock");
    let recipe = table.get(*rid);
    // What a match must agree with: the entries an enclosing instance fixed.
    let fixed: Vec<Option<Type>> = payload
        .iter()
        .map(|t| (!open(t)).then(|| t.clone()))
        .collect();
    let mut sort_pats: Vec<Type> = recipe.bound.to_vec();
    let mut func_pats: Vec<(FuncId, Box<[Type]>)> = Vec::new();
    for t in recipe.groups.iter().flatten() {
        collect_trigger_patterns(&t.term, &mut sort_pats, &mut func_pats);
    }
    let complete = |b: Vec<Option<Type>>| -> Option<Box<[Type]>> { b.into_iter().collect() };
    let mut out: Vec<Box<[Type]>> = Vec::new();
    let mut add = |tys: Box<[Type]>| {
        if !out.contains(&tys) {
            out.push(tys);
        }
    };
    for pat in sort_pats.iter().map(|p| p.subst_generics(payload)) {
        if matches!(pat, Type::Generic(_)) || !open(&pat) {
            continue;
        }
        for ty in ctxt.z3translator.sorts.keys() {
            let mut b = fixed.clone();
            if pat.match_generics(ty, &mut b)
                && let Some(tys) = complete(b)
            {
                add(tys);
            }
        }
    }
    for (f, pats) in &func_pats {
        let pats: Vec<Type> = pats.iter().map(|p| p.subst_generics(payload)).collect();
        let Some(insts) = ctxt.z3translator.func_cache.get(f) else {
            continue;
        };
        for inst in insts.keys() {
            let mut b = fixed.clone();
            if pats.len() == inst.len()
                && pats
                    .iter()
                    .zip(inst.iter())
                    .all(|(p, t)| p.match_generics(t, &mut b))
                && let Some(tys) = complete(b)
            {
                add(tys);
            }
        }
    }
    out
}

/// The type patterns of a trigger term (see [`forall_type_args`]): the
/// collection type each collection head applies to, and each function head's type
/// arguments.
fn collect_trigger_patterns(
    term: &PreparedTerm,
    sorts: &mut Vec<Type>,
    funcs: &mut Vec<(FuncId, Box<[Type]>)>,
) {
    let PreparedTerm::App { head, args } = term else {
        return;
    };
    match head {
        TermHead::Func { func, type_args } => funcs.push((*func, type_args.clone())),
        TermHead::Coll(tys, op) => sorts.push(Type::coll(op.kind(), op.coll_tys(tys))),
        TermHead::CollLit(kind, elem_ty) => sorts.push(Type::coll(*kind, [elem_ty.clone()])),
    }
    for arg in args {
        collect_trigger_patterns(arg, sorts, funcs);
    }
}

pub(crate) fn build_goal(ctxt: &mut VerifyContext, id: Id) -> Bool {
    class_const_given_sort(ctxt, id, &Sort::bool())
        .as_bool()
        .unwrap()
}

pub(crate) fn build_pc(ctxt: &mut VerifyContext, pc: &[(egg::Id, Polarity)]) -> Vec<Bool> {
    pc.iter()
        .map(|(id, p)| {
            let c_const = class_const_given_sort(ctxt, *id, &Sort::bool())
                .as_bool()
                .unwrap();
            match p {
                Polarity::Positive => c_const,
                Polarity::Negative => !c_const,
            }
        })
        .collect()
}

/// The constant `c_{r}` of `id`'s current root `r`, at `sort`. At the class's
/// sort it is made on first use and cached in [`Z3Translation::consts`].
///
/// A caller may ask at another sort: an operand is read at its parameter's
/// sort, and a parameter type can be wrong where it was inferred
/// (`types::infer_type` keeps one return type per generic function, so a
/// spread map minted over `Option<Vmap>.value` takes a snapshot). That gets a
/// constant of its own, never cached, as before the cache: a different Z3
/// constant despite the name, so the fact it is in says nothing about the
/// class. Weaker, still sound. So does a class without a certain sort, whose
/// merges never reached Z3 either.
fn class_const_given_sort(ctxt: &mut VerifyContext, id: Id, sort: &Sort) -> Dynamic {
    let root = ctxt.egraph.find(id);
    let i = usize::from(root);
    if let Some(Some(c)) = ctxt.z3translator.consts.get(i)
        && c.get_sort() == *sort
    {
        return c.clone();
    }
    let c = Dynamic::new_const(format!("c_{root}"), sort);
    let cached = ctxt.z3translator.consts.get(i).is_some_and(Option::is_some);
    if !cached && class_type(ctxt, root).is_some_and(|ty| self::sort(ctxt, &ty) == *sort) {
        let consts = &mut ctxt.z3translator.consts;
        if consts.len() <= i {
            consts.resize(i + 1, None);
        }
        consts[i] = Some(c.clone());
    }
    c
}

/// `None` when the class's type is not certain (see [`class_type`]).
fn class_const(ctxt: &mut VerifyContext, id: Id) -> Option<Dynamic> {
    let typ = class_type(ctxt, id)?;
    let sort = sort(ctxt, &typ);
    Some(class_const_given_sort(ctxt, id, &sort))
}

pub(crate) fn sort(ctxt: &mut VerifyContext, ty: &Type) -> Sort {
    if let Some(s) = ctxt.z3translator.sorts.get(ty) {
        return s.clone();
    }
    // Copy the `&'a` references out, so what they point to is not borrowed
    // through `ctxt` while `ctxt` is passed on mutably.
    let (decls, interner) = (ctxt.decls, ctxt.interner);
    let sort = match ty {
        Type::Int => Sort::int(),
        Type::Bool => Sort::bool(),
        Type::Real => Sort::real(),
        Type::Ref => Sort::uninterpreted("Ref".into()),
        Type::Domain(id, args) => match &decls[*id] {
            vmir::Declaration::Domain(d) => {
                // A generic domain is one sort per instantiation: `Box<Int>` and
                // `Box<Bool>` must not collapse onto a single sort.
                let args = if args.is_empty() {
                    String::new()
                } else {
                    let each: Vec<String> = args.iter().map(|a| a.to_string()).collect();
                    format!("<{}>", each.join(", "))
                };
                Sort::uninterpreted(format!("dom@{}{args}", interner.resolve(&d.name)).into())
            }
            vmir::Declaration::Adt(_) => datatype(ctxt, ty).sort.clone(),
            _ => unreachable!("Type::Domain must name a domain or an ADT"),
        },
        Type::Snap(_) | Type::Option(_) => datatype(ctxt, ty).sort.clone(),
        // `addr@[g] T` (translation.typ). The bound is not part of the name: the
        // group already fixes it (fields are 1/1, predicates unbounded).
        Type::Addr { group, value, .. } => {
            Sort::uninterpreted(format!("addr@[{}] {value}", ctxt.groups.resolve(group)).into())
        }
        Type::Generic(_) => unreachable!("generics are currently not supported"),
        // Uninterpreted, as are its operations (see `coll_apply`).
        Type::Coll(..) => Sort::uninterpreted(ty.to_string().into()),
        Type::ValueMap(t) => Sort::uninterpreted(format!("vmap@[{t}]").into()),
    };
    ctxt.z3translator.sorts.insert(ty.clone(), sort.clone());
    sort
}

/// `⟦symbol⟧`, or `None` when an operand's sort is not certain.
fn symbol_to_z3(ctxt: &mut VerifyContext, symbol: &Symbolic) -> Option<Dynamic> {
    Some(match symbol {
        Symbolic::Fresh(i) => {
            let ty = ctxt.fresh_types.get(i)?.clone();
            Dynamic::new_const(format!("fresh{i}"), &sort(ctxt, &ty))
        }
        Symbolic::Lit(literal) => literal_to_z3(ctxt, literal),
        Symbolic::Binary(op, [l, r]) => {
            // `Eq` is the only operator without a fixed operand sort; either
            // side fixes it.
            let operand_ty = match op.sort() {
                Some(ty) => ty,
                None => class_type(ctxt, *l).or_else(|| class_type(ctxt, *r))?,
            };
            let sort = sort(ctxt, &operand_ty);
            let l = class_const_given_sort(ctxt, *l, &sort);
            let r = class_const_given_sort(ctxt, *r, &sort);
            match op {
                BinOp::Eq => l.eq(&r).into(),
                BinOp::AddI | BinOp::SubI | BinOp::MulI | BinOp::DivI | BinOp::Mod | BinOp::LtI => {
                    let (l, r) = (l.as_int().unwrap(), r.as_int().unwrap());
                    match op {
                        BinOp::AddI => (l + r).into(),
                        BinOp::SubI => (l - r).into(),
                        BinOp::MulI => (l * r).into(),
                        BinOp::DivI => l.div(&r).into(),
                        BinOp::Mod => l.modulo(&r).into(),
                        BinOp::LtI => l.lt(&r).into(),
                        _ => unreachable!("excluded by outer matching"),
                    }
                }
                BinOp::AddR | BinOp::SubR | BinOp::MulR | BinOp::DivR | BinOp::LtR => {
                    let (l, r) = (l.as_real().unwrap(), r.as_real().unwrap());
                    match op {
                        BinOp::AddR => (l + r).into(),
                        BinOp::SubR => (l - r).into(),
                        BinOp::MulR => (l * r).into(),
                        BinOp::DivR => l.div(&r).into(),
                        BinOp::LtR => l.lt(&r).into(),
                        _ => unreachable!("excluded by outer matching"),
                    }
                }
            }
        }
        Symbolic::Ite([cond, then, els]) => {
            let then_ty = class_type(ctxt, *then).or_else(|| class_type(ctxt, *els))?;
            let sort = sort(ctxt, &then_ty);
            let cond = class_const_given_sort(ctxt, *cond, &Sort::bool())
                .as_bool()
                .unwrap();
            let then = class_const_given_sort(ctxt, *then, &sort);
            let els = class_const_given_sort(ctxt, *els, &sort);
            cond.ite(&then, &els)
        }
        Symbolic::FuncApp(id, ty, args) => translate_function(ctxt, id, ty, args),
        Symbolic::RealCast(id) => {
            let class = class_const(ctxt, *id)?.as_int().unwrap();
            class.to_real().into()
        }
        Symbolic::Forall(..) => {
            unreachable!("a quantifier is asserted per instance (`forall_fact`)")
        }
        Symbolic::Coll(tys, op, args) => {
            // Each operand read at the sort the operation takes it at.
            let params = op.operand_types(tys);
            let args: Vec<Dynamic> = args
                .iter()
                .zip(&params)
                .map(|(arg, ty)| {
                    let s = sort(ctxt, ty);
                    class_const_given_sort(ctxt, *arg, &s)
                })
                .collect();
            coll_to_z3(ctxt, tys, *op, &args)
        }
        Symbolic::CollLit(kind, elem_ty, elem) => {
            let s = sort(ctxt, elem_ty);
            let elem = class_const_given_sort(ctxt, *elem, &s);
            coll_apply(
                ctxt,
                CollFn::Unit(*kind),
                std::slice::from_ref(&**elem_ty),
                &[&elem],
            )
        }
    })
}

fn literal_to_z3(ctxt: &mut VerifyContext, literal: &Literal) -> Dynamic {
    match literal {
        Literal::Null => Dynamic::new_const("null", &sort(ctxt, &Type::Ref)),
        Literal::Bool(value) => z3::ast::Bool::from_bool(*value).into(),
        Literal::Int(value) => z3::ast::Int::from_big_int(value).into(),
        Literal::Real(value) => z3::ast::Real::from_big_rational(value).into(),
    }
}

/// A collection function of the Z3 encoding (see [`coll_apply`]): an
/// operation, or the singleton constructor of a literal.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CollFn {
    Op(CollOp),
    Unit(CollKind),
}

/// `f(args)` on a collection of type arguments `tys`, its operands already at
/// `f`'s parameter sorts. Like Silicon, Helium does not hand collections to Z3's sequence or
/// array theories: Z3 rewrites its `seq.nth`, so a trigger on an index would
/// never match. A collection is a value of an uninterpreted sort, each
/// operation an uninterpreted function per instantiation, declared on first
/// use, and what Z3 knows about them is what the collection axioms
/// (`verify::coll_axioms`) say.
fn coll_apply(ctxt: &mut VerifyContext, f: CollFn, tys: &[Type], args: &[&dyn Ast]) -> Dynamic {
    let key: (CollFn, Box<[Type]>) = (f, tys.into());
    if !ctxt.z3translator.coll_funcs.contains_key(&key) {
        let (token, params, ret) = match f {
            CollFn::Op(op) => (op.token(), op.operand_types(tys), op.result_type(tys)),
            CollFn::Unit(kind) => (
                match kind {
                    CollKind::Seq => "seq.unit",
                    CollKind::Set => "set.unit",
                    CollKind::Multiset => "mset.unit",
                    CollKind::Map => unreachable!("a map has no one-element literal"),
                },
                tys.to_vec(),
                Type::coll(kind, tys),
            ),
        };
        let domain: Vec<Sort> = params.iter().map(|t| sort(ctxt, t)).collect();
        let domain_refs: Vec<&Sort> = domain.iter().collect();
        let range = sort(ctxt, &ret);
        let tys: Vec<String> = tys.iter().map(|t| t.to_string()).collect();
        let decl = FuncDecl::new(format!("{token}<{}>", tys.join(", ")), &domain_refs, &range);
        ctxt.z3translator.coll_funcs.insert(key.clone(), decl);
    }
    ctxt.z3translator.coll_funcs[&key].apply(args)
}

/// `⟦op(args)⟧`, its operands already at the sorts [`CollOp::operand_types`]
/// gives: an application of `op`'s function (see [`coll_apply`]). That holds
/// for a typed equality too, the term the extensionality axioms trigger on: an
/// e-class holding one also holds the untyped `l == r`, which reaches Z3 as
/// Z3's own equality, and a quantifier body reads it as that equality (see
/// [`translate_axiom_pure`]).
fn coll_to_z3(ctxt: &mut VerifyContext, tys: &[Type], op: CollOp, args: &[Dynamic]) -> Dynamic {
    let refs: Vec<&dyn Ast> = args.iter().map(|a| a as &dyn Ast).collect();
    coll_apply(ctxt, CollFn::Op(op), tys, &refs)
}

/// [`coll_to_z3`] for operands built inside a quantifier body, whose sorts
/// come from the terms themselves: `None` when one does not fit the operation.
fn coll_to_z3_checked(
    ctxt: &mut VerifyContext,
    tys: &[Type],
    op: CollOp,
    args: &[Dynamic],
) -> Option<Dynamic> {
    let params = op.operand_types(tys);
    sorts_fit(ctxt, &params, args).then(|| coll_to_z3(ctxt, tys, op, args))
}

/// The singleton collection `Seq(elem)`, `Set(elem)` or `Multiset(elem)`,
/// `None` when `elem` is
/// not of sort `elem_ty`.
fn coll_unit_checked(
    ctxt: &mut VerifyContext,
    kind: CollKind,
    elem_ty: &Type,
    elem: &Dynamic,
) -> Option<Dynamic> {
    sorts_fit(
        ctxt,
        std::slice::from_ref(elem_ty),
        std::slice::from_ref(elem),
    )
    .then(|| {
        coll_apply(
            ctxt,
            CollFn::Unit(kind),
            std::slice::from_ref(elem_ty),
            &[elem],
        )
    })
}

/// Whether `args` has exactly the sorts of `params`.
fn sorts_fit(ctxt: &mut VerifyContext, params: &[Type], args: &[Dynamic]) -> bool {
    params.len() == args.len()
        && params
            .iter()
            .zip(args)
            .all(|(param, arg)| arg.get_sort() == sort(ctxt, param))
}

/// Recipe `rid` at the ground type arguments `tys`, with captures `caps`, as a
/// Z3 quantifier, the captures read as the capture classes' constants. `None`
/// when a capture has no certain sort or a body step does not fit its
/// operands' sorts. A generic quantifier holds at every type, so each instance
/// is sound on its own (see [`forall_type_args`] for which ones Z3 gets).
fn forall_to_z3(
    ctxt: &mut VerifyContext,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Id],
) -> Option<Dynamic> {
    // Lock a clone of the `Arc`, so the guard borrows this local and `ctxt` stays
    // free for `&mut`. Nothing in the Z3 rung interns, so no writer can wait on it.
    let table = std::sync::Arc::clone(ctxt.alloc.quant_table());
    let table = table.read().expect("recipe table lock");
    let caps: Vec<Dynamic> = caps
        .iter()
        .map(|c| class_const(ctxt, *c))
        .collect::<Option<_>>()?;
    let quant = translate_for_all(ctxt, &table, rid, tys, &caps)?;
    Some(quant.into())
}

/// A recipe operand: a slot of the environment, or a literal.
fn translate_val(ctxt: &mut VerifyContext, lookup: &[Dynamic], instr: &Val) -> Dynamic {
    match instr {
        Val::Literal(lit) => literal_to_z3(ctxt, lit),
        Val::Temp(id) => lookup[*id].clone(),
    }
}

/// One value step of a recipe body over the environment `lookup`, at the
/// recipe's type arguments `tys`. Operands are Z3 terms here, not e-classes, so
/// each carries its own sort; a step whose operands do not fit is `None` (Z3
/// would reject it).
fn translate_axiom_pure(
    ctxt: &mut VerifyContext,
    lookup: &[Dynamic],
    tys: &[Type],
    instr: &AxiomPure,
) -> Option<Dynamic> {
    let ty = |t: &Type| t.subst_generics(tys);
    let mut val = |v: &Val| translate_val(ctxt, lookup, v);
    match instr {
        AxiomPure::Binary(op, lhs, rhs) => {
            let (l, r) = (val(lhs), val(rhs));
            if l.get_sort() != r.get_sort() {
                return None;
            }
            Some(match op {
                BinOp::AddI => (l.as_int()? + r.as_int()?).into(),
                BinOp::AddR => (l.as_real()? + r.as_real()?).into(),
                BinOp::SubI => (l.as_int()? - r.as_int()?).into(),
                BinOp::SubR => (l.as_real()? - r.as_real()?).into(),
                BinOp::MulI => (l.as_int()? * r.as_int()?).into(),
                BinOp::MulR => (l.as_real()? * r.as_real()?).into(),
                BinOp::DivI => l.as_int()?.div(&r.as_int()?).into(),
                BinOp::DivR => l.as_real()?.div(&r.as_real()?).into(),
                BinOp::Mod => l.as_int()?.modulo(&r.as_int()?).into(),
                BinOp::LtI => l.as_int()?.lt(&r.as_int()?).into(),
                BinOp::LtR => l.as_real()?.lt(&r.as_real()?).into(),
                // Both sides are Z3 terms, so each carries its own sort; unlike
                // the e-graph path, `Eq` needs no `class_type` lookup.
                BinOp::Eq => l.eq(&r).into(),
            })
        }
        AxiomPure::Ternary(cond, then, els) => {
            let (c, t, e) = (val(cond), val(then), val(els));
            if t.get_sort() != e.get_sort() {
                return None;
            }
            Some(c.as_bool()?.ite(&t, &e))
        }
        AxiomPure::RealCast(v) => Some(val(v).as_int()?.to_real().into()),
        AxiomPure::App {
            func,
            type_args,
            args,
        } => {
            let args: Vec<Dynamic> = args.iter().map(val).collect();
            let type_args: Vec<Type> = type_args.iter().map(ty).collect();
            apply_function_checked(ctxt, func, &type_args, &args)
        }
        // A body reads a collection equality as Z3's own (see `coll_to_z3`).
        AxiomPure::Coll { op, args, .. } if op.is_eq() => {
            let (l, r) = (val(&args[0]), val(&args[1]));
            (l.get_sort() == r.get_sort()).then(|| l.eq(&r).into())
        }
        AxiomPure::Coll { tys, op, args } => {
            let args: Vec<Dynamic> = args.iter().map(val).collect();
            let tys: Vec<Type> = tys.iter().map(ty).collect();
            coll_to_z3_checked(ctxt, &tys, *op, &args)
        }
        AxiomPure::CollLit {
            kind,
            elem_ty,
            elem,
        } => {
            let elem = val(elem);
            coll_unit_checked(ctxt, *kind, &ty(elem_ty), &elem)
        }
    }
}

/// Recipe `rid` at type arguments `tys` (ground) with its captures bound to
/// `caps`, as `∀ b. {triggers} assumes ==> res`.
///
/// The body is walked like `build_instance_vals_impl` walks it into the
/// e-graph, over the same canonical space: `caps ++ binders ++ one slot per
/// value step`, so the environment grows exactly as its temps do. The recipe's
/// guard is left out: it only decides when the e-graph builds an instance and
/// is no part of what the quantifier says.
///
/// * An `Assume` (a callee's `#ensures` stitched into the body) is a
///   hypothesis of the body: the e-graph assumes it wherever it builds the
///   body, and as a hypothesis it is sound whether the quantifier is assumed
///   or proved.
/// * A nested `Forall` is translated in place, its captures resolved in this
///   environment (they may be this quantifier's binders).
/// * A `Token` only gates the e-graph's unfolding of a callee. Z3 has no
///   function definitions to gate, so it is left out.
///
/// Binder names carry the recipe id, which keeps a nested quantifier's apart
/// from its encloser's (a recipe never contains itself).
fn translate_for_all(
    ctxt: &mut VerifyContext,
    table: &RecipeTable,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Dynamic],
) -> Option<Bool> {
    let recipe = table.get(rid);
    debug_assert_eq!(
        recipe.n_caps,
        caps.len(),
        "capture arity of forall#{}",
        rid.0
    );
    debug_assert_eq!(recipe.n_tys, tys.len(), "type arity of forall#{}", rid.0);
    let bounds: Vec<Dynamic> = recipe
        .bound
        .iter()
        .enumerate()
        .map(|(i, ty)| {
            let s = sort(ctxt, &ty.subst_generics(tys));
            Dynamic::new_const(format!("q{}@b{i}", rid.0), &s)
        })
        .collect();
    let mut lookup: Vec<Dynamic> = caps.iter().chain(&bounds).cloned().collect();
    let mut assumes: Vec<Bool> = Vec::new();
    for instr in &recipe.insts {
        match instr {
            AxiomInst::Val(pure) => {
                let value = translate_axiom_pure(ctxt, &lookup, tys, pure)?;
                lookup.push(value);
            }
            AxiomInst::Assume(v) => assumes.push(translate_val(ctxt, &lookup, v).as_bool()?),
            AxiomInst::Forall {
                recipe,
                type_args,
                caps,
            } => {
                let inner_tys: Vec<Type> =
                    type_args.iter().map(|t| t.subst_generics(tys)).collect();
                let inner_caps: Vec<Dynamic> = caps
                    .iter()
                    .map(|v| translate_val(ctxt, &lookup, v))
                    .collect();
                let inner = translate_for_all(ctxt, table, *recipe, &inner_tys, &inner_caps)?;
                lookup.push(inner.into());
            }
            AxiomInst::Token { .. } => {}
        }
    }
    let res = translate_val(ctxt, &lookup, &recipe.res).as_bool()?;
    let body = if assumes.is_empty() {
        res
    } else {
        Bool::and(&assumes).implies(&res)
    };
    // A quantifier that binds only types (a generic axiom's root, see
    // `vmir::Forall::ty_binders`) is, at ground `tys`, just its body: there is
    // nothing left to quantify over, and its triggers (made of `Wild`s) only
    // ever chose the type arguments.
    if bounds.is_empty() {
        return Some(body);
    }

    // One multi-pattern per trigger group; the groups are alternatives. MBQI is
    // off, so these are the only way Z3 instantiates the quantifier.
    let weight = if table.is_coll_axiom(rid) {
        COLL_AXIOM_WEIGHT
    } else {
        0
    };
    // Named after the recipe and its type arguments, for Z3's
    // `smt.qi.profile`; the skolem name is required but unused (a `forall`).
    let name = if tys.is_empty() {
        format!("forall#{}", rid.0)
    } else {
        format!("forall#{}<{}>", rid.0, tys.iter().join(","))
    };
    let quantifier = |bounds: &[Dynamic], patterns: &[z3::Pattern]| {
        let pattern_refs: Vec<&z3::Pattern> = patterns.iter().collect();
        let bound_refs: Vec<&dyn Ast> = bounds.iter().map(|b| b as &dyn Ast).collect();
        z3::ast::quantifier_const(
            true,
            weight,
            name.as_str(),
            format!("{name}!sk").as_str(),
            &bound_refs,
            &pattern_refs,
            &[],
            &body,
        )
    };
    let mut groups = Vec::with_capacity(recipe.groups.len());
    for (g, group) in recipe.groups.iter().enumerate() {
        let mut wilds = Vec::new();
        let prefix = format!("q{}@g{g}", rid.0);
        let terms: Vec<Dynamic> = group
            .iter()
            // A true-trigger is an ordinary pattern here: the body keeps its
            // implication, so Z3 needs no restriction to stay exact.
            .map(|t| trigger_to_z3(ctxt, &t.term, tys, caps, &bounds, &prefix, &mut wilds))
            .collect::<Option<_>>()?;
        let refs: Vec<&dyn Ast> = terms.iter().map(|t| t as &dyn Ast).collect();
        groups.push((z3::Pattern::new(&refs), wilds));
    }
    if groups.iter().all(|(_, wilds)| wilds.is_empty()) {
        let patterns: Vec<z3::Pattern> = groups.into_iter().map(|(p, _)| p).collect();
        return Some(quantifier(&bounds, &patterns));
    }
    // A group with a `Wild` binds it to a variable of its own, which every
    // pattern of the quantifier would have to mention: one quantifier per
    // group, all over the same body (the extra variables occur in none).
    let per_group: Vec<Bool> = groups
        .into_iter()
        .map(|(pattern, wilds)| {
            let bounds: Vec<Dynamic> = bounds.iter().chain(&wilds).cloned().collect();
            quantifier(&bounds, &[pattern])
        })
        .collect();
    Some(Bool::and(&per_group))
}

/// A trigger term over the quantifier's captures and binders, at its type
/// arguments `tys`.
/// A `Wild` argument of an application becomes a fresh variable named after
/// `prefix`, pushed onto `wilds` for the quantifier to bind.
fn trigger_to_z3(
    ctxt: &mut VerifyContext,
    term: &PreparedTerm,
    tys: &[Type],
    caps: &[Dynamic],
    bounds: &[Dynamic],
    prefix: &str,
    wilds: &mut Vec<Dynamic>,
) -> Option<Dynamic> {
    match term {
        PreparedTerm::Bound(i) => Some(bounds[*i].clone()),
        PreparedTerm::Capture(i) => Some(caps[*i].clone()),
        PreparedTerm::Lit(lit) => Some(literal_to_z3(ctxt, lit)),
        PreparedTerm::Wild => {
            unreachable!("a `Wild` occurs only in a quantifier without value binders")
        }
        PreparedTerm::App { head, args } => {
            // The parameter types, for a `Wild` argument's variable.
            let params = match head {
                TermHead::Func { func, type_args } if args.contains(&PreparedTerm::Wild) => {
                    let type_args: Vec<Type> =
                        type_args.iter().map(|t| t.subst_generics(tys)).collect();
                    param_types(ctxt, func, &type_args)
                }
                _ => Vec::new(),
            };
            let args: Vec<Dynamic> = args
                .iter()
                .enumerate()
                .map(|(i, a)| match a {
                    PreparedTerm::Wild => {
                        let s = sort(ctxt, params.get(i)?);
                        let w = Dynamic::new_const(format!("{prefix}@w{}", wilds.len()), &s);
                        wilds.push(w.clone());
                        Some(w)
                    }
                    a => trigger_to_z3(ctxt, a, tys, caps, bounds, prefix, wilds),
                })
                .collect::<Option<_>>()?;
            let ty = |t: &Type| t.subst_generics(tys);
            match head {
                TermHead::Func { func, type_args } => {
                    let type_args: Vec<Type> = type_args.iter().map(ty).collect();
                    apply_function_checked(ctxt, func, &type_args, &args)
                }
                TermHead::Coll(coll_tys, op) => {
                    let coll_tys: Vec<Type> = coll_tys.iter().map(ty).collect();
                    coll_to_z3_checked(ctxt, &coll_tys, *op, &args)
                }
                TermHead::CollLit(kind, elem_ty) => match &args[..] {
                    [elem] => coll_unit_checked(ctxt, *kind, &ty(elem_ty), elem),
                    _ => None,
                },
            }
        }
    }
}

// the type build by heads constructor at instantiation typs
fn adt_type(ctxt: &VerifyContext, head: MemberId, tys: &[Type]) -> Type {
    if head == BUILTIN_OPTION_HEAD {
        return Type::Option(Box::new(tys[0].clone()));
    }

    match &ctxt.decls[head] {
        vmir::Declaration::Adt(_) => Type::Domain(head, tys.into()),
        vmir::Declaration::Resource(_) => Type::Snap(head),
        _ => unreachable!("an ADT head is an ADT, a predicate (snapshot), or Option"),
    }
}

fn field_types(ctxt: &VerifyContext, head: MemberId, variant: usize, tys: &[Type]) -> Vec<Type> {
    if head == BUILTIN_OPTION_HEAD {
        return if variant == 0 {
            vec![tys[0].clone()]
        } else {
            vec![]
        }; // Some(T) / None
    }
    match &ctxt.decls[head] {
        vmir::Declaration::Adt(adt) => adt.variants[variant]
            .field_types
            .iter()
            .map(|t| t.subst_generics(tys))
            .collect(),
        vmir::Declaration::Resource(r) => r
            .derive_snapshot()
            .expect("snapshot of a resource that is not self-framed")
            .variants[variant]
            .field_types
            .clone(),
        _ => unreachable!("an ADT head is an ADT, a predicate (snapshot), or Option"),
    }
}
/// `f[tys](args)` as an application of the uninterpreted Z3 function
/// `fn{f}<tys>` with signature `params -> ret`. The name carries the type
/// arguments because one `FuncId` serves every instantiation
/// (translation.typ, "Function applications").
fn uninterpreted_app(
    ctxt: &mut VerifyContext,
    f: FuncId,
    tys: &[Type],
    params: &[Type],
    ret: &Type,
    args: &[Dynamic],
) -> Dynamic {
    assert_eq!(
        params.len(),
        args.len(),
        "arity mismatch applying fn{}",
        f.0
    );

    let domain: Vec<Sort> = params.iter().map(|t| sort(ctxt, t)).collect();
    let arg_refs: Vec<&dyn Ast> = args.iter().map(|a| a as &dyn Ast).collect();
    if let Some(decl) = ctxt
        .z3translator
        .func_cache
        .get(&f)
        .and_then(|m| m.get(tys))
    {
        decl.apply(&arg_refs)
    } else {
        let range = sort(ctxt, ret);
        let name = if tys.is_empty() {
            format!("fn{}", f.0)
        } else {
            format!("fn{}<{}>", f.0, tys.iter().join(","))
        };
        let domain_refs: Vec<&Sort> = domain.iter().collect();
        let func_decl = FuncDecl::new(name, &domain_refs, &range);
        let res = func_decl.apply(&arg_refs);
        ctxt.z3translator
            .func_cache
            .entry(f)
            .or_default()
            .insert(tys.into(), func_decl);
        res
    }
}

/// The parameter types of `f` at instantiation `tys`: the sorts its arguments
/// must have when passed to [`apply_function`].
fn param_types(ctxt: &VerifyContext, f_id: &FuncId, ty: &[Type]) -> Vec<Type> {
    match ctxt.alloc.kind(f_id) {
        FuncKind::Decl(m) | FuncKind::Limited(m) | FuncKind::PreToken(m) => {
            ctxt.function_signature(m, ty).0
        }
        FuncKind::Cons { head, variant } => field_types(ctxt, head, variant, ty),
        FuncKind::Proj { head, .. } | FuncKind::IsVariant { head, .. } => {
            vec![adt_type(ctxt, head, ty)]
        }
        FuncKind::Skolem(i) => ctxt.alloc.skolem_signature(i, ty).0,
    }
}

/// `⟦f[ty](args)⟧` for e-class arguments: each class read at its parameter's
/// sort, then [`apply_function`].
fn translate_function(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Id],
) -> Dynamic {
    let params = param_types(ctxt, f_id, ty);
    let args: Vec<Dynamic> = args
        .iter()
        .zip(&params)
        .map(|(arg, ty)| {
            let s = sort(ctxt, ty);
            class_const_given_sort(ctxt, *arg, &s)
        })
        .collect();
    apply_function(ctxt, f_id, ty, &args)
}

/// [`apply_function`] for arguments built inside a quantifier body, whose sorts
/// come from the terms themselves. `None` when one does not match the parameter
/// it is passed to: Z3 rejects that application outright, and dropping the fact
/// is sound.
fn apply_function_checked(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Dynamic],
) -> Option<Dynamic> {
    let params = param_types(ctxt, f_id, ty);
    if !sorts_fit(ctxt, &params, args) {
        return None;
    }
    Some(apply_function(ctxt, f_id, ty, args))
}

/// `f[ty](args)` over arguments already translated to their parameter sorts.
fn apply_function(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Dynamic],
) -> Dynamic {
    let function_type = ctxt.alloc.kind(f_id);

    match function_type {
        // A function, a domain function, or a field/predicate address
        // or a resource function
        // function: all are `vmir::Function`s.
        FuncKind::Decl(id) => {
            let (params, ret) = ctxt.function_signature(id, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
        // ADT construction
        FuncKind::Cons { variant, head } => {
            let adt_ty = adt_type(ctxt, head, ty);
            let field_refs = args
                .iter()
                .map(|f| f as &dyn Ast)
                .collect::<Vec<&dyn Ast>>();

            sort(ctxt, &adt_ty); // builds and caches the datatype
            ctxt.z3translator.adts[&adt_ty].variants[variant]
                .constructor
                .apply(&field_refs)
        }
        // ADT projection
        FuncKind::Proj {
            head,
            variant,
            field,
        } => {
            let adt_ty = adt_type(ctxt, head, ty);
            sort(ctxt, &adt_ty); // builds and caches the datatype
            ctxt.z3translator.adts[&adt_ty].variants[variant].accessors[field].apply(&[&args[0]])
        }
        // ADT tester `Adt::Ctor?`: the datatype's own recognizer for `variant`.
        FuncKind::IsVariant { head, variant } => {
            let adt_ty = adt_type(ctxt, head, ty);
            sort(ctxt, &adt_ty); // builds and caches the datatype
            ctxt.z3translator.adts[&adt_ty].variants[variant]
                .tester
                .apply(&[&args[0]])
        }
        // `f#lim`: same signature as `f`, only the id (and so the name) differs.
        // `f(x) == f#lim(x)` reaches Z3 only where the e-graph already has it.
        FuncKind::Limited(func) => {
            let (params, ret) = ctxt.function_signature(func, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
        // `f%pre`: over `f`'s own parameters, returning `Bool`.
        FuncKind::PreToken(func) => {
            let (params, _) = ctxt.function_signature(func, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &Type::Bool, args)
        }
        // A skolem function is uninterpreted: its axioms reach Z3 only as the
        // ground facts the e-graph instantiated.
        FuncKind::Skolem(i) => {
            let (params, ret) = ctxt.alloc.skolem_signature(i, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
    }
}

/// A datatype's declaration before Z3 sees it: the builder name and, per
/// constructor, its name and its `(accessor name, field type)`s.
struct DatatypeShape {
    name: String,
    variants: Vec<(String, Vec<(String, Type)>)>,
}

/// The shape of `ty` if it is a datatype (an ADT, a snapshot, or `Option`);
/// `None` for every other sort.
fn datatype_shape(ctxt: &VerifyContext, ty: &Type) -> Option<DatatypeShape> {
    let interner = ctxt.interner;
    let (adt, args): (Cow<vmir::Adt>, &[Type]) = match ty {
        Type::Option(inner) => {
            let name = format!("adt@{ty}"); // `adt@Option<Int>`
            return Some(DatatypeShape {
                variants: vec![
                    (
                        format!("{name}.Some"),
                        vec![(format!("{name}.Some.0"), (**inner).clone())],
                    ),
                    (format!("{name}.None"), vec![]),
                ],
                name,
            });
        }
        Type::Domain(id, args) => match &ctxt.decls[*id] {
            vmir::Declaration::Adt(a) => (Cow::Borrowed(a), &args[..]),
            _ => return None,
        },
        Type::Snap(id) => match &ctxt.decls[*id] {
            vmir::Declaration::Resource(r) => (
                Cow::Owned(r.derive_snapshot().expect("adt of resource")),
                &[],
            ),
            _ => unreachable!("snapshot can only be taken from resources."),
        },
        _ => return None,
    };
    let base = format!("adt@{}", interner.resolve(&adt.name));
    let name = if args.is_empty() {
        base
    } else {
        format!("{base}<{}>", args.iter().join(","))
    };
    let mut variants = Vec::new();
    for (v, variant) in adt.variants.iter().enumerate() {
        let ctor = match variant.name {
            Some(n) => format!("{name}.{}", interner.resolve(&n)),
            None => format!("{name}#{v}"),
        };
        let fields = variant
            .field_types
            .iter()
            .enumerate()
            .map(|(i, field)| (format!("{ctor}.{i}"), field.subst_generics(args)))
            .collect();
        variants.push((ctor, fields));
    }
    Some(DatatypeShape { name, variants })
}

/// The Z3 datatype for `ty`, declared on first use.
pub(crate) fn datatype<'c>(ctxt: &'c mut VerifyContext, ty: &Type) -> &'c DatatypeSort {
    if !ctxt.z3translator.adts.contains_key(ty) {
        declare_datatypes(ctxt, ty);
    }
    &ctxt.z3translator.adts[ty]
}

/// Declare `root` together with every not-yet-declared datatype reachable from
/// it through constructor fields, in one `create_datatypes` call. Inside the
/// group a field refers to another member by name, so recursion through another
/// datatype (a snapshot holding `Option` of itself, mutually recursive ADTs)
/// never needs a sort that does not exist yet.
fn declare_datatypes(ctxt: &mut VerifyContext, root: &Type) {
    let mut group: HashMap<Type, DatatypeShape> = HashMap::default();
    let mut pending = vec![root.clone()];
    while let Some(ty) = pending.pop() {
        if group.contains_key(&ty) || ctxt.z3translator.adts.contains_key(&ty) {
            continue;
        }
        let Some(shape) = datatype_shape(ctxt, &ty) else {
            continue;
        };
        for (_, fields) in &shape.variants {
            pending.extend(fields.iter().map(|(_, field)| field.clone()));
        }
        group.insert(ty, shape);
    }

    // A field outside the group is not a datatype or is already declared, so
    // `sort` on it never comes back here.
    let mut builders = Vec::new();
    for shape in group.values() {
        let mut builder = DatatypeBuilder::new(shape.name.as_str());
        for (ctor, fields) in &shape.variants {
            let mut accs = Vec::new();
            for (acc, field) in fields {
                accs.push((
                    acc.as_str(),
                    match group.get(field) {
                        Some(member) => DatatypeAccessor::datatype(member.name.as_str()),
                        None => DatatypeAccessor::sort(sort(ctxt, field)),
                    },
                ));
            }
            builder = builder.variant(ctor, accs);
        }
        builders.push(builder);
    }

    // `create_datatypes` returns the sorts in builder order.
    for (ty, dt) in group.into_keys().zip(create_datatypes(builders)) {
        ctxt.z3translator.adts.insert(ty, dt);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Z3 only warns on stderr about a parameter it does not know, so check
    /// that every one of Silicon's options took.
    #[test]
    fn silicon_params_are_set() {
        set_silicon_params();
        for (k, v) in SILICON_PARAMS {
            assert_eq!(z3::get_global_param(k).as_deref(), Some(*v), "{k}");
        }
    }
}
