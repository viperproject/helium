//! The SMT rung: the last tier of the prover, after every e-graph tier failed.
//!
//! This is the Helium side, what a goal, an e-graph and a quantifier recipe say
//! as SMT-LIB terms. How a solver is talked to is `verify::smt`'s business,
//! which knows nothing of Helium; everything here goes through its
//! [`Solver`] trait, except for [`new_solver`], which picks the solver.

use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use itertools::Itertools;

use crate::verify::context::VerifyContext;
use crate::verify::func_registry::{BUILTIN_OPTION_HEAD, FuncKind};
use crate::verify::quant::RecipeTable;
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, TermHead};
use crate::verify::smt::{
    Binder, ConstructorDec, DatatypeDec, Declaration, FunctionDec, Op, Quantifier, Solver, Sort,
    Symbol, Term, z3,
};
use crate::verify::stats;
use crate::vmir::{BinOp, CollKind, CollOp, Literal, MemberId, Polarity, Type, Val};
use crate::{HashMap, vmir};
use egg::Id;
use std::borrow::Cow;

pub(crate) mod log;

/// A term with its sort, which a [`Term`] does not know.
#[derive(Clone, Debug)]
struct Expr {
    term: Term,
    sort: Sort,
}

impl Expr {
    fn new(term: Term, sort: Sort) -> Self {
        Self { term, sort }
    }

    fn bool(term: Term) -> Self {
        Self::new(term, Sort::Bool)
    }

    /// `self == other`. Panics if their sorts differ.
    fn eq(&self, other: &Expr) -> Term {
        assert_eq!(self.sort, other.sort, "{} == {}", self.term, other.term);
        Term::op(Op::Eq, [self.term.clone(), other.term.clone()])
    }

    /// The term if its sort is `sort`.
    fn of_sort(self, sort: &Sort) -> Option<Term> {
        (self.sort == *sort).then_some(self.term)
    }
}

/// `f(args)`, of sort `ret`.
fn app(f: &Symbol, args: &[Expr], ret: &Sort) -> Expr {
    let args: Vec<Term> = args.iter().map(|a| a.term.clone()).collect();
    Expr::new(Term::app(f.clone(), args), ret.clone())
}

/// A declared function and its return sort.
#[derive(Clone)]
struct FunDecl {
    name: Symbol,
    ret: Sort,
}

/// The translator's caches, kept in `VerifyContext::smt` so sorts and
/// datatypes are declared once per context. The translation itself is the free
/// functions below, which reach these through the context.
pub(crate) struct SmtTranslation {
    sorts: HashMap<Type, Sort>,
    adts: HashMap<Type, DatatypeDec>,
    class_types: HashMap<Id, Type>,
    func_cache: HashMap<FuncId, HashMap<Box<[Type]>, FunDecl>>,
    /// The collection functions declared so far, by element type (see
    /// `coll_apply`).
    coll_funcs: HashMap<(CollFn, Box<[Type]>), FunDecl>,
    /// Every uninterpreted sort declared to the solver. Two types can share
    /// one: an address sort's name leaves out its bound.
    declared_sorts: crate::dhash::HashSet<Symbol>,
    /// Every function and constant declared to the solver, with its signature
    /// (see [`SmtTranslation::declare_fun`]).
    declared_funs: HashMap<Symbol, (Vec<Sort>, Sort)>,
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
    /// The queries the solver failed on the current facts ([`FailedQueries`]).
    failed: FailedQueries,
    /// The constant `c_{id}` at the class's sort of every id that has had
    /// one, by id index (see [`class_const_given_sort`]): made once per id
    /// rather than per use. An entry also records that facts may mention the
    /// id, which decides whether a later merge of it has to reach the solver
    /// (see [`sync_facts`]).
    consts: Vec<Option<Expr>>,
    pub(crate) solver: Box<dyn Solver>,
}

/// A query the solver failed: its goal's class and its path condition (cube included),
/// each by canonical class.
pub(crate) type QueryKey = (Id, Box<[(Id, Polarity)]>);

/// The queries the solver failed on the facts it has now, so the same query is not
/// sent again until the facts change.
///
/// Only unions, quantifiers and axiom instances change what the facts say: a
/// new node only defines a fresh class constant (`c == f(..)`), which any model
/// extends to, so it cannot turn a satisfiable query unsatisfiable. The
/// generation counts those; the set is dropped whenever it moves. A new node
/// can still give the solver's instantiation a term to match where none was, so a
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

impl SmtTranslation {
    /// What the facts say, up to new term definitions (see [`FailedQueries`]).
    fn fact_generation(&self) -> (usize, usize, usize) {
        (
            self.max_merges_is,
            self.program_foralls.len(),
            self.coll_axiom_instances.len(),
        )
    }

    /// Whether the solver already failed `key` on the current facts. Call after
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

    /// Record that the solver failed `key` on the current facts.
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

impl SmtTranslation {
    /// Empty caches and a solver limited to `rlimit` units per check.
    pub(crate) fn new(rlimit: u32) -> Self {
        Self {
            sorts: HashMap::default(),
            adts: HashMap::default(),
            class_types: HashMap::default(),
            func_cache: HashMap::default(),
            coll_funcs: HashMap::default(),
            declared_sorts: Default::default(),
            declared_funs: HashMap::default(),
            unique_sorts: HashMap::default(),
            unique_sorts_asserted: Default::default(),
            max_node_id: 0,
            max_merges_is: 0,
            program_foralls: vec![],
            coll_axiom_nodes: vec![],
            coll_axiom_instances: Default::default(),
            failed: FailedQueries::default(),
            consts: Vec::new(),
            solver: new_solver(rlimit),
        }
    }

    /// The uninterpreted sort `name`, declared on first use.
    fn uninterpreted_sort(&mut self, name: String) -> Sort {
        let name = Symbol::from(name);
        if self.declared_sorts.insert(name.clone()) {
            self.solver.declare(&Declaration::Sort(name.clone()));
        }
        Sort::Named(name)
    }

    /// The function `name` with this signature, declared on first use.
    ///
    /// A name says which function is meant only together with its signature: a
    /// class id is reused at another sort once a throwaway graph is gone (see
    /// [`leave_scratch`]), and a class can be read at a sort that is not its
    /// own (see [`class_const_given_sort`]). Declarations outlive the solver
    /// scope, so a name taken with another signature gets a `'` appended.
    fn declare_fun(&mut self, name: String, params: Vec<Sort>, ret: &Sort) -> FunDecl {
        let mut name = Symbol::from(name);
        while let Some((old_params, old_ret)) = self.declared_funs.get(&name) {
            if *old_params == params && old_ret == ret {
                return FunDecl {
                    name,
                    ret: ret.clone(),
                };
            }
            name = Symbol::from(format!("{}'", name.as_str()));
        }
        self.solver.declare(&Declaration::Fun(FunctionDec {
            name: name.clone(),
            params: params.clone(),
            ret: ret.clone(),
        }));
        self.declared_funs
            .insert(name.clone(), (params, ret.clone()));
        FunDecl {
            name,
            ret: ret.clone(),
        }
    }

    /// The constant `name` at `sort`, declared on first use.
    fn constant(&mut self, name: String, sort: &Sort) -> Expr {
        let decl = self.declare_fun(name, vec![], sort);
        app(&decl.name, &[], sort)
    }

    /// Assert `fact`, timed as `z3_timing.assert` and counted as a fact.
    pub(crate) fn assert(&mut self, fact: &Term) {
        let t = std::time::Instant::now();
        self.solver.assert(fact);
        stats::bump(|s| {
            s.z3_timing.0.assert += t.elapsed().as_secs_f64();
            s.z3_timing.0.facts += 1;
        });
    }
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
    ONCE.call_once(|| z3::set_global_params(SILICON_PARAMS));
}

/// The solver one context keeps for all its queries; its creation is counted as
/// `z3_timing.init`.
///
/// Every check is limited to `rlimit` resource units (`z3.rlimit` in
/// [`crate::config`]). The persistent solver can get stuck on one query for
/// minutes; running out of units ends it as `unknown`, which the rung treats as
/// "not proven". Unlike a timeout, the limit gives the same verdict on every
/// machine. Z3 applies `rlimit` to each check, although its `rlimit count`
/// statistic keeps running over the solver's life.
fn new_solver(rlimit: u32) -> Box<dyn Solver> {
    let t = std::time::Instant::now();
    set_silicon_params();
    let solver = Box::new(z3::Z3Solver::new(rlimit));
    stats::bump(|s| s.z3_timing.0.init += t.elapsed().as_secs_f64());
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
/// again once the live graph is back, for different terms. Everything the solver
/// learns about them has to go with the clone; that the constants stay declared
/// says nothing about them.
pub(crate) fn enter_scratch(ctxt: &mut VerifyContext) -> ScratchScope {
    ctxt.smt.solver.push(1);
    ctxt.smt.failed = FailedQueries::default();
    let tr = &ctxt.smt;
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

/// Drop what the solver learned on the throwaway graph: its facts (`pop`), the
/// watermarks past the live graph, and the sorts and constants cached for its
/// ids (a reused id may name a term of another sort). The
/// quantifier lists and the asserted axiom instances go back to the live
/// graph's: the clone's ids are reused, and an instance asserted inside the
/// scope was popped with it.
pub(crate) fn leave_scratch(ctxt: &mut VerifyContext, scope: ScratchScope) {
    let tr = &mut ctxt.smt;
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

/// The type of e-class `id` (translation.typ, "Class sorts"), or `None` when no
/// node of the class has a certain type. Unlike `types::infer_type` this never
/// guesses: without a sort the class cannot be declared, so its facts are
/// left out instead.
///
/// Cached per canonical id. Only `Some` is cached: a type survives merges,
/// "unknown" may not.
fn class_type(ctxt: &mut VerifyContext, id: Id) -> Option<Type> {
    // Take the cache out so `ctxt` can be borrowed immutably (and the class's
    // nodes iterated in place) while the cache is filled.
    let mut cache = std::mem::take(&mut ctxt.smt.class_types);
    let ty = cached_class_type(ctxt, &mut cache, &mut Vec::new(), id);
    ctxt.smt.class_types = cache;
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
/// leaving out an assumption only weakens what the solver knows, so it stays sound.
///
/// Every fact is stated over the current roots, so of the merges since the
/// last sync only those whose absorbed id the solver may have seen need to
/// reach it: those get `c_absorbed == c_root`. The constant of an id absorbed
/// before any fact mentioned it occurs in no fact, and never will (`find`
/// skips it from now on), so an equation for it would say nothing. On the
/// benchmarks that is nearly every merge, a third of all facts.
pub(crate) fn sync_facts(ctxt: &mut VerifyContext) {
    assert_global_unique_sorts(ctxt);
    let start = ctxt.smt.max_node_id;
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
            let tr = &mut ctxt.smt;
            if coll_axiom {
                tr.coll_axiom_nodes.push(i);
            } else {
                tr.program_foralls.push(i);
            }
            continue;
        }
        let Some(expr) = symbol_to_smt(ctxt, &node) else {
            eprintln!(
                "[smt] warning: an operand of `{node}` has no certain type; dropping its fact"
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
            eprintln!("[smt] warning: could not create the class_const for {class}");
            continue;
        };
        ctxt.smt.assert(&c.eq(&expr));
    }
    ctxt.smt.max_node_id = end;

    // The node facts above made constants for current roots only, so an
    // absorbed id with a constant got it before this sync, or from a query
    // since (goal, path condition, retry), and facts may mention it. Linked
    // to its root now rather than to its absorber, so a chain of merges since
    // the last sync needs no constants for the ids in between.
    let start = ctxt.smt.max_merges_is;
    let end = ctxt.egraph.union_log().len();
    for i in start..end {
        let (_, absorbed) = ctxt.egraph.union_log()[i];
        let Some(Some(c_absorbed)) = ctxt.smt.consts.get(usize::from(absorbed)).cloned() else {
            continue;
        };
        let c_root = class_const_given_sort(ctxt, absorbed, &c_absorbed.sort);
        ctxt.smt.assert(&c_absorbed.eq(&c_root));
    }
    ctxt.smt.max_merges_is = end;
    instantiate_coll_axioms(ctxt);
}

/// A sort's unique constants: the enumeration `Unique@T`, one nullary
/// constructor per unique constant of sort `T`, and the tag function
/// `unique@T: T -> Unique@T`.
struct UniqueSort {
    tag: FunDecl,
    enumeration: DatatypeDec,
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
/// every unit vacuous). Asserted here, in the solver only, rather than by adding the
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
    if ctxt.smt.unique_sorts_asserted.contains(ty) {
        return;
    }
    if !ctxt.smt.unique_sorts.contains_key(ty) {
        let members = unique_members(ctxt, ty);
        assert!(!members.is_empty(), "no unique constant has sort {ty}");
        let mut constructors = Vec::with_capacity(members.len());
        for (f, _) in &members {
            let FuncKind::Decl(member) = ctxt.alloc.kind(f) else {
                unreachable!("checked by `unique_members`")
            };
            let name = ctxt
                .interner
                .resolve(&ctxt.decls[member].name())
                .to_string();
            let name = format!("Unique@{ty}::{name}#{}", f.0);
            constructors.push(ConstructorDec::nullary(name));
        }
        let enumeration = DatatypeDec::new(format!("Unique@{ty}"), constructors);
        ctxt.smt
            .solver
            .declare(&Declaration::Datatypes(vec![enumeration.clone()]));
        let domain = sort(ctxt, ty);
        let ret = Sort::Named(enumeration.name.clone());
        let tag = ctxt
            .smt
            .declare_fun(format!("unique@{ty}"), vec![domain], &ret);
        ctxt.smt.unique_sorts.insert(
            ty.clone(),
            UniqueSort {
                tag,
                enumeration,
                members,
            },
        );
    }
    let members = ctxt.smt.unique_sorts[ty].members.clone();
    for (i, (f, tys)) in members.iter().enumerate() {
        let constant = apply_function(ctxt, f, tys, &[]);
        let unique = &ctxt.smt.unique_sorts[ty];
        let member = &unique.enumeration.constructors[i].name;
        let fact = app(&unique.tag.name, &[constant], &unique.tag.ret).eq(&app(
            member,
            &[],
            &unique.tag.ret,
        ));
        ctxt.smt.assert(&fact);
    }
    ctxt.smt.unique_sorts_asserted.insert(ty.clone());
}

/// Assert each collection axiom at every type it has not been asserted at yet
/// among those [`forall_type_args`] finds. The axioms are all the solver knows about
/// collections (see `coll_apply`), so they are asserted for good, unlike a
/// program's quantifiers. A new element type shows up as the translation
/// meets it, so every sync looks again.
fn instantiate_coll_axioms(ctxt: &mut VerifyContext) {
    for i in ctxt.smt.coll_axiom_nodes.clone() {
        for tys in forall_type_args(ctxt, i) {
            let key = (i, tys);
            if ctxt.smt.coll_axiom_instances.contains(&key) {
                continue;
            }
            if let Some(fact) = forall_fact(ctxt, i, &key.1) {
                ctxt.smt.assert(&fact);
            }
            ctxt.smt.coll_axiom_instances.insert(key);
        }
    }
}

/// Whether the context has a program quantifier for [`assert_program_foralls`].
pub(crate) fn has_program_foralls(ctxt: &VerifyContext) -> bool {
    !ctxt.smt.program_foralls.is_empty()
}

/// Assert every program quantifier, at every type [`forall_type_args`] finds:
/// the retry of a query the solver failed without them. The caller opens a
/// solver scope first and closes it after the query, so a quantifier that
/// loops costs only the queries that needed it.
pub(crate) fn assert_program_foralls(ctxt: &mut VerifyContext) {
    for i in ctxt.smt.program_foralls.clone() {
        for tys in forall_type_args(ctxt, i) {
            if let Some(fact) = forall_fact(ctxt, i, &tys) {
                ctxt.smt.assert(&fact);
            }
        }
    }
}

/// `c == ∀…` for the `Forall` node with index `i` at the ground type
/// arguments `tys`, its class constant `c`. `None`, with a warning, when the
/// quantifier does not translate (see [`forall_to_smt`]).
fn forall_fact(ctxt: &mut VerifyContext, i: usize, tys: &[Type]) -> Option<Term> {
    let id = Id::from(i);
    let Symbolic::Forall(rid, _, caps) = ctxt.egraph.id_to_node(id).clone() else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    let Some(q) = forall_to_smt(ctxt, rid, tys, &caps) else {
        eprintln!(
            "[smt] warning: forall#{} does not translate; dropping it",
            rid.0
        );
        return None;
    };
    let class = ctxt.egraph.find(id);
    Some(class_const(ctxt, class)?.eq(&Expr::bool(q)))
}

/// The ground type arguments to instantiate the `Forall` node with index `i`
/// at: its own payload when that is ground, and otherwise every completion of
/// it under which one of the quantifier's type patterns names a type the
/// translation has met, which are the only types a solver could match its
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
        for ty in ctxt.smt.sorts.keys() {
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
        let Some(insts) = ctxt.smt.func_cache.get(f) else {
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

/// What `pc |- goal` asks the solver to refute: the path condition's literals
/// and the negated goal.
pub(crate) fn build_query(ctxt: &mut VerifyContext, goal: Id, pc: &[(Id, Polarity)]) -> Vec<Term> {
    pc.iter()
        .chain([&(goal, Polarity::Negative)])
        .map(|(id, polarity)| {
            let c = class_const_given_sort(ctxt, *id, &Sort::Bool).term;
            match polarity {
                Polarity::Positive => c,
                Polarity::Negative => Term::op(Op::Not, [c]),
            }
        })
        .collect()
}

/// The constant `c_{r}` of `id`'s current root `r`, at `sort`. At the class's
/// sort it is made on first use and cached in [`SmtTranslation::consts`].
///
/// A caller may ask at another sort: an operand is read at its parameter's
/// sort, and a parameter type can be wrong where it was inferred
/// (`types::infer_type` keeps one return type per generic function, so a
/// spread map minted over `Option<Vmap>.value` takes a snapshot). That gets a
/// constant of its own, never cached: a different constant (see
/// [`SmtTranslation::declare_fun`]), so the fact it is in says nothing about
/// the class. Weaker, still sound. So does a class without a certain sort,
/// whose merges never reached the solver either.
fn class_const_given_sort(ctxt: &mut VerifyContext, id: Id, sort: &Sort) -> Expr {
    let root = ctxt.egraph.find(id);
    let i = usize::from(root);
    if let Some(Some(c)) = ctxt.smt.consts.get(i)
        && c.sort == *sort
    {
        return c.clone();
    }
    let c = ctxt.smt.constant(format!("c_{root}"), sort);
    let cached = ctxt.smt.consts.get(i).is_some_and(Option::is_some);
    if !cached && class_type(ctxt, root).is_some_and(|ty| self::sort(ctxt, &ty) == *sort) {
        let consts = &mut ctxt.smt.consts;
        if consts.len() <= i {
            consts.resize(i + 1, None);
        }
        consts[i] = Some(c.clone());
    }
    c
}

/// `None` when the class's type is not certain (see [`class_type`]).
fn class_const(ctxt: &mut VerifyContext, id: Id) -> Option<Expr> {
    let typ = class_type(ctxt, id)?;
    let sort = sort(ctxt, &typ);
    Some(class_const_given_sort(ctxt, id, &sort))
}

fn sort(ctxt: &mut VerifyContext, ty: &Type) -> Sort {
    if let Some(s) = ctxt.smt.sorts.get(ty) {
        return s.clone();
    }
    // Copy the `&'a` references out, so what they point to is not borrowed
    // through `ctxt` while `ctxt` is passed on mutably.
    let (decls, interner) = (ctxt.decls, ctxt.interner);
    let sort = match ty {
        Type::Int => Sort::Int,
        Type::Bool => Sort::Bool,
        Type::Real => Sort::Real,
        Type::Ref => ctxt.smt.uninterpreted_sort("Ref".into()),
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
                let name = format!("dom@{}{args}", interner.resolve(&d.name));
                ctxt.smt.uninterpreted_sort(name)
            }
            vmir::Declaration::Adt(_) => Sort::Named(datatype(ctxt, ty).name.clone()),
            _ => unreachable!("Type::Domain must name a domain or an ADT"),
        },
        Type::Snap(_) | Type::Option(_) => Sort::Named(datatype(ctxt, ty).name.clone()),
        // `addr@[g] T` (translation.typ). The bound is not part of the name: the
        // group already fixes it (fields are 1/1, predicates unbounded).
        Type::Addr { group, value, .. } => {
            let name = format!("addr@[{}] {value}", ctxt.groups.resolve(group));
            ctxt.smt.uninterpreted_sort(name)
        }
        Type::Generic(_) => unreachable!("generics are currently not supported"),
        // Uninterpreted, as are its operations (see `coll_apply`).
        Type::Coll(..) => ctxt.smt.uninterpreted_sort(ty.to_string()),
        Type::ValueMap(t) => ctxt.smt.uninterpreted_sort(format!("vmap@[{t}]")),
    };
    ctxt.smt.sorts.insert(ty.clone(), sort.clone());
    sort
}

/// `⟦symbol⟧`, or `None` when an operand's sort is not certain.
fn symbol_to_smt(ctxt: &mut VerifyContext, symbol: &Symbolic) -> Option<Expr> {
    Some(match symbol {
        Symbolic::Fresh(i) => {
            let ty = ctxt.fresh_types.get(i)?.clone();
            let sort = sort(ctxt, &ty);
            ctxt.smt.constant(format!("fresh{i}"), &sort)
        }
        Symbolic::Lit(literal) => literal_to_smt(ctxt, literal),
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
            binary(*op, l, r).expect("both operands were read at the operator's sort")
        }
        Symbolic::Ite([cond, then, els]) => {
            let then_ty = class_type(ctxt, *then).or_else(|| class_type(ctxt, *els))?;
            let sort = sort(ctxt, &then_ty);
            let cond = class_const_given_sort(ctxt, *cond, &Sort::Bool);
            let then = class_const_given_sort(ctxt, *then, &sort);
            let els = class_const_given_sort(ctxt, *els, &sort);
            ite(cond, then, els).expect("the branches were read at one sort")
        }
        Symbolic::FuncApp(id, ty, args) => translate_function(ctxt, id, ty, args),
        Symbolic::RealCast(id) => {
            to_real(class_const(ctxt, *id)?).expect("a cast to Real is of an Int")
        }
        Symbolic::Forall(..) => {
            unreachable!("a quantifier is asserted per instance (`forall_fact`)")
        }
        Symbolic::Coll(tys, op, args) => {
            // Each operand read at the sort the operation takes it at.
            let params = op.operand_types(tys);
            let args: Vec<Expr> = args
                .iter()
                .zip(&params)
                .map(|(arg, ty)| {
                    let s = sort(ctxt, ty);
                    class_const_given_sort(ctxt, *arg, &s)
                })
                .collect();
            coll_to_smt(ctxt, tys, *op, &args)
        }
        Symbolic::CollLit(kind, elem_ty, elem) => {
            let s = sort(ctxt, elem_ty);
            let elem = class_const_given_sort(ctxt, *elem, &s);
            coll_apply(
                ctxt,
                CollFn::Unit(*kind),
                std::slice::from_ref(&**elem_ty),
                &[elem],
            )
        }
    })
}

fn literal_to_smt(ctxt: &mut VerifyContext, literal: &Literal) -> Expr {
    match literal {
        Literal::Null => {
            let sort = sort(ctxt, &Type::Ref);
            ctxt.smt.constant("null".into(), &sort)
        }
        Literal::Bool(value) => Expr::bool(Term::bool(*value)),
        Literal::Int(value) => Expr::new(Term::int(value.clone()), Sort::Int),
        Literal::Real(value) => Expr::new(Term::real(value.clone()), Sort::Real),
    }
}

/// `l op r`, or `None` when the operands are not both of `op`'s sort.
fn binary(op: BinOp, l: Expr, r: Expr) -> Option<Expr> {
    let operand = match op.sort() {
        None => l.sort.clone(),
        Some(Type::Int) => Sort::Int,
        Some(Type::Real) => Sort::Real,
        Some(ty) => unreachable!("{op} takes {ty}"),
    };
    let (op, ret) = match op {
        BinOp::Eq => (Op::Eq, Sort::Bool),
        BinOp::LtI | BinOp::LtR => (Op::Lt, Sort::Bool),
        BinOp::AddI | BinOp::AddR => (Op::Add, operand.clone()),
        BinOp::SubI | BinOp::SubR => (Op::Sub, operand.clone()),
        BinOp::MulI | BinOp::MulR => (Op::Mul, operand.clone()),
        BinOp::DivI => (Op::Div, operand.clone()),
        BinOp::Mod => (Op::Mod, operand.clone()),
        BinOp::DivR => (Op::RealDiv, operand.clone()),
    };
    let args = [l.of_sort(&operand)?, r.of_sort(&operand)?];
    Some(Expr::new(Term::op(op, args), ret))
}

/// `cond ? then : els`, or `None` when the sorts do not fit.
fn ite(cond: Expr, then: Expr, els: Expr) -> Option<Expr> {
    let sort = then.sort;
    let args = [cond.of_sort(&Sort::Bool)?, then.term, els.of_sort(&sort)?];
    Some(Expr::new(Term::op(Op::Ite, args), sort))
}

/// The cast of an `Int` to `Real`, or `None` when `e` is no `Int`.
fn to_real(e: Expr) -> Option<Expr> {
    let term = Term::op(Op::ToReal, [e.of_sort(&Sort::Int)?]);
    Some(Expr::new(term, Sort::Real))
}

/// A collection function of the SMT encoding (see [`coll_apply`]): an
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
/// use, and what the solver knows about them is what the collection axioms
/// (`verify::coll_axioms`) say.
fn coll_apply(ctxt: &mut VerifyContext, f: CollFn, tys: &[Type], args: &[Expr]) -> Expr {
    let key: (CollFn, Box<[Type]>) = (f, tys.into());
    if !ctxt.smt.coll_funcs.contains_key(&key) {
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
        let range = sort(ctxt, &ret);
        let tys: Vec<String> = tys.iter().map(|t| t.to_string()).collect();
        let name = format!("{token}<{}>", tys.join(", "));
        let decl = ctxt.smt.declare_fun(name, domain, &range);
        ctxt.smt.coll_funcs.insert(key.clone(), decl);
    }
    let decl = &ctxt.smt.coll_funcs[&key];
    app(&decl.name, args, &decl.ret)
}

/// `⟦op(args)⟧`, its operands already at the sorts [`CollOp::operand_types`]
/// gives: an application of `op`'s function (see [`coll_apply`]). That holds
/// for a typed equality too, the term the extensionality axioms trigger on: an
/// e-class holding one also holds the untyped `l == r`, which reaches the solver
/// as SMT-LIB's `=`, and a quantifier body reads it as that equality (see
/// [`translate_axiom_pure`]).
fn coll_to_smt(ctxt: &mut VerifyContext, tys: &[Type], op: CollOp, args: &[Expr]) -> Expr {
    coll_apply(ctxt, CollFn::Op(op), tys, args)
}

/// [`coll_to_smt`] for operands built inside a quantifier body, whose sorts
/// come from the terms themselves: `None` when one does not fit the operation.
fn coll_to_smt_checked(
    ctxt: &mut VerifyContext,
    tys: &[Type],
    op: CollOp,
    args: &[Expr],
) -> Option<Expr> {
    let params = op.operand_types(tys);
    sorts_fit(ctxt, &params, args).then(|| coll_to_smt(ctxt, tys, op, args))
}

/// The singleton collection `Seq(elem)`, `Set(elem)` or `Multiset(elem)`,
/// `None` when `elem` is
/// not of sort `elem_ty`.
fn coll_unit_checked(
    ctxt: &mut VerifyContext,
    kind: CollKind,
    elem_ty: &Type,
    elem: &Expr,
) -> Option<Expr> {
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
            std::slice::from_ref(elem),
        )
    })
}

/// Whether `args` has exactly the sorts of `params`.
fn sorts_fit(ctxt: &mut VerifyContext, params: &[Type], args: &[Expr]) -> bool {
    params.len() == args.len()
        && params
            .iter()
            .zip(args)
            .all(|(param, arg)| arg.sort == sort(ctxt, param))
}

/// Recipe `rid` at the ground type arguments `tys`, with captures `caps`, as a
/// quantifier, the captures read as the capture classes' constants. `None`
/// when a capture has no certain sort or a body step does not fit its
/// operands' sorts. A generic quantifier holds at every type, so each instance
/// is sound on its own (see [`forall_type_args`] for which ones are asserted).
fn forall_to_smt(
    ctxt: &mut VerifyContext,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Id],
) -> Option<Term> {
    // Lock a clone of the `Arc`, so the guard borrows this local and `ctxt` stays
    // free for `&mut`. Nothing in the SMT rung interns, so no writer can wait on it.
    let table = std::sync::Arc::clone(ctxt.alloc.quant_table());
    let table = table.read().expect("recipe table lock");
    let caps: Vec<Expr> = caps
        .iter()
        .map(|c| class_const(ctxt, *c))
        .collect::<Option<_>>()?;
    translate_for_all(ctxt, &table, rid, tys, &caps)
}

/// A recipe operand: a slot of the environment, or a literal.
fn translate_val(ctxt: &mut VerifyContext, lookup: &[Expr], instr: &Val) -> Expr {
    match instr {
        Val::Literal(lit) => literal_to_smt(ctxt, lit),
        Val::Temp(id) => lookup[*id].clone(),
    }
}

/// One value step of a recipe body over the environment `lookup`, at the
/// recipe's type arguments `tys`. Operands are terms here, not e-classes, so each
/// carries its own sort; a step whose operands do not fit is `None` (a solver
/// would reject it).
fn translate_axiom_pure(
    ctxt: &mut VerifyContext,
    lookup: &[Expr],
    tys: &[Type],
    instr: &AxiomPure,
) -> Option<Expr> {
    let ty = |t: &Type| t.subst_generics(tys);
    let mut val = |v: &Val| translate_val(ctxt, lookup, v);
    match instr {
        AxiomPure::Binary(op, lhs, rhs) => binary(*op, val(lhs), val(rhs)),
        AxiomPure::Ternary(cond, then, els) => ite(val(cond), val(then), val(els)),
        AxiomPure::RealCast(v) => to_real(val(v)),
        AxiomPure::App {
            func,
            type_args,
            args,
        } => {
            let args: Vec<Expr> = args.iter().map(val).collect();
            let type_args: Vec<Type> = type_args.iter().map(ty).collect();
            apply_function_checked(ctxt, func, &type_args, &args)
        }
        // A body reads a collection equality as SMT-LIB's (see `coll_to_smt`).
        AxiomPure::Coll { op, args, .. } if op.is_eq() => {
            binary(BinOp::Eq, val(&args[0]), val(&args[1]))
        }
        AxiomPure::Coll { tys, op, args } => {
            let args: Vec<Expr> = args.iter().map(val).collect();
            let tys: Vec<Type> = tys.iter().map(ty).collect();
            coll_to_smt_checked(ctxt, &tys, *op, &args)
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
/// * A `Token` only gates the e-graph's unfolding of a callee. The solver has
///   no function definitions to gate, so it is left out.
///
/// Each value step is a `let` around the body, since a later step may use it
/// several times (see [`Term`]).
///
/// Binder names carry the recipe id, which keeps a nested quantifier's apart
/// from its encloser's (a recipe never contains itself).
fn translate_for_all(
    ctxt: &mut VerifyContext,
    table: &RecipeTable,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Expr],
) -> Option<Term> {
    let recipe = table.get(rid);
    debug_assert_eq!(
        recipe.n_caps,
        caps.len(),
        "capture arity of forall#{}",
        rid.0
    );
    debug_assert_eq!(recipe.n_tys, tys.len(), "type arity of forall#{}", rid.0);
    let bounds: Vec<(Symbol, Sort)> = recipe
        .bound
        .iter()
        .enumerate()
        .map(|(i, ty)| {
            let s = sort(ctxt, &ty.subst_generics(tys));
            (Symbol::from(format!("q{}@b{i}", rid.0)), s)
        })
        .collect();
    let bound_terms: Vec<Expr> = bounds.iter().map(|(x, s)| app(x, &[], s)).collect();
    let mut lookup: Vec<Expr> = caps.iter().chain(&bound_terms).cloned().collect();
    let mut assumes: Vec<Term> = Vec::new();
    let mut steps: Vec<(Symbol, Term)> = Vec::new();
    let mut step = |value: Expr| {
        let name = Symbol::from(format!("q{}@t{}", rid.0, steps.len()));
        steps.push((name.clone(), value.term));
        app(&name, &[], &value.sort)
    };
    for instr in &recipe.insts {
        match instr {
            AxiomInst::Val(pure) => {
                let value = translate_axiom_pure(ctxt, &lookup, tys, pure)?;
                lookup.push(step(value));
            }
            AxiomInst::Assume(v) => {
                assumes.push(translate_val(ctxt, &lookup, v).of_sort(&Sort::Bool)?);
            }
            AxiomInst::Forall {
                recipe,
                type_args,
                caps,
            } => {
                let inner_tys: Vec<Type> =
                    type_args.iter().map(|t| t.subst_generics(tys)).collect();
                let inner_caps: Vec<Expr> = caps
                    .iter()
                    .map(|v| translate_val(ctxt, &lookup, v))
                    .collect();
                let inner = translate_for_all(ctxt, table, *recipe, &inner_tys, &inner_caps)?;
                lookup.push(step(Expr::bool(inner)));
            }
            AxiomInst::Token { .. } => {}
        }
    }
    let res = translate_val(ctxt, &lookup, &recipe.res).of_sort(&Sort::Bool)?;
    let body = if assumes.is_empty() {
        res
    } else {
        Term::op(Op::Implies, [Term::and(assumes), res])
    };
    let body = steps
        .into_iter()
        .rev()
        .fold(body, |body, step| Term::let_in([step], body));
    // A quantifier that binds only types (a generic axiom's root, see
    // `vmir::Forall::ty_binders`) is, at ground `tys`, just its body: there is
    // nothing left to quantify over, and its triggers (made of `Wild`s) only
    // ever chose the type arguments.
    if bounds.is_empty() {
        return Some(body);
    }

    // One multi-pattern per trigger group; the groups are alternatives. MBQI is
    // off in Z3, so these are the only way it instantiates the quantifier.
    let weight = if table.is_coll_axiom(rid) {
        COLL_AXIOM_WEIGHT
    } else {
        0
    };
    // Named after the recipe and its type arguments, for Z3's `smt.qi.profile`.
    let name = if tys.is_empty() {
        format!("forall#{}", rid.0)
    } else {
        format!("forall#{}<{}>", rid.0, tys.iter().join(","))
    };
    let quantifier = |bounds: Vec<(Symbol, Sort)>, patterns: Vec<Vec<Term>>| -> Term {
        let quantifier = Quantifier::new(Binder::Forall, bounds, body.clone())
            .weight(weight)
            .qid(name.as_str());
        patterns
            .into_iter()
            .fold(quantifier, Quantifier::pattern)
            .into()
    };
    let mut groups = Vec::with_capacity(recipe.groups.len());
    for (g, group) in recipe.groups.iter().enumerate() {
        let mut wilds = Vec::new();
        let prefix = format!("q{}@g{g}", rid.0);
        let terms: Vec<Term> = group
            .iter()
            // A true-trigger is an ordinary pattern here: the body keeps its
            // implication, so the solver needs no restriction to stay exact.
            .map(|t| {
                trigger_to_smt(ctxt, &t.term, tys, caps, &bound_terms, &prefix, &mut wilds)
                    .map(|e| e.term)
            })
            .collect::<Option<_>>()?;
        groups.push((terms, wilds));
    }
    if groups.iter().all(|(_, wilds)| wilds.is_empty()) {
        let patterns = groups.into_iter().map(|(terms, _)| terms).collect();
        return Some(quantifier(bounds, patterns));
    }
    // A group with a `Wild` binds it to a variable of its own, which every
    // pattern of the quantifier would have to mention: one quantifier per
    // group, all over the same body (the extra variables occur in none).
    let per_group: Vec<Term> = groups
        .into_iter()
        .map(|(pattern, wilds)| {
            let bounds = bounds.iter().cloned().chain(wilds).collect();
            quantifier(bounds, vec![pattern])
        })
        .collect();
    Some(Term::and(per_group))
}

/// A trigger term over the quantifier's captures and binders, at its type
/// arguments `tys`.
/// A `Wild` argument of an application becomes a fresh variable named after
/// `prefix`, pushed onto `wilds` for the quantifier to bind.
fn trigger_to_smt(
    ctxt: &mut VerifyContext,
    term: &PreparedTerm,
    tys: &[Type],
    caps: &[Expr],
    bounds: &[Expr],
    prefix: &str,
    wilds: &mut Vec<(Symbol, Sort)>,
) -> Option<Expr> {
    match term {
        PreparedTerm::Bound(i) => Some(bounds[*i].clone()),
        PreparedTerm::Capture(i) => Some(caps[*i].clone()),
        PreparedTerm::Lit(lit) => Some(literal_to_smt(ctxt, lit)),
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
            let args: Vec<Expr> = args
                .iter()
                .enumerate()
                .map(|(i, a)| match a {
                    PreparedTerm::Wild => {
                        let s = sort(ctxt, params.get(i)?);
                        let name = Symbol::from(format!("{prefix}@w{}", wilds.len()));
                        wilds.push((name.clone(), s.clone()));
                        Some(app(&name, &[], &s))
                    }
                    a => trigger_to_smt(ctxt, a, tys, caps, bounds, prefix, wilds),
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
                    coll_to_smt_checked(ctxt, &coll_tys, *op, &args)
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
/// `f[tys](args)` as an application of the uninterpreted function
/// `fn{f}<tys>` with signature `params -> ret`. The name carries the type
/// arguments because one `FuncId` serves every instantiation
/// (translation.typ, "Function applications").
fn uninterpreted_app(
    ctxt: &mut VerifyContext,
    f: FuncId,
    tys: &[Type],
    params: &[Type],
    ret: &Type,
    args: &[Expr],
) -> Expr {
    assert_eq!(
        params.len(),
        args.len(),
        "arity mismatch applying fn{}",
        f.0
    );

    let cached = |ctxt: &VerifyContext| ctxt.smt.func_cache.get(&f)?.get(tys).cloned();
    let decl = cached(ctxt).unwrap_or_else(|| {
        let domain: Vec<Sort> = params.iter().map(|t| sort(ctxt, t)).collect();
        let range = sort(ctxt, ret);
        let name = if tys.is_empty() {
            format!("fn{}", f.0)
        } else {
            format!("fn{}<{}>", f.0, tys.iter().join(","))
        };
        let decl = ctxt.smt.declare_fun(name, domain, &range);
        ctxt.smt
            .func_cache
            .entry(f)
            .or_default()
            .insert(tys.into(), decl.clone());
        decl
    });
    app(&decl.name, args, &decl.ret)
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
fn translate_function(ctxt: &mut VerifyContext, f_id: &FuncId, ty: &[Type], args: &[Id]) -> Expr {
    let params = param_types(ctxt, f_id, ty);
    let args: Vec<Expr> = args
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
/// it is passed to: that application is ill-sorted, and dropping the fact is
/// sound.
fn apply_function_checked(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Expr],
) -> Option<Expr> {
    let params = param_types(ctxt, f_id, ty);
    if !sorts_fit(ctxt, &params, args) {
        return None;
    }
    Some(apply_function(ctxt, f_id, ty, args))
}

/// `f[ty](args)` over arguments already translated to their parameter sorts.
fn apply_function(ctxt: &mut VerifyContext, f_id: &FuncId, ty: &[Type], args: &[Expr]) -> Expr {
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
            let adt = datatype(ctxt, &adt_ty);
            let ctor = &adt.constructors[variant];
            app(&ctor.name, args, &Sort::Named(adt.name.clone()))
        }
        // ADT projection
        FuncKind::Proj {
            head,
            variant,
            field,
        } => {
            let adt_ty = adt_type(ctxt, head, ty);
            let adt = datatype(ctxt, &adt_ty);
            let selector = &adt.constructors[variant].selectors[field];
            app(&selector.name, args, &selector.sort)
        }
        // ADT tester `Adt::Ctor?`: the datatype's own recognizer for `variant`.
        FuncKind::IsVariant { head, variant } => {
            let adt_ty = adt_type(ctxt, head, ty);
            let adt = datatype(ctxt, &adt_ty);
            let ctor = adt.constructors[variant].name.clone();
            Expr::bool(Term::is(ctor, args[0].term.clone()))
        }
        // `f#lim`: same signature as `f`, only the id (and so the name) differs.
        // `f(x) == f#lim(x)` reaches the solver only where the e-graph already has it.
        FuncKind::Limited(func) => {
            let (params, ret) = ctxt.function_signature(func, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
        // `f%pre`: over `f`'s own parameters, returning `Bool`.
        FuncKind::PreToken(func) => {
            let (params, _) = ctxt.function_signature(func, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &Type::Bool, args)
        }
        // A skolem function is uninterpreted: its axioms reach the solver only as the
        // ground facts the e-graph instantiated.
        FuncKind::Skolem(i) => {
            let (params, ret) = ctxt.alloc.skolem_signature(i, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
    }
}

/// A datatype's declaration over Helium's types: its name and, per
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

/// The datatype for `ty`, declared on first use. Its constructors and fields
/// are in the order of the type's variants.
fn datatype<'c>(ctxt: &'c mut VerifyContext, ty: &Type) -> &'c DatatypeDec {
    if !ctxt.smt.adts.contains_key(ty) {
        declare_datatypes(ctxt, ty);
    }
    &ctxt.smt.adts[ty]
}

/// Declare `root` together with every not-yet-declared datatype reachable from
/// it through constructor fields, in one `declare-datatypes`. Inside the
/// group a field refers to another member by name, so recursion through another
/// datatype (a snapshot holding `Option` of itself, mutually recursive ADTs)
/// never needs a sort that does not exist yet.
fn declare_datatypes(ctxt: &mut VerifyContext, root: &Type) {
    let mut group: HashMap<Type, DatatypeShape> = HashMap::default();
    let mut pending = vec![root.clone()];
    while let Some(ty) = pending.pop() {
        if group.contains_key(&ty) || ctxt.smt.adts.contains_key(&ty) {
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
    let mut datatypes = Vec::with_capacity(group.len());
    for shape in group.values() {
        let mut constructors = Vec::with_capacity(shape.variants.len());
        for (ctor, fields) in &shape.variants {
            let mut selectors = Vec::with_capacity(fields.len());
            for (selector, field) in fields {
                let sort = match group.get(field) {
                    Some(member) => Sort::named(member.name.as_str()),
                    None => sort(ctxt, field),
                };
                selectors.push((selector.as_str(), sort));
            }
            constructors.push(ConstructorDec::new(ctor.as_str(), selectors));
        }
        datatypes.push(DatatypeDec::new(shape.name.as_str(), constructors));
    }
    ctxt.smt
        .solver
        .declare(&Declaration::Datatypes(datatypes.clone()));
    ctxt.smt.adts.extend(group.into_keys().zip(datatypes));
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
            assert_eq!(::z3::get_global_param(k).as_deref(), Some(*v), "{k}");
        }
    }
}
