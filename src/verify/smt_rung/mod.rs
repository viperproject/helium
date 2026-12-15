//! The SMT rung: the last tier of the prover, after every e-graph tier failed.
//!
//! This is the Helium side, what a goal, an e-graph and a quantifier recipe say
//! as SMT-LIB terms. How a solver is talked to is `verify::smt`'s business,
//! which knows nothing of Helium; everything here goes through its
//! [`Solver`] trait, except for [`new_solver`], which picks the solver.
//!
//! The prover (`VerifyContext::prove_by_smt`) calls [`sync_facts`], then
//! [`build_query`], and on a retry [`assert_program_foralls`]. This file holds
//! the state those share; the rest is one job per file:
//!
//! * [`sync`]: assert what the e-graph learned since the last query, using
//!   [`nodes`] (an e-node as a term), [`unique`] (unique constants differ) and
//!   [`instantiate`] (which quantifiers, at which types).
//! * [`classes`]: an e-class's type and constant, and the query over them.
//! * [`sorts`], [`functions`], [`collections`], [`quantifiers`]: one kind of
//!   Helium object each, as SMT-LIB. [`mod@expr`]: the sorted terms they build.
//! * [`scratch`]: the solver scope of a throwaway graph.
//! * [`failed`]: the queries not worth sending again.
//! * [`log`]: the `HELIUM_Z3_LOG` query log.

mod classes;
mod collections;
mod expr;
mod failed;
mod functions;
mod instantiate;
pub(crate) mod log;
mod nodes;
mod quantifiers;
mod scratch;
mod sorts;
mod sync;
mod unique;

pub(crate) use classes::build_query;
pub(crate) use failed::QueryKey;
pub(crate) use instantiate::{assert_program_foralls, has_program_foralls};
pub(crate) use scratch::{enter_scratch, leave_scratch};
pub(crate) use sync::sync_facts;

use crate::HashMap;
use crate::config::{SmtConfig, SmtSolver};
use crate::verify::lang::FuncId;
use crate::verify::smt::z3::Z3Solver;
use crate::verify::smt::{DatatypeDec, Declaration, FunctionDec, Solver, Sort, Symbol, Term};
use crate::verify::stats;
use crate::vmir::Type;
use collections::CollFn;
use egg::Id;
use expr::{Expr, app};
use failed::FailedQueries;
use unique::UniqueSort;

/// A declared function and its return sort.
#[derive(Clone)]
struct FunDecl {
    name: Symbol,
    ret: Sort,
}

/// The translator's caches, kept in `VerifyContext::smt` so sorts and
/// datatypes are declared once per context. The translation itself is the free
/// functions of the other files, which reach these through the context.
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
    /// sort `T` that has unique constants (see [`assert_unique_sort`](unique::assert_unique_sort)).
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
    /// instances of them asserted so far ([`instantiate_coll_axioms`](instantiate::instantiate_coll_axioms)).
    coll_axiom_nodes: Vec<usize>,
    coll_axiom_instances: crate::dhash::HashSet<(usize, Box<[Type]>)>,
    /// The queries the solver failed on the current facts ([`FailedQueries`]).
    failed: FailedQueries,
    /// The constant `c_{id}` at the class's sort of every id that has had
    /// one, by id index (see [`class_const_given_sort`](classes::class_const_given_sort)): made once per id
    /// rather than per use. An entry also records that facts may mention the
    /// id, which decides whether a later merge of it has to reach the solver
    /// (see [`sync_facts`]).
    consts: Vec<Option<Expr>>,
    pub(crate) solver: Box<dyn Solver>,
}

/// The solver one context keeps for all its queries, as `config` selects it;
/// its creation is counted as `z3_timing.init`. Panics if this build lacks the
/// solver, which `Config::load` reports as an error.
fn new_solver(config: &SmtConfig) -> Box<dyn Solver> {
    let t = std::time::Instant::now();
    let solver: Box<dyn Solver> = match config.solver {
        SmtSolver::Z3 => Box::new(Z3Solver::new(config.rlimit())),
        #[cfg(feature = "cvc5")]
        SmtSolver::Cvc5 => Box::new(crate::verify::smt::cvc5::Cvc5Solver::new(config.rlimit())),
        #[cfg(not(feature = "cvc5"))]
        SmtSolver::Cvc5 => panic!("smt.solver = \"cvc5\" needs the Cargo feature `cvc5`"),
    };
    stats::bump(|s| s.z3_timing.0.init += t.elapsed().as_secs_f64());
    solver
}

impl SmtTranslation {
    /// Empty caches and the solver `config` selects.
    pub(crate) fn new(config: &SmtConfig) -> Self {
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
            solver: new_solver(config),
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
    /// own (see [`class_const_given_sort`](classes::class_const_given_sort)). Declarations outlive the solver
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
