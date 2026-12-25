//! The SMT rung: the last tier of the prover, after every e-graph tier failed.
//!
//! This is the Helium side, what a goal, an e-graph and a quantifier recipe say
//! as SMT-LIB terms. How a solver is talked to is `verify::smt`'s business,
//! which knows nothing of Helium; everything here goes through its
//! [`Solver`] trait, except for [`new_solver`], which picks the solver.
//!
//! The prover (`VerifyContext::prove_by_smt`) calls [`prove`]. This file holds
//! the state of the rung; the rest is one job per file:
//!
//! * [`query`]: one question to the solver, start to finish.
//! * [`sync`]: assert what the e-graph learned since the last query, using
//!   [`nodes`] (an e-node as a term), [`unique`] (unique constants differ) and
//!   [`instantiate`] (which quantifiers, at which types).
//! * [`classes`]: an e-class's constant, and the query over them.
//! * [`sorts`], [`functions`], [`collections`], [`quantifiers`]: one kind of
//!   Helium object each, as SMT-LIB. [`mod@expr`]: the sorted terms they build.
//! * [`injective`]: the inverses of functions with injective parameters.
//! * [`lazy`]: the solver, made for the first query.
//! * [`waiting`]: the axioms that the solver gets only once they can match.
//! * [`scratch`]: the solver scope of a throwaway graph.
//! * [`failed`]: the queries not worth sending again.
//! * [`log`]: the `HELIUM_Z3_LOG` query log.

mod classes;
mod collections;
mod expr;
mod failed;
mod functions;
mod injective;
mod instantiate;
mod lazy;
pub(crate) mod log;
mod nodes;
mod quantifiers;
mod query;
mod scratch;
mod sorts;
mod sync;
mod unique;
mod waiting;

pub(crate) use query::{Foralls, prove};
pub(crate) use scratch::{enter_scratch, leave_scratch};

use crate::HashMap;
use crate::config::{SmtConfig, SmtSolver};
use crate::verify::lang::FuncId;
use crate::verify::smt::z3::Z3Solver;
use crate::verify::smt::{DatatypeDec, Declaration, FunctionDec, Solver, Sort, Symbol, Term};
use crate::verify::stats;
use crate::vmir::Type;
use collections::CollFn;
use expr::{Expr, app};
use failed::FailedQueries;
use lazy::LazySolver;
use unique::UniqueSort;
use waiting::WaitingAxioms;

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
    /// The sort of every type that went through [`sort`](sorts::sort); a datatype that is
    /// only declared as a field of another did not. `instantiate::forall_type_args` reads
    /// the types: a generic quantifier is asserted at those that match its patterns.
    sorts: HashMap<Type, Sort>,
    adts: HashMap<Type, DatatypeDec>,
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
    /// solver scope of its own ([`assert_program_foralls`](instantiate::assert_program_foralls)).
    program_foralls: Vec<usize>,
    /// The built-in collection axioms' `Forall` nodes, by node index, and the
    /// instances of them made so far, asserted or in `waiting` ([`instantiate_coll_axioms`](instantiate::instantiate_coll_axioms)).
    coll_axiom_nodes: Vec<usize>,
    coll_axiom_instances: crate::dhash::HashSet<(usize, Box<[Type]>)>,
    /// The queries the solver failed on the current facts ([`FailedQueries`]).
    failed: FailedQueries,
    /// The constant `c_{id}` of every id that has had one, by id index (see
    /// [`class_const`](classes::class_const)): made once per id rather than per use.
    /// An entry also records that facts may mention the id, which decides whether a
    /// later merge of it has to reach the solver (see
    /// [`sync_facts`](sync::sync_facts)).
    consts: Vec<Option<Expr>>,
    solver: LazySolver,
    /// The collection axioms that the solver has not got yet.
    waiting: WaitingAxioms,
}

/// The solver one context keeps for all its queries, as `config` selects it,
/// made for the first of them (see [`LazySolver`]). Its creation is counted as
/// `z3_timing.init`. Panics if this build lacks the solver, which
/// `Config::load` reports as an error.
fn new_solver(config: &SmtConfig) -> Box<dyn Solver> {
    let t = std::time::Instant::now();
    let solver: Box<dyn Solver> = match config.solver {
        SmtSolver::Z3 => Box::new(Z3Solver::new(config.rlimit())),
        #[cfg(feature = "cvc5")]
        SmtSolver::Cvc5 => Box::new(crate::verify::smt::cvc5::Cvc5Solver::new(config.rlimit())),
        #[cfg(not(feature = "cvc5"))]
        SmtSolver::Cvc5 => panic!("smt.solver = \"cvc5\" needs the Cargo feature `cvc5`"),
    };
    stats::bump(|s| s.z3_timing.init += t.elapsed().as_secs_f64());
    solver
}

impl SmtTranslation {
    /// Empty caches and no solver yet.
    pub(crate) fn new() -> Self {
        Self {
            sorts: HashMap::default(),
            adts: HashMap::default(),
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
            solver: LazySolver::new(),
            waiting: WaitingAxioms::default(),
        }
    }

    /// The uninterpreted sort `name`, declared on first use.
    fn uninterpreted_sort(&mut self, name: String) -> Sort {
        let name = Symbol::from(name);
        if self.declared_sorts.insert(name.clone()) {
            self.solver.get().declare(&Declaration::Sort(name.clone()));
        }
        Sort::Named(name)
    }

    /// The function `name` with this signature, declared on first use.
    ///
    /// A name says which function is meant only together with its signature: a
    /// class id is reused at another sort once a throwaway graph is gone (see
    /// [`leave_scratch`]). Declarations outlive the solver scope, so a name taken
    /// with another signature gets a `'` appended.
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
        self.solver.get().declare(&Declaration::Fun(FunctionDec {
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

    /// Assert `fact`, and the axioms that waited for a function of it.
    fn assert(&mut self, fact: &Term) {
        self.send(fact);
        self.assert_ready_axioms();
    }

    /// Assert `axiom` once it can match (see [`waiting`]).
    fn assert_once_it_can_match(&mut self, axiom: Term) {
        self.waiting.add(axiom);
        self.assert_ready_axioms();
    }

    fn assert_ready_axioms(&mut self) {
        while let Some(axiom) = self.waiting.next_ready() {
            self.send(&axiom);
        }
    }

    /// Open a solver scope. What is asserted from here on goes with it; declarations stay.
    fn push(&mut self) {
        self.solver.push();
        self.waiting.push();
    }

    /// Close the innermost solver scope.
    fn pop(&mut self) {
        self.solver.pop();
        self.waiting.pop();
    }

    /// Send `fact` to the solver, timed as `z3_timing.assert` and counted as a fact.
    fn send(&mut self, fact: &Term) {
        self.waiting.note(fact);
        let t = std::time::Instant::now();
        self.solver.get().assert(fact);
        stats::bump(|s| {
            s.z3_timing.assert += t.elapsed().as_secs_f64();
            s.z3_timing.facts += 1;
        });
    }
}
