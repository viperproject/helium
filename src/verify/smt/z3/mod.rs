//! The Z3 backend: terms become Z3 ASTs through the in-process `z3` crate.

use super::{
    Binder, DatatypeDec, Declaration, Function, FunctionDec, Literal, Op, Quantifier, SatResult,
    Solver, Sort, Symbol, Term, lookup,
};
use rustc_hash::FxHashMap;
use z3::ast::{Ast, Bool, Dynamic, Int, Real, quantifier_const};
use z3::datatype_builder::create_datatypes;
use z3::{DatatypeAccessor, DatatypeBuilder, FuncDecl, Params, Pattern, StatisticsValue};

/// The options Silicon sets in its preamble (`z3config.smt2`) that change how
/// Z3 solves. MBQI is off, so quantifiers are instantiated only through their
/// triggers, and arithmetic uses the old simplex solver (2) rather than Z3's
/// default (6). `auto_config false` keeps Z3 from choosing its own settings per
/// query over these. Silicon's other options only concern its SMT-LIB pipe
/// (`print-success`, `global-decls`, `type_check`) or how models and numbers
/// are printed (`model.*`, `pp.*`).
const DEFAULT_PARAMS: &[(&str, &str)] = &[
    ("auto_config", "false"),
    ("smt.case_split", "3"),
    ("smt.delay_units", "true"),
    ("smt.mbqi", "false"),
    ("smt.arith.solver", "2"),
    ("smt.qi.max_multi_patterns", "1000"),
];

// When Z3 makes an instance of a quantifier. What the question's own terms give is made at
// once, everything deeper in rounds, much as the e-graph saturates: Z3 first decides its open
// cases, then makes every instance that is waiting, and so on.
//
// So a quantifier that feeds itself takes one step per round, beside the others. Made at once,
// it would keep Z3 from the cases of a goal beside it until its chain of instances ends. What
// is made in a round is lost when Z3 takes back a case, and made again. That is why the first
// step is not left to a round: most of it the e-graph has made already and told Z3, which
// would make it again and again.

/// What an instance costs more than the terms it was found at (its `:weight`), for every
/// quantifier alike. The terms of the question cost nothing, and a new term what its instance
/// does, so the cost counts the instances on the way to it.
const INSTANCE_COST: u32 = 1;

/// Up to this cost an instance is made at once: found at the question's own terms.
const COST_AT_OWN_TERMS: u32 = INSTANCE_COST;

/// Up to this cost an instance is made in a round, so this is how long a chain gets. The number
/// is Silicon's: its `smt.qi.eager_threshold` ends a chain there after 100 instances, too.
///
/// The resource limit alone does not do it. Before each round Z3's arithmetic goes over all
/// integer terms, which is not counted: a false goal beside `arr(i) <= arr(i + 1)` for all `i`
/// took half a minute.
const COST_OF_LONGEST_CHAIN: u32 = 100;

/// Set [`DEFAULT_PARAMS`] and when Z3 makes an instance, once per process. They are global
/// parameters, and `auto_config` is read when a context is made, so this has to run before
/// the first z3 call on any thread creates that thread's context.
pub(super) fn set_default_params() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        for (name, value) in DEFAULT_PARAMS {
            z3::set_global_param(name, value);
        }
        z3::set_global_param("smt.qi.eager_threshold", &COST_AT_OWN_TERMS.to_string());
        z3::set_global_param("smt.qi.lazy_threshold", &COST_OF_LONGEST_CHAIN.to_string());
    });
}

/// The variables in scope, innermost last, with the Z3 term each stands for.
type Scope = Vec<(Symbol, Dynamic)>;

/// A declared function with its parameter sorts: Z3 builds an ill-sorted
/// application without complaint, so [`apply`] checks them.
struct Fun {
    decl: FuncDecl,
    params: Vec<z3::Sort>,
}

pub struct Z3Solver {
    /// The solver of the innermost scope, holding the assertions of every open
    /// one.
    solver: z3::Solver,
    /// The solvers of the scopes around it, outermost first.
    ///
    /// Z3's own `push` and `pop` are not used. They can change how Z3 solves
    /// even after the `pop` (<https://github.com/Z3Prover/z3/issues/9220>), and
    /// verdicts flipped because of it. A scope is a solver of its own with the
    /// assertions copied, so nothing done in it reaches the ones around it.
    outer: Vec<z3::Solver>,
    rlimit: u32,
    sorts: FxHashMap<Symbol, z3::Sort>,
    /// Declared functions, constructors and selectors, which share one
    /// namespace in SMT-LIB.
    funs: FxHashMap<Symbol, Fun>,
    /// The tester of each constructor.
    testers: FxHashMap<Symbol, Fun>,
}

impl Z3Solver {
    /// A solver with Silicon's options ([`params`]), limited to `rlimit`
    /// resource units per check, `0` for no limit.
    pub fn new(rlimit: u32) -> Self {
        set_default_params();
        Self {
            solver: limited_solver(rlimit),
            outer: Vec::new(),
            rlimit,
            sorts: FxHashMap::default(),
            funs: FxHashMap::default(),
            testers: FxHashMap::default(),
        }
    }

    fn sort(&self, sort: &Sort) -> z3::Sort {
        match sort {
            Sort::Bool => z3::Sort::bool(),
            Sort::Int => z3::Sort::int(),
            Sort::Real => z3::Sort::real(),
            Sort::Named(name) => self
                .sorts
                .get(name)
                .unwrap_or_else(|| panic!("sort {name} is not declared"))
                .clone(),
        }
    }

    fn add_sort(&mut self, name: &Symbol, sort: z3::Sort) {
        let old = self.sorts.insert(name.clone(), sort);
        assert!(old.is_none(), "sort {name} is declared twice");
    }

    fn add_fun(&mut self, name: &Symbol, params: Vec<z3::Sort>, decl: FuncDecl) {
        let old = self.funs.insert(name.clone(), Fun { decl, params });
        assert!(old.is_none(), "function {name} is declared twice");
    }

    fn declare_datatypes(&mut self, datatypes: &[DatatypeDec]) {
        let builders = datatypes
            .iter()
            .map(|datatype| {
                let builder = DatatypeBuilder::new(datatype.name.as_str());
                datatype.constructors.iter().fold(builder, |builder, ctor| {
                    let fields = ctor
                        .selectors
                        .iter()
                        .map(|selector| {
                            let accessor = match &selector.sort {
                                // A member of this group has no Z3 sort yet and
                                // is referred to by name.
                                Sort::Named(name) if datatypes.iter().any(|d| d.name == *name) => {
                                    DatatypeAccessor::datatype(name.as_str())
                                }
                                sort => DatatypeAccessor::sort(self.sort(sort)),
                            };
                            (selector.name.as_str(), accessor)
                        })
                        .collect();
                    builder.variant(ctor.name.as_str(), fields)
                })
            })
            .collect();
        // The sorts, variants and accessors come back in declaration order.
        // All sorts first, as the constructors' parameters mention them.
        let mut variants = Vec::with_capacity(datatypes.len());
        for (datatype, z3) in datatypes.iter().zip(create_datatypes(builders)) {
            self.add_sort(&datatype.name, z3.sort.clone());
            variants.push((z3.sort, z3.variants));
        }
        for (datatype, (sort, variants)) in datatypes.iter().zip(variants) {
            for (ctor, variant) in datatype.constructors.iter().zip(variants) {
                let params = ctor.selectors.iter().map(|s| self.sort(&s.sort)).collect();
                self.add_fun(&ctor.name, params, variant.constructor);
                let tester = Fun {
                    decl: variant.tester,
                    params: vec![sort.clone()],
                };
                self.testers.insert(ctor.name.clone(), tester);
                for (selector, accessor) in ctor.selectors.iter().zip(variant.accessors) {
                    self.add_fun(&selector.name, vec![sort.clone()], accessor);
                }
            }
        }
    }

    fn formula(&self, term: &Term) -> Bool {
        as_bool(&self.term(term, &mut Scope::new()))
    }

    fn term(&self, term: &Term, scope: &mut Scope) -> Dynamic {
        match term {
            Term::Literal(Literal::Bool(value)) => Bool::from_bool(*value).into(),
            Term::Literal(Literal::Int(value)) => Int::from_big_int(value).into(),
            Term::Literal(Literal::Real(value)) => Real::from_big_rational(value).into(),
            Term::App(head, args) => {
                if let (Function::Symbol(name), []) = (head, &**args)
                    && let Some(bound) = lookup(scope, name)
                {
                    return bound.clone();
                }
                let args: Vec<Dynamic> = args.iter().map(|a| self.term(a, scope)).collect();
                match head {
                    Function::Theory(op) => apply_op(*op, &args),
                    Function::Symbol(name) => apply(&self.funs, name, &args),
                    Function::Tester(ctor) => apply(&self.testers, ctor, &args),
                }
            }
            Term::Let(bindings, body) => {
                // All bound terms before the first binding: `let` is parallel.
                let values: Vec<Dynamic> =
                    bindings.iter().map(|(_, t)| self.term(t, scope)).collect();
                let outer = scope.len();
                scope.extend(bindings.iter().map(|(x, _)| x.clone()).zip(values));
                let body = self.term(body, scope);
                scope.truncate(outer);
                body
            }
            Term::Quantifier(quantifier) => self.quantifier(quantifier, scope).into(),
        }
    }

    /// Z3 builds a quantifier from a body over constants, which it abstracts
    /// by name and sort. The depth in the name keeps a variable apart from an
    /// outer one it hides, which a `let` may still refer to, and the `|`,
    /// which no [`Symbol`] contains, from every declared constant.
    fn quantifier(&self, quantifier: &Quantifier, scope: &mut Scope) -> Bool {
        let outer = scope.len();
        for (i, var) in quantifier.vars.iter().enumerate() {
            let name = format!("{}|{}", var.name.as_str(), outer + i);
            let bound = Dynamic::new_const(name, &self.sort(&var.sort));
            scope.push((var.name.clone(), bound));
        }
        let body = as_bool(&self.term(&quantifier.body, scope));
        let patterns: Vec<Pattern> = quantifier
            .patterns
            .iter()
            .map(|terms| {
                let terms: Vec<Dynamic> = terms.iter().map(|t| self.term(t, scope)).collect();
                Pattern::new(&as_asts(&terms))
            })
            .collect();
        let bounds: Vec<&dyn Ast> = scope[outer..].iter().map(|(_, b)| b as &dyn Ast).collect();
        // Z3 has no empty name.
        let qid = quantifier.qid.as_ref().map_or("unnamed", Symbol::as_str);
        let result = quantifier_const(
            quantifier.binder == Binder::Forall,
            INSTANCE_COST,
            qid,
            format!("{qid}!sk"),
            &bounds,
            &patterns.iter().collect::<Vec<_>>(),
            &[],
            &body,
        );
        scope.truncate(outer);
        result
    }
}

impl Solver for Z3Solver {
    fn declare(&mut self, declaration: &Declaration) {
        match declaration {
            Declaration::Sort(name) => {
                self.add_sort(name, z3::Sort::uninterpreted(name.as_str().into()));
            }
            Declaration::Fun(FunctionDec { name, params, ret }) => {
                let params: Vec<z3::Sort> = params.iter().map(|s| self.sort(s)).collect();
                let domain: Vec<&z3::Sort> = params.iter().collect();
                let decl = FuncDecl::new(name.as_str(), &domain, &self.sort(ret));
                self.add_fun(name, params, decl);
            }
            Declaration::Datatypes(datatypes) => self.declare_datatypes(datatypes),
        }
    }

    fn assert(&mut self, term: &Term) {
        self.solver.assert(self.formula(term));
    }

    fn push(&mut self, levels: u32) {
        for _ in 0..levels {
            let inner = limited_solver(self.rlimit);
            for assertion in self.solver.get_assertions() {
                inner.assert(&assertion);
            }
            self.outer.push(std::mem::replace(&mut self.solver, inner));
        }
    }

    fn pop(&mut self, levels: u32) {
        for _ in 0..levels {
            self.solver = self.outer.pop().expect("pop of a scope that is not open");
        }
    }

    fn check_sat_assuming(&mut self, assumptions: &[Term]) -> SatResult {
        let assumptions: Vec<Bool> = assumptions.iter().map(|t| self.formula(t)).collect();
        match self.solver.check_assumptions(&assumptions) {
            z3::SatResult::Sat => SatResult::Sat,
            z3::SatResult::Unsat => SatResult::Unsat,
            z3::SatResult::Unknown => SatResult::Unknown,
        }
    }

    fn resources_used(&self) -> Option<u64> {
        match self.solver.get_statistics().value("rlimit count")? {
            StatisticsValue::UInt(count) => Some(u64::from(count)),
            StatisticsValue::Double(count) => Some(count as u64),
        }
    }
}

/// A Z3 solver without assertions, limited to `rlimit` resource units per check.
fn limited_solver(rlimit: u32) -> z3::Solver {
    let solver = z3::Solver::new();
    let mut params = Params::new();
    params.set_u32("rlimit", rlimit);
    solver.set_params(&params);
    solver
}

fn as_asts(terms: &[Dynamic]) -> Vec<&dyn Ast> {
    terms.iter().map(|t| t as &dyn Ast).collect()
}

fn as_bool(term: &Dynamic) -> Bool {
    term.as_bool()
        .unwrap_or_else(|| panic!("expected a Bool: {term}"))
}

fn apply(funs: &FxHashMap<Symbol, Fun>, name: &Symbol, args: &[Dynamic]) -> Dynamic {
    let fun = funs
        .get(name)
        .unwrap_or_else(|| panic!("function {name} is not declared"));
    let sorts: Vec<z3::Sort> = args.iter().map(|a| a.get_sort()).collect();
    assert_eq!(fun.params, sorts, "the argument sorts of {name}");
    fun.decl.apply(&as_asts(args))
}

/// `$body` with `$T` as [`Int`] or [`Real`] and `$args` at that type, by the
/// sort they all have.
macro_rules! arith {
    ($op:ident, $args:ident, $T:ident => $body:expr) => {
        if let Some($args) = all($args, Dynamic::as_int) {
            type $T = Int;
            $body.into()
        } else if let Some($args) = all($args, Dynamic::as_real) {
            type $T = Real;
            $body.into()
        } else {
            panic!("{:?} takes all Int or all Real operands: {:?}", $op, $args)
        }
    };
}

fn all<T>(args: &[Dynamic], cast: impl Fn(&Dynamic) -> Option<T>) -> Option<Vec<T>> {
    args.iter().map(cast).collect()
}

/// `op(args)`, the number of arguments already checked by [`Term::op`].
fn apply_op(op: Op, args: &[Dynamic]) -> Dynamic {
    let bools = || -> Vec<Bool> { args.iter().map(as_bool).collect() };
    let ints = || -> Vec<Int> {
        all(args, Dynamic::as_int).unwrap_or_else(|| panic!("{op:?} takes Int operands: {args:?}"))
    };
    match op {
        Op::Not => bools()[0].not().into(),
        Op::And => Bool::and(&bools()).into(),
        Op::Or => Bool::or(&bools()).into(),
        Op::Xor => bools()[0].xor(&bools()[1]).into(),
        Op::Implies => bools()[0].implies(&bools()[1]).into(),
        Op::Eq => args[0].eq(&args[1]).into(),
        Op::Distinct => {
            let same = args.iter().all(|a| a.get_sort() == args[0].get_sort());
            assert!(same, "`distinct` takes operands of one sort: {args:?}");
            Dynamic::distinct(args).into()
        }
        Op::Ite => {
            let (then, els) = (args[1].get_sort(), args[2].get_sort());
            assert_eq!(then, els, "the branch sorts of an `ite`");
            as_bool(&args[0]).ite(&args[1], &args[2])
        }
        Op::Neg => arith!(op, args, T => T::unary_minus(&args[0])),
        Op::Add => arith!(op, args, T => T::add(&args)),
        Op::Sub => arith!(op, args, T => T::sub(&args)),
        Op::Mul => arith!(op, args, T => T::mul(&args)),
        Op::Div => ints()[0].div(&ints()[1]).into(),
        Op::Mod => ints()[0].modulo(&ints()[1]).into(),
        Op::RealDiv => {
            let reals = all(args, Dynamic::as_real)
                .unwrap_or_else(|| panic!("{op:?} takes Real operands: {args:?}"));
            reals[0].div(&reals[1]).into()
        }
        Op::Le => arith!(op, args, T => T::le(&args[0], &args[1])),
        Op::Lt => arith!(op, args, T => T::lt(&args[0], &args[1])),
        Op::Ge => arith!(op, args, T => T::ge(&args[0], &args[1])),
        Op::Gt => arith!(op, args, T => T::gt(&args[0], &args[1])),
        Op::ToReal => ints()[0].to_real().into(),
    }
}
