//! The cvc5 backend: terms become cvc5 terms through the in-process `cvc5`
//! crate. Compiled only with the Cargo feature `cvc5`.

use super::{
    Binder, DatatypeDec, Declaration, Function, FunctionDec, Literal, Op, Quantifier, SatResult,
    Solver, Sort, Symbol, Term, lookup,
};
use cvc5::{Kind, TermManager};
use rustc_hash::FxHashMap;

/// The variables in scope, innermost last, with the cvc5 term each stands for.
type Scope = Vec<(Symbol, cvc5::Term)>;

/// A declared function. cvc5 has a separate application kind for each of
/// functions, constructors, selectors and testers.
struct Fun {
    kind: Kind,
    term: cvc5::Term,
}

pub struct Cvc5Solver {
    solver: cvc5::Solver,
    sorts: FxHashMap<Symbol, cvc5::Sort>,
    /// Declared functions, constructors and selectors, which share one
    /// namespace in SMT-LIB.
    funs: FxHashMap<Symbol, Fun>,
    /// The tester of each constructor.
    testers: FxHashMap<Symbol, Fun>,
    terms: TermManager,
}

impl Cvc5Solver {
    /// A solver limited to `rlimit` resource units per check. The units are
    /// cvc5's own: a limit tuned for Z3 means nothing here.
    pub fn new(rlimit: u32) -> Self {
        let terms = TermManager::new();
        let mut solver = cvc5::Solver::new(&terms);
        ok(solver.set_logic("ALL"));
        ok(solver.set_option("incremental", "true"));
        ok(solver.set_option("rlimit-per", &rlimit.to_string()));
        Self {
            solver,
            sorts: FxHashMap::default(),
            funs: FxHashMap::default(),
            testers: FxHashMap::default(),
            terms,
        }
    }

    fn sort(&mut self, sort: &Sort) -> cvc5::Sort {
        match sort {
            Sort::Bool => self.terms.boolean_sort(),
            Sort::Int => self.terms.integer_sort(),
            Sort::Real => self.terms.real_sort(),
            Sort::Named(name) => self
                .sorts
                .get(name)
                .unwrap_or_else(|| panic!("sort {name} is not declared"))
                .clone(),
        }
    }

    fn add_sort(&mut self, name: &Symbol, sort: cvc5::Sort) {
        let old = self.sorts.insert(name.clone(), sort);
        assert!(old.is_none(), "sort {name} is declared twice");
    }

    fn add_fun(&mut self, name: &Symbol, kind: Kind, term: cvc5::Term) {
        let old = self.funs.insert(name.clone(), Fun { kind, term });
        assert!(old.is_none(), "function {name} is declared twice");
    }

    fn declare_datatypes(&mut self, datatypes: &[DatatypeDec]) {
        let mut decls = Vec::with_capacity(datatypes.len());
        for datatype in datatypes {
            let mut decl = self.terms.mk_dt_decl(datatype.name.as_str(), false);
            for ctor in &datatype.constructors {
                let mut ctor_decl = self.terms.mk_dt_cons_decl(ctor.name.as_str());
                for selector in &ctor.selectors {
                    let field = selector.name.as_str();
                    match &selector.sort {
                        // A member of this group has no cvc5 sort yet and is
                        // referred to by name.
                        Sort::Named(name) if datatypes.iter().any(|d| d.name == *name) => {
                            ctor_decl.add_selector_unresolved(field, name.as_str());
                        }
                        sort => ok(ctor_decl.add_selector(field, self.sort(sort))),
                    }
                }
                ok(decl.add_constructor(&ctor_decl));
            }
            decls.push(decl);
        }
        // The sorts, constructors and selectors come back in declaration order.
        for (datatype, sort) in datatypes.iter().zip(ok(self.terms.mk_dt_sorts(&decls))) {
            let resolved = ok(sort.datatype());
            self.add_sort(&datatype.name, sort);
            for (i, ctor) in datatype.constructors.iter().enumerate() {
                let resolved = ok(resolved.constructor(i));
                self.add_fun(&ctor.name, Kind::ApplyConstructor, resolved.term());
                self.testers.insert(
                    ctor.name.clone(),
                    Fun {
                        kind: Kind::ApplyTester,
                        term: resolved.tester_term(),
                    },
                );
                for (j, selector) in ctor.selectors.iter().enumerate() {
                    let accessor = ok(resolved.selector(j)).term();
                    self.add_fun(&selector.name, Kind::ApplySelector, accessor);
                }
            }
        }
    }

    fn formula(&mut self, term: &Term) -> cvc5::Term {
        self.term(term, &mut Scope::new())
    }

    fn term(&mut self, term: &Term, scope: &mut Scope) -> cvc5::Term {
        match term {
            Term::Literal(Literal::Bool(value)) => self.terms.mk_boolean(*value),
            Term::Literal(Literal::Int(value)) => {
                ok(self.terms.mk_integer_from_str(&value.to_string()))
            }
            Term::Literal(Literal::Real(value)) => {
                let value = format!("{}/{}", value.numer(), value.denom());
                ok(self.terms.mk_real_from_str(&value))
            }
            Term::App(head, args) => {
                if let (Function::Symbol(name), []) = (head, &**args)
                    && let Some(bound) = lookup(scope, name)
                {
                    return bound.clone();
                }
                let args: Vec<cvc5::Term> = args.iter().map(|a| self.term(a, scope)).collect();
                match head {
                    Function::Theory(op) => ok(self.terms.mk_term(op_kind(*op), &args)),
                    Function::Symbol(name) => apply(&mut self.terms, &self.funs, name, args),
                    Function::Tester(ctor) => apply(&mut self.terms, &self.testers, ctor, args),
                }
            }
            Term::Let(bindings, body) => {
                // All bound terms before the first binding: `let` is parallel.
                let values: Vec<cvc5::Term> =
                    bindings.iter().map(|(_, t)| self.term(t, scope)).collect();
                let outer = scope.len();
                scope.extend(bindings.iter().map(|(x, _)| x.clone()).zip(values));
                let body = self.term(body, scope);
                scope.truncate(outer);
                body
            }
            Term::Quantifier(quantifier) => self.quantifier(quantifier, scope),
        }
    }

    /// `:weight` and `:qid` are left out: they steer and label Z3's
    /// instantiation and are no part of what the quantifier says.
    fn quantifier(&mut self, quantifier: &Quantifier, scope: &mut Scope) -> cvc5::Term {
        let outer = scope.len();
        for var in &quantifier.vars {
            let sort = self.sort(&var.sort);
            // Every `mk_var` is a new variable, whatever its name.
            let bound = ok(self.terms.mk_var(sort, var.name.as_str()));
            scope.push((var.name.clone(), bound));
        }
        let bounds: Vec<cvc5::Term> = scope[outer..].iter().map(|(_, b)| b.clone()).collect();
        let mut children = vec![
            ok(self.terms.mk_term(Kind::VariableList, &bounds)),
            self.term(&quantifier.body, scope),
        ];
        if !quantifier.patterns.is_empty() {
            let mut patterns = Vec::with_capacity(quantifier.patterns.len());
            for terms in &quantifier.patterns {
                let terms: Vec<cvc5::Term> = terms.iter().map(|t| self.term(t, scope)).collect();
                patterns.push(ok(self.terms.mk_term(Kind::InstPattern, &terms)));
            }
            children.push(ok(self.terms.mk_term(Kind::InstPatternList, &patterns)));
        }
        scope.truncate(outer);
        let kind = match quantifier.binder {
            Binder::Forall => Kind::Forall,
            Binder::Exists => Kind::Exists,
        };
        ok(self.terms.mk_term(kind, &children))
    }
}

impl Solver for Cvc5Solver {
    fn declare(&mut self, declaration: &Declaration) {
        match declaration {
            Declaration::Sort(name) => {
                let sort = self.terms.mk_uninterpreted_sort(name.as_str());
                self.add_sort(name, sort);
            }
            Declaration::Fun(FunctionDec { name, params, ret }) => {
                let mut sort = self.sort(ret);
                if !params.is_empty() {
                    let params: Vec<cvc5::Sort> = params.iter().map(|s| self.sort(s)).collect();
                    sort = ok(self.terms.mk_fun_sort(&params, sort));
                }
                let term = ok(self.terms.mk_const(sort, name.as_str()));
                self.add_fun(name, Kind::ApplyUf, term);
            }
            Declaration::Datatypes(datatypes) => self.declare_datatypes(datatypes),
        }
    }

    fn assert(&mut self, term: &Term) {
        let formula = self.formula(term);
        ok(self.solver.assert_formula(formula));
    }

    fn push(&mut self, levels: u32) {
        ok(self.solver.push(levels));
    }

    fn pop(&mut self, levels: u32) {
        ok(self.solver.pop(levels));
    }

    fn check_sat_assuming(&mut self, assumptions: &[Term]) -> SatResult {
        let assumptions: Vec<cvc5::Term> = assumptions.iter().map(|t| self.formula(t)).collect();
        let result = ok(self.solver.check_sat_assuming(&assumptions));
        if result.is_unsat() {
            SatResult::Unsat
        } else if result.is_sat() {
            SatResult::Sat
        } else {
            SatResult::Unknown
        }
    }
}

/// cvc5 refuses only malformed input, which is the caller's mistake (see
/// [`Solver`]).
#[track_caller]
fn ok<T>(result: cvc5::Result<T>) -> T {
    result.unwrap_or_else(|error| panic!("cvc5 refused: {error}"))
}

fn apply(
    terms: &mut TermManager,
    funs: &FxHashMap<Symbol, Fun>,
    name: &Symbol,
    mut args: Vec<cvc5::Term>,
) -> cvc5::Term {
    let fun = funs
        .get(name)
        .unwrap_or_else(|| panic!("function {name} is not declared"));
    // A constant is its own application; a nullary constructor is not.
    if args.is_empty() && fun.kind == Kind::ApplyUf {
        assert!(!fun.term.sort().is_fun(), "{name} takes arguments");
        return fun.term.clone();
    }
    args.insert(0, fun.term.clone());
    ok(terms.mk_term(fun.kind, &args))
}

fn op_kind(op: Op) -> Kind {
    match op {
        Op::Not => Kind::Not,
        Op::And => Kind::And,
        Op::Or => Kind::Or,
        Op::Xor => Kind::Xor,
        Op::Implies => Kind::Implies,
        Op::Eq => Kind::Equal,
        Op::Distinct => Kind::Distinct,
        Op::Ite => Kind::Ite,
        Op::Neg => Kind::Neg,
        Op::Add => Kind::Add,
        Op::Sub => Kind::Sub,
        Op::Mul => Kind::Mult,
        Op::Div => Kind::IntsDivision,
        Op::Mod => Kind::IntsModulus,
        Op::RealDiv => Kind::Division,
        Op::Le => Kind::Leq,
        Op::Lt => Kind::Lt,
        Op::Ge => Kind::Geq,
        Op::Gt => Kind::Gt,
        Op::ToReal => Kind::ToReal,
    }
}
