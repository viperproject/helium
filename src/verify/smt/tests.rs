//! Each case runs on every backend compiled in, and its SMT-LIB text through
//! Z3's parser, so the printed form and the translations have to agree.

use super::z3::Z3Solver;
use super::*;
use num::{BigInt, BigRational};

fn solvers(rlimit: u32) -> Vec<(&'static str, Box<dyn Solver>)> {
    vec![
        ("z3", Box::new(Z3Solver::new(rlimit))),
        #[cfg(feature = "cvc5")]
        ("cvc5", Box::new(super::cvc5::Cvc5Solver::new(rlimit))),
    ]
}

/// Declarations and assertions that are unsatisfiable together, but not
/// without the last assertion.
struct Case {
    declarations: Vec<Declaration>,
    assertions: Vec<Term>,
}

impl Case {
    fn check(self) {
        let (last, context) = self.assertions.split_last().expect("an assertion");
        for (name, mut solver) in solvers(1_500_000) {
            self.declarations.iter().for_each(|d| solver.declare(d));
            context.iter().for_each(|t| solver.assert(t));
            assert_ne!(solver.check_sat(), SatResult::Unsat, "{name}, context");
            let assumed = solver.check_sat_assuming(std::slice::from_ref(last));
            assert_eq!(assumed, SatResult::Unsat, "{name}, assumed");
            solver.push(1);
            solver.assert(last);
            assert_eq!(solver.check_sat(), SatResult::Unsat, "{name}, asserted");
            solver.pop(1);
            assert_ne!(solver.check_sat(), SatResult::Unsat, "{name}, popped");
        }

        for (assertions, unsat) in [(context, false), (&self.assertions[..], true)] {
            let declarations = self.declarations.iter().map(|d| format!("{d}\n"));
            let asserts = assertions.iter().map(|t| format!("(assert {t})\n"));
            let text: String = declarations.chain(asserts).collect();
            let solver = crate::verify::z3::new_solver(1_500_000);
            solver.from_string(text.as_str());
            // Z3 skips a text it cannot parse, which would pass for `sat`.
            assert_eq!(solver.get_assertions().len(), assertions.len(), "{text}");
            assert_eq!(solver.check() == ::z3::SatResult::Unsat, unsat, "{text}");
        }
    }
}

fn sym(name: &str) -> Term {
    Term::symbol(name)
}

fn app<const N: usize>(f: &str, args: [Term; N]) -> Term {
    Term::app(f, args)
}

fn not(term: Term) -> Term {
    Term::op(Op::Not, [term])
}

fn eq(l: Term, r: Term) -> Term {
    Term::op(Op::Eq, [l, r])
}

fn ratio(n: i64, d: i64) -> Term {
    Term::real(BigRational::new(BigInt::from(n), BigInt::from(d)))
}

fn int_const(name: &str) -> Declaration {
    Declaration::constant(name, Sort::Int)
}

fn forall<const N: usize>(vars: [(&str, Sort); N], body: Term) -> Quantifier {
    Quantifier::new(Binder::Forall, vars, body)
}

#[test]
fn uninterpreted_functions_are_congruent() {
    let s = Sort::named("dom@S<Int, Bool>");
    let f = |x| app("f", [sym(x), Term::bool(true)]);
    Case {
        declarations: vec![
            Declaration::sort("dom@S<Int, Bool>"),
            Declaration::constant("a", s.clone()),
            Declaration::constant("b", s.clone()),
            Declaration::fun("f", [s, Sort::Bool], Sort::Int),
        ],
        assertions: vec![
            eq(sym("a"), sym("b")),
            Term::op(Op::Distinct, [f("a"), f("b")]),
        ],
    }
    .check();
}

/// Every operator at least once, in a formula that holds.
#[test]
fn theory_operators_mean_the_same() {
    let (t, f) = (|| Term::bool(true), || Term::bool(false));
    let i = |n: i64| Term::int(n);
    let holds = vec![
        not(f()),
        Term::op(Op::And, [t(), t(), t()]),
        Term::op(Op::Or, [f(), f(), t()]),
        Term::op(Op::Xor, [t(), f()]),
        Term::op(Op::Implies, [f(), f()]),
        eq(Term::op(Op::Ite, [f(), i(1), i(2)]), i(2)),
        eq(Term::op(Op::Neg, [i(3)]), i(-3)),
        eq(Term::op(Op::Add, [i(1), i(2), i(3)]), i(6)),
        eq(Term::op(Op::Sub, [i(1), i(2)]), i(-1)),
        eq(Term::op(Op::Mul, [i(2), i(3)]), i(6)),
        eq(Term::op(Op::Div, [i(-7), i(2)]), i(-4)),
        eq(Term::op(Op::Mod, [i(-7), i(2)]), i(1)),
        eq(Term::op(Op::Div, [i(-7), i(-2)]), i(4)),
        eq(
            Term::op(Op::RealDiv, [ratio(1, 1), ratio(-3, 1)]),
            ratio(-1, 3),
        ),
        eq(Term::op(Op::Neg, [ratio(1, 2)]), ratio(-1, 2)),
        eq(Term::op(Op::Add, [ratio(1, 2), ratio(1, 3)]), ratio(5, 6)),
        eq(Term::op(Op::Sub, [ratio(1, 2), ratio(1, 3)]), ratio(1, 6)),
        eq(Term::op(Op::Mul, [ratio(1, 2), ratio(1, 3)]), ratio(1, 6)),
        Term::op(Op::Le, [i(1), i(1)]),
        Term::op(Op::Lt, [i(1), i(2)]),
        Term::op(Op::Ge, [ratio(1, 2), ratio(1, 3)]),
        Term::op(Op::Gt, [ratio(1, 2), ratio(1, 3)]),
        eq(Term::op(Op::ToReal, [i(2)]), ratio(2, 1)),
        Term::op(Op::Distinct, [i(1), i(2), i(3)]),
        Term::and([]),
        not(Term::or([])),
    ];
    Case {
        declarations: vec![],
        assertions: vec![Term::and(holds.clone()), not(Term::and(holds))],
    }
    .check();
}

/// `Tree` and `Forest` refer to each other, `Tree` also to an outside sort.
#[test]
fn datatypes_can_be_mutually_recursive() {
    let (tree, forest) = (Sort::named("Tree"), Sort::named("Forest"));
    let node = ConstructorDec::new(
        "node",
        [("value", Sort::named("E")), ("kids", forest.clone())],
    );
    let cons = ConstructorDec::new("cons", [("head", tree.clone()), ("tail", forest)]);
    Case {
        declarations: vec![
            Declaration::sort("E"),
            Declaration::Datatypes(vec![
                DatatypeDec::new("Tree", [node]),
                DatatypeDec::new("Forest", [ConstructorDec::nullary("nil"), cons]),
            ]),
            Declaration::constant("e", Sort::named("E")),
            Declaration::constant("t", tree.clone()),
            Declaration::constant("u", tree),
        ],
        assertions: vec![
            eq(
                app("cons", [sym("t"), sym("nil")]),
                app("cons", [app("node", [sym("e"), sym("nil")]), sym("nil")]),
            ),
            Term::is("cons", app("kids", [sym("u")])),
            Term::or([
                not(eq(app("value", [sym("t")]), sym("e"))),
                not(Term::is("nil", app("kids", [sym("t")]))),
                Term::is("nil", app("kids", [sym("u")])),
            ]),
        ],
    }
    .check();
}

#[test]
fn quantifiers_instantiate_through_patterns() {
    let r = |x: &str, y: &str| app("r", [sym(x), sym(y)]);
    let transitive = forall(
        [("x", Sort::Int), ("y", Sort::Int), ("z", Sort::Int)],
        Term::op(
            Op::Implies,
            [Term::and([r("x", "y"), r("y", "z")]), r("x", "z")],
        ),
    )
    .pattern([r("x", "y"), r("y", "z")])
    .pattern([r("x", "z"), r("x", "y")])
    .weight(3)
    .qid("trans<Int, Int>");
    Case {
        declarations: vec![
            Declaration::fun("r", [Sort::Int, Sort::Int], Sort::Bool),
            int_const("a"),
            int_const("b"),
            int_const("c"),
        ],
        assertions: vec![
            transitive.into(),
            r("a", "b"),
            r("b", "c"),
            not(r("a", "c")),
        ],
    }
    .check();
}

#[test]
fn exists_has_a_witness() {
    let p = || app("p", [sym("x")]);
    let some = Quantifier::new(Binder::Exists, [("x", Sort::Int)], p());
    let none = forall([("x", Sort::Int)], not(p())).pattern([p()]);
    Case {
        declarations: vec![Declaration::fun("p", [Sort::Int], Sort::Bool)],
        assertions: vec![some.into(), none.into()],
    }
    .check();
}

/// A `let` variable keeps the meaning its term had outside, under a quantifier
/// that binds the same name again.
#[test]
fn let_is_not_captured() {
    let q = |x: Term, y: Term| app("q", [x, y]);
    // forall x. let y = x in forall x. q(y, x): every pair, not only (x, x).
    let inner = forall([("x", Sort::Int)], q(sym("y"), sym("x"))).pattern([q(sym("y"), sym("x"))]);
    let all_pairs = forall(
        [("x", Sort::Int)],
        Term::let_in([("y", sym("x"))], inner.into()),
    )
    .pattern([app("s", [sym("x")])]);
    // let y = x in forall x. s(x) ==> x == y: the constant `x` is the only
    // `s`, not a tautology.
    let only = forall(
        [("x", Sort::Int)],
        Term::op(Op::Implies, [app("s", [sym("x")]), eq(sym("x"), sym("y"))]),
    )
    .pattern([app("s", [sym("x")])]);
    let only = Term::let_in([("y", sym("x"))], only.into());
    Case {
        declarations: vec![
            int_const("x"),
            Declaration::fun("q", [Sort::Int, Sort::Int], Sort::Bool),
            Declaration::fun("s", [Sort::Int], Sort::Bool),
        ],
        assertions: vec![
            all_pairs.into(),
            only,
            app("s", [Term::int(7)]),
            Term::or([
                not(q(Term::int(7), Term::int(8))),
                not(eq(sym("x"), Term::int(7))),
            ]),
        ],
    }
    .check();
}

/// `(let ((a b) (b a)) ...)` swaps.
#[test]
fn let_is_parallel() {
    let less = || Term::op(Op::Lt, [sym("a"), sym("b")]);
    Case {
        declarations: vec![int_const("a"), int_const("b")],
        assertions: vec![
            less(),
            Term::let_in([("a", sym("b")), ("b", sym("a"))], less()),
        ],
    }
    .check();
}

#[test]
fn prints_smtlib() {
    let cons = ConstructorDec::new(
        "a cons",
        [("hd", Sort::Int), ("tl", Sort::named("List<Int>"))],
    );
    let list = DatatypeDec::new("List<Int>", [ConstructorDec::nullary("nil"), cons]);
    assert_eq!(
        Declaration::Datatypes(vec![list]).to_string(),
        "(declare-datatypes ((List<Int> 0)) (((nil) (|a cons| (hd Int) (tl List<Int>)))))"
    );
    assert_eq!(
        Declaration::constant("c", Sort::Real).to_string(),
        "(declare-fun c () Real)"
    );
    let f = app("f", [sym("x"), ratio(-1, 3), Term::int(-2)]);
    let quantifier = forall([("x", Sort::Int)], Term::is("a cons", f))
        .pattern([app("g", [sym("x")]), sym("let")])
        .qid("q");
    assert_eq!(
        Term::from(quantifier).to_string(),
        "(forall ((x Int)) (! ((_ is |a cons|) (f x (- (/ 1.0 3.0)) (- 2))) \
         :pattern ((g x) |let|) :weight 0 :qid q))"
    );
}

#[test]
fn malformed_input_is_refused() {
    let refused = |what: &str, send: &dyn Fn(&mut dyn Solver)| {
        for (name, mut solver) in solvers(1000) {
            solver.declare(&Declaration::fun("f", [Sort::Int], Sort::Bool));
            let send = std::panic::AssertUnwindSafe(|| send(&mut *solver));
            assert!(
                std::panic::catch_unwind(send).is_err(),
                "{name} accepted {what}"
            );
        }
    };
    let f = |args: &[Term]| Term::app("f", args);
    let int = || Term::int(1);
    let ill_typed_ite = Term::op(Op::Ite, [Term::bool(true), int(), Term::bool(true)]);
    for term in [
        sym("undeclared"),
        f(&[Term::bool(true)]),
        f(&[ratio(1, 2)]),
        f(&[]),
        f(&[int(), int()]),
        int(),
        eq(int(), ratio(1, 1)),
        eq(ill_typed_ite, int()),
        Term::op(Op::Distinct, [int(), Term::bool(true)]),
    ] {
        refused(&term.to_string(), &|s| s.assert(&term));
    }
    refused("f twice", &|s| s.declare(&int_const("f")));
    refused("sort T", &|s| {
        s.declare(&Declaration::constant("c", Sort::named("T")))
    });
    refused("pop", &|s| s.pop(1));
}
