use crate::viper::interner::Interner;
use crate::viper::typecheck::{TypeError, tests::run_pipeline};
use crate::viper::typed::{
    BinOp, Call, Declaration, ExtNode, Ident, Literal, MapIndexOp, PureExpKind, ResourceExpKind,
    SeqIndexOp, SpatialExpKind, TriggerExt, TriggerTerm, TypedPureExp, UnOp,
};

/// Prints the expressions that these tests use.
struct Printer<'a>(&'a Interner);

impl Printer<'_> {
    fn name(&self, name: Ident) -> &str {
        self.0.resolve(&name.0)
    }

    fn call<Ext: TriggerExt>(&self, call: &Call<Ext>) -> String {
        let args: Vec<String> = call.args.iter().map(|a| self.exp(a)).collect();
        format!("{}({})", self.name(call.name), args.join(", "))
    }

    fn trigger_term<Ext: TriggerExt>(&self, term: &TriggerTerm<Ext>) -> String {
        match term {
            TriggerTerm::Exp(e) => self.exp(e),
            TriggerTerm::Location(res) => match res.0.as_ref() {
                ResourceExpKind::Field(e, field) => {
                    format!("{}.{}", self.exp(e), self.name(*field))
                }
                _ => unimplemented!("printing a predicate"),
            },
        }
    }

    fn exp<Ext: TriggerExt>(&self, e: &TypedPureExp<Ext>) -> String {
        use PureExpKind as P;
        match e.exp.as_ref() {
            P::Ident(name) => self.name(*name).to_owned(),
            P::Const(Literal::Int(n)) => n.to_string(),
            P::Const(Literal::Null) => "null".to_owned(),
            P::DomainFunctionCall(call) => self.call(call),
            P::Unary(UnOp::Not, e) => format!("!{}", self.exp(e)),
            P::Unary(UnOp::Neg, e) => format!("-{}", self.exp(e)),
            P::Unary(UnOp::Cardinality, e) => format!("|{}|", self.exp(e)),
            P::Binary(op, l, r) => {
                let op = match op {
                    BinOp::Or => "||",
                    BinOp::And => "&&",
                    BinOp::Implies => "==>",
                    BinOp::Eq => "==",
                    BinOp::Neq => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Plus => "+",
                    BinOp::Minus => "-",
                    BinOp::Mult => "*",
                    BinOp::In => "in",
                    op => unimplemented!("printing {op:?}"),
                };
                format!("({} {op} {})", self.exp(l), self.exp(r))
            }
            P::Ternary { if_, then, else_ } => {
                let [c, t, e] = [if_, then, else_].map(|e| self.exp(e));
                format!("({c} ? {t} : {e})")
            }
            P::LetIn { binder, value, exp } => {
                let (value, exp) = (self.exp(value), self.exp(exp));
                format!("(let {} == {value} in {exp})", self.name(*binder))
            }
            P::SeqIndex(seq, SeqIndexOp::Index(i)) => format!("{}[{}]", self.exp(seq), self.exp(i)),
            P::MapIndex(map, MapIndexOp::Lookup(k)) => {
                format!("{}[{}]", self.exp(map), self.exp(k))
            }
            P::MapDomain(map) => format!("domain({})", self.exp(map)),
            P::Ext(ext) => match ext.ext_node() {
                ExtNode::Call(call) => self.call(call),
                ExtNode::Read(e, field) => format!("{}.{}", self.exp(e), self.name(Ident(field))),
                ExtNode::Old(None, e) => format!("old({})", self.exp(e)),
                ExtNode::Forall(q) => {
                    let bound = q.bound.iter();
                    let bound: Vec<String> = bound
                        .map(|b| format!("{}: {:?}", self.name(b.name), b.ty))
                        .collect();
                    let triggers = q.triggers.iter().map(|group| {
                        let terms: Vec<String> =
                            group.iter().map(|t| self.trigger_term(t)).collect();
                        format!("{{{}}}", terms.join(", "))
                    });
                    let triggers: String = triggers.collect();
                    let body = self.exp(&q.body);
                    format!("(forall {} :: {triggers} {body})", bound.join(", "))
                }
                _ => unimplemented!("printing this heap expression"),
            },
            _ => unimplemented!("printing this expression"),
        }
    }
}

/// `exp`, which is or contains a quantifier, in an axiom over the functions
/// below, after type checking.
fn try_lower(exp: &str) -> Result<String, Vec<TypeError>> {
    let program = run_pipeline(&format!(
        "domain D {{
            function f(x: Int): Int
            function g(x: Int): Int
            function h(x: Int, y: Int): Int
            function k(x: Int, y: Int, z: Int): Int
            function p(x: Int): Bool
            function c(): Int
            axiom {{ {exp} }}
        }}
        function partial(x: Int): Int"
    ))?;
    let axiom = program.decls.iter().find_map(|decl| match decl {
        Declaration::Domain(domain) => domain.axioms.first(),
        _ => None,
    });
    Ok(Printer(&program.interner).exp(&axiom.expect("the domain has an axiom").exp))
}

/// The same for a `forall`, without the parentheses around it.
fn try_infer(forall: &str) -> Result<String, Vec<TypeError>> {
    let q = try_lower(forall)?;
    let inner = q.strip_prefix('(').and_then(|q| q.strip_suffix(')'));
    Ok(inner.expect("a `forall` has parentheses").to_owned())
}

/// Its binders and trigger groups.
fn inferred(forall: &str) -> String {
    without_body(try_infer(forall).unwrap())
}

/// `forall` has no trigger, stated or inferred.
fn not_inferred(forall: &str) {
    let errors = try_infer(forall).expect_err(forall);
    assert!(
        matches!(errors[..], [TypeError::MissingTrigger]),
        "{forall}"
    );
}

/// The same for a `forall` in the postcondition of a method.
fn inferred_in_ensures(forall: &str) -> String {
    let program = run_pipeline(&format!(
        "field v: Int
         function read(x: Ref, i: Int): Int
         function of(i: Int, j: Int): Int
         method m(s: Set[Ref], q: Seq[Int], n: Map[Int, Int]) ensures {forall}"
    ))
    .unwrap();
    let ensures = program.decls.iter().find_map(|decl| match decl {
        Declaration::Method(method) => method.ensures.as_ref(),
        _ => None,
    });
    let SpatialExpKind::Pure(q) = ensures.expect("the method has one").0.as_ref() else {
        panic!("{forall} is pure");
    };
    let q = Printer(&program.interner).exp(q);
    without_body(q.trim_start_matches('(').to_owned())
}

fn without_body(mut q: String) -> String {
    q.truncate(q.rfind('}').expect("a `forall` has a trigger") + 1);
    q
}

#[test]
fn terms_inside_others_are_dropped() {
    assert_eq!(
        inferred("forall x: Int :: f(x) > 0 ==> g(x) == h(f(x), x)"),
        "forall x: Int :: {g(x)}{h(f(x), x)}"
    );
    // An instance of a trigger stays: only being inside another one counts.
    assert_eq!(
        inferred("forall x: Int :: f(x) == f(h(x, x))"),
        "forall x: Int :: {f(x)}{f(h(x, x))}"
    );
}

#[test]
fn every_minimal_combination_is_a_trigger() {
    assert_eq!(
        inferred("forall x: Int, y: Int :: f(x) == g(y) ==> h(x, y) > 0"),
        "forall x: Int, y: Int :: {f(x), g(y)}{h(x, y)}"
    );
    assert_eq!(
        inferred("forall x: Int, y: Int, z: Int :: p(z) && p(y) ==> h(x, y) > 0"),
        "forall x: Int, y: Int, z: Int :: {p(z), h(x, y)}"
    );
}

#[test]
fn number_of_triggers_is_limited() {
    // 11 terms for each binder can be combined in 11^3 = 1331 ways.
    let terms: Vec<String> = (0..11)
        .flat_map(|i| ["x", "y", "z"].map(|b| format!("h({b}, {i}) > 0")))
        .collect();
    let q = inferred(&format!(
        "forall x: Int, y: Int, z: Int :: {}",
        terms.join(" && ")
    ));
    assert_eq!(q.matches('{').count(), 1000);
}

#[test]
fn repeated_terms_do_not_use_up_the_limit() {
    let terms = ["f(x) + g(y) + f(z) != 0"; 12].join(" && ");
    assert_eq!(
        inferred(&format!(
            "forall x: Int, y: Int, z: Int :: {terms} && k(x, y, z) > 0"
        )),
        "forall x: Int, y: Int, z: Int :: {f(x), g(y), f(z)}{k(x, y, z)}"
    );
}

#[test]
fn operator_in_a_trigger_becomes_a_binder() {
    assert_eq!(
        inferred("forall x: Int :: h(x, c() + 1) > 0"),
        "forall x: Int, _#0: Int :: {h(x, _#0)}"
    );
    assert_eq!(
        inferred("forall x: Int :: k(x, c() - 1, x * 2) > 0"),
        "forall x: Int, _#0: Int, _#1: Int :: {k(x, _#0, _#1)}"
    );
    // A negative number is a literal.
    assert_eq!(
        inferred("forall x: Int :: h(x, -1) > 0"),
        "forall x: Int :: {h(x, -1)}"
    );
    // Not if there is a trigger without one.
    assert_eq!(
        inferred("forall x: Int :: h(x + 1, f(x)) > c() + x"),
        "forall x: Int :: {f(x)}"
    );
    // Of two that need one, the last.
    assert_eq!(
        inferred("forall x: Int :: h(x, x + 1) > h(x, x + 2)"),
        "forall x: Int, _#0: Int :: {h(x, _#0)}"
    );
}

#[test]
fn sum_in_a_trigger_becomes_the_binder() {
    assert_eq!(
        try_infer("forall x: Int :: f(x + 1) > g(x + 1)").unwrap(),
        "forall _#0: Int :: {f(_#0)}{g(_#0)} (let x == (_#0 - 1) in (f((x + 1)) > g((x + 1))))"
    );
    assert_eq!(
        try_infer("forall x: Int :: f(c() - (x - 2)) > 0").unwrap(),
        "forall _#0: Int :: {f(_#0)} (let x == ((c() - _#0) + 2) in (f((c() - (x - 2))) > 0))"
    );
    // `{ g(_) }` alone would not mention the binder for `x + 1`.
    assert_eq!(
        inferred("forall x: Int :: f(x + 1) > g(x + 2)"),
        "forall _#0: Int :: {f(_#0)}"
    );
    // `x` in two sums that are in the same trigger.
    assert_eq!(
        try_infer("forall x: Int, y: Int :: k(x + 1, y + 1, x - 1) > 0").unwrap(),
        "forall _#0: Int, _#1: Int, _#2: Int :: {k(_#0, _#1, _#2)} \
         (let y == (_#1 - 1) in (let x == (_#0 - 1) in \
         ((x == (_#2 + 1)) ==> (k((x + 1), (y + 1), (x - 1)) > 0))))"
    );
}

#[test]
fn only_a_sum_that_can_be_solved_becomes_the_binder() {
    for body in [
        "x + 1 > x",
        "x == c()",
        "f(-x) == 0",
        "f(2 * x) == 0",
        "f(x + x) == 0",
        // Its value may only be defined where the body reads it.
        "f(x + partial(1)) > 0",
    ] {
        not_inferred(&format!("forall x: Int :: {body}"));
    }
    not_inferred("forall x: Int, y: Int :: f(x + y) > 0");
}

#[test]
fn let_is_expanded() {
    assert_eq!(
        inferred("forall x: Int, y: Int :: let v == (f(x)) in h(v, y) > 0"),
        "forall x: Int, y: Int :: {h(f(x), y)}"
    );
    // A value no trigger can contain keeps out what mentions it.
    assert_eq!(
        inferred("forall x: Int :: let v == (x * 2) in h(v, x) > g(x)"),
        "forall x: Int :: {g(x)}"
    );
    assert_eq!(
        inferred("forall x: Int :: let v == (x + 1) in f(v) > 0"),
        "forall _#0: Int :: {f(_#0)}"
    );
}

#[test]
fn many_nested_lets_are_not_copied() {
    // Expanded, the value of `v20` has more than 2^20 nodes.
    let lets: String = (1..=20)
        .map(|i| format!("let v{i} == (h(v{0}, v{0})) in ", i - 1))
        .collect();
    let q = inferred(&format!(
        "forall x: Int :: let v0 == (f(x)) in {lets} v20 > 0"
    ));
    assert!(q.len() < 100_000, "{}", q.len());
    // Here the only term over both binders contains it.
    assert!(matches!(
        try_infer(&format!(
            "forall x: Int, y: Int :: let v0 == (f(x)) in {lets} h(v20, y) > 0"
        ))
        .unwrap_err()
        .as_slice(),
        [TypeError::MissingTrigger]
    ));
}

#[test]
fn nested_triggers_do_not_raise_the_size_limit() {
    // The inner trigger is within the limit. If it counted as a part of the
    // outer body, the outer one would be too.
    let level = |lets: usize, value: &str| {
        let lets: String = (1..=lets)
            .map(|i| {
                format!(
                    "let v{i} == ({}) in ",
                    value.replace('v', &format!("v{}", i - 1))
                )
            })
            .collect();
        format!("let v0 == (f(x)) in {lets} h(")
    };
    let inner = format!(
        "(forall x: Int, y: Int :: {}v3, y) > 0)",
        level(3, "k(v, v, v)")
    );
    let outer = level(7, "h(v, v)").replace('x', "a").replace('v', "w");
    assert!(try_infer(&inner).is_ok());
    for rest in ["true".to_owned(), inner] {
        assert!(matches!(
            try_infer(&format!(
                "forall a: Int, b: Int :: ({outer}w7, b) > 0) && {rest}"
            ))
            .unwrap_err()
            .as_slice(),
            [TypeError::MissingTrigger]
        ));
    }
}

#[test]
fn unmentioned_binder_is_dropped() {
    assert_eq!(
        try_infer("forall x: Int, y: Int :: p(x)").unwrap(),
        "forall x: Int :: {p(x)} p(x)"
    );
    assert_eq!(
        try_infer("forall x: Int :: x > 0 ==> forall y: Int, z: Int :: h(x, y) > 0").unwrap(),
        "forall x: Int, y: Int :: {h(x, y)} ((x > 0) ==> (h(x, y) > 0))"
    );
    // A nested trigger mentions `x`, which therefore stays (and has no
    // trigger).
    for body in ["x > 0 && p(y)", "forall z: Int :: { h(x, z) } p(z)"] {
        assert!(
            matches!(
                try_infer(&format!("forall x: Int, y: Int :: {body}"))
                    .unwrap_err()
                    .as_slice(),
                [TypeError::MissingTrigger]
            ),
            "{body}"
        );
    }
    // Nothing is left to quantify over.
    assert_eq!(
        try_lower("forall x: Int :: p(c()) ==> (forall y: Int :: p(y))").unwrap(),
        "(p(c()) ==> (forall y: Int :: {p(y)} p(y)))"
    );
}

#[test]
fn nested_forall_is_pulled_out_of_let_and_ternary() {
    assert_eq!(
        inferred("forall x: Int :: let v == (x + 1) in forall y: Int :: h(x, y) > v"),
        "forall x: Int, y: Int :: {h(x, y)}"
    );
    assert_eq!(
        inferred(
            "forall x: Int :: x > 0 ? (forall y: Int :: h(x, y) > 0) : (forall z: Int :: h(z, x) > 0)"
        ),
        "forall x: Int, y: Int, z: Int :: {h(x, y), h(z, x)}"
    );
    // The `y` of the `let` is not the pulled one.
    assert_eq!(
        inferred("forall x: Int :: (forall y: Int :: h(x, y) > 0) && (let y == (x + 1) in y > 0)"),
        "forall x: Int, y: Int :: {h(x, y)}"
    );
}

#[test]
fn nested_forall_is_pulled_only_if_needed() {
    assert_eq!(
        try_infer("forall x: Int :: p(x) ==> forall y: Int :: h(x, y) > 0").unwrap(),
        "forall x: Int :: {p(x)} (p(x) ==> (forall y: Int :: {h(x, y)} (h(x, y) > 0)))"
    );
    assert_eq!(
        try_infer("forall x: Int :: x > 0 ==> forall y: Int :: h(x, y) > 0").unwrap(),
        "forall x: Int, y: Int :: {h(x, y)} ((x > 0) ==> (h(x, y) > 0))"
    );
}

#[test]
fn nested_forall_is_not_pulled_where_that_is_wrong() {
    // Under a negation, a comparison, or past a sibling's binder of the
    // same name; and not if that drops a trigger the program states.
    for body in [
        "!(forall y: Int :: h(x, y) > 0)",
        "((forall y: Int :: h(x, y) > 0) ==> x > 0)",
        "((forall y: Int :: h(x, y) > 0) == (x > 0))",
        "forall y: Int :: { h(x, y) } h(x, y) > 0",
    ] {
        assert!(
            matches!(
                try_infer(&format!("forall x: Int :: {body}"))
                    .unwrap_err()
                    .as_slice(),
                [TypeError::MissingTrigger]
            ),
            "{body}"
        );
    }
    assert_eq!(
        try_infer(
            "forall x: Int :: (forall y: Int :: h(x, y) > 0) || (forall y: Int :: h(y, x) > 0)"
        )
        .unwrap(),
        "forall x: Int, y: Int :: {h(x, y)} ((h(x, y) > 0) || (forall y: Int :: {h(y, x)} (h(y, x) > 0)))"
    );
}

#[test]
fn exists_is_a_negated_forall() {
    assert_eq!(
        try_lower("exists x: Int :: f(x) > 0 && g(x) > 0").unwrap(),
        "!(forall x: Int :: {f(x)}{g(x)} !((f(x) > 0) && (g(x) > 0)))"
    );
    assert_eq!(
        try_lower("exists x: Int :: f(x + 1) > 0").unwrap(),
        "!(forall _#0: Int :: {f(_#0)} (let x == (_#0 - 1) in !(f((x + 1)) > 0)))"
    );
    assert_eq!(try_lower("exists x: Int :: p(c())").unwrap(), "!!p(c())");
    // Pulling the `exists` out would make it a `forall`.
    not_inferred("forall x: Int :: exists y: Int :: h(x, y) > 0");
}

#[test]
fn stated_triggers_are_kept() {
    assert_eq!(
        inferred("forall x: Int :: { f(g(x)) } f(g(x)) == g(x)"),
        "forall x: Int :: {f(g(x))}"
    );
}

#[test]
fn heap_and_collection_terms_are_candidates() {
    assert_eq!(
        inferred_in_ensures("forall x: Ref :: x in s ==> x.v == 1"),
        "forall x: Ref :: {(x in s)}"
    );
    // A field read is only used if there is nothing else.
    assert_eq!(
        inferred_in_ensures("forall x: Ref :: x != null ==> x.v == 1"),
        "forall x: Ref :: {x.v}"
    );
    assert_eq!(
        inferred_in_ensures("forall i: Int :: 0 <= i && i < |q| ==> q[i] == 0"),
        "forall i: Int :: {q[i]}"
    );
    assert_eq!(
        inferred_in_ensures("forall i: Int :: i in domain(n) ==> n[i] > 0"),
        "forall i: Int :: {(i in domain(n))}{n[i]}"
    );
}

#[test]
fn read_in_another_heap_is_only_a_location() {
    // `x.v` in a trigger is a location at the root and the value in the
    // current heap below it. So `of(x.v, i)` inside `old` is no trigger, but
    // `x.v` itself is.
    assert_eq!(
        inferred_in_ensures("forall x: Ref, i: Int :: read(x, of(x.v, i)) > 0"),
        "forall x: Ref, i: Int :: {read(x, of(x.v, i))}"
    );
    assert_eq!(
        inferred_in_ensures("forall x: Ref, i: Int :: old(of(x.v, i)) > of(i, i)"),
        "forall x: Ref, i: Int :: {x.v, of(i, i)}"
    );
    // A call is the same term in both.
    assert_eq!(
        inferred_in_ensures("forall x: Ref, i: Int :: old(read(x, i)) == read(x, i)"),
        "forall x: Ref, i: Int :: {read(x, i)}"
    );
}
