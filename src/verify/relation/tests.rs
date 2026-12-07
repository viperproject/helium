//! Compilation over the relation corpus cases (`tests/cases/*/relations/`) and
//! inline programs: the clauses each axiom compiles to, rendered, and which
//! axioms are rejected. Plus the engine and the implicate cover on their own.

use super::engine::{Concl, Engine, FnTable, Ground, Prem, Rule, Rules};
use super::*;
use crate::translate;
use crate::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, typecheck_program, viper_parser,
    walk::AstWalkable,
};

fn lower(input: &str) -> Program {
    let mut program = viper_parser::vpr_program(input).expect("parse");
    let mut ic = IdentCollector::default();
    program.walk_mut(&mut ic);
    let interner = ic.finalize();
    let mut gc = GlobalsCollector::new(&interner);
    program.walk(&mut gc);
    let globals = gc.finalize().expect("globals");
    disambiguate(&mut program, &interner, &globals).expect("disambiguation");
    inline_macros(&mut program, &interner).expect("macros");
    let typed = typecheck_program(&mut program, interner, &globals).expect("typecheck");
    translate::translate(&typed).expect("translate")
}

/// The clauses of the axiom called `name`, rendered and joined by `"; "`, with
/// `" (kept)"` if it stays in e-matching; `None` if it is rejected.
fn compiled(program: &Program, name: &str) -> Option<String> {
    let id = program
        .id(name)
        .unwrap_or_else(|| panic!("no axiom {name}"));
    let Declaration::Axiom(axiom) = &program.decls[id] else {
        panic!("{name} is not an axiom")
    };
    Recognizer::new(program)
        .compile(axiom)
        .map(|(cs, replaces)| {
            let s: Vec<String> = cs.iter().map(|c| Shown(program, c).to_string()).collect();
            format!("{}{}", s.join("; "), if replaces { "" } else { " (kept)" })
        })
}

/// `None` in `expected` means "rejected".
fn assert_compiled(program: &Program, expected: &[(&str, Option<&str>)]) {
    for (name, want) in expected {
        assert_eq!(compiled(program, name).as_deref(), *want, "axiom {name}");
    }
}

macro_rules! case {
    ($path:literal) => {
        lower(include_str!(concat!("../../../tests/cases/", $path)))
    };
}

const TRANS: &str = "R(x0, x1) ∧ R(x1, x2) ⟹ R(x0, x2)";

#[test]
fn nagini_axiom_set() {
    let p = case!("passing/relations/negative_facts.vpr");
    assert_compiled(
        &p,
        &[
            (
                "issubtype_transitivity",
                Some("issubtype(x0, x1) ∧ issubtype(x1, x2) ⟹ issubtype(x0, x2)"),
            ),
            ("issubtype_reflexivity", Some("issubtype(x0, x0)")),
            (
                "extends_implies_subtype",
                Some("extends_(x0, x1) ⟹ issubtype(x0, x1)"),
            ),
            ("issubtype_object", Some("issubtype(x0, object())")),
            (
                "issubtype_exclusion",
                Some(
                    "extends_(x0, x2) ∧ extends_(x1, x2) ⟹ x0 == x1 ∨ isnotsubtype(x1, x0); \
                     extends_(x0, x2) ∧ extends_(x1, x2) ∧ isnotsubtype(x1, x0) ⟹ isnotsubtype(x0, x1)",
                ),
            ),
            (
                "issubtype_exclusion_2",
                Some("issubtype(x0, x1) ∧ issubtype(x1, x0) ⟹ x0 == x1"),
            ),
            (
                "issubtype_exclusion_propagation",
                Some("issubtype(x0, x1) ∧ isnotsubtype(x1, x2) ∧ issubtype(x0, x2) ⟹ false"),
            ),
            // Ground facts are not quantified axioms.
            ("subtype_Left", None),
        ],
    );
    let rels = extract_relations(&p);
    assert_eq!(rels.axioms.len(), 7);
    assert!(rels.axioms.iter().all(|a| a.replaces));
}

#[test]
fn compiled_by_structure_not_name() {
    let p = case!("passing/relations/structural_recognition.vpr");
    assert_compiled(
        &p,
        &[
            (
                "below_trans",
                Some("below(x0, x2) ∧ below(x1, x0) ⟹ below(x1, x2)"),
            ),
            ("below_refl", Some("below(x0, x0)")),
            ("link_below", Some("link(x1, x0) ⟹ below(x1, x0)")),
            ("cmp_trans", Some("cmp(x0, x1) ∧ cmp(x1, x2) ⟹ cmp(x0, x2)")),
            ("links", None),
        ],
    );
}

#[test]
fn terms_outside_the_trigger_stay_in_ematching() {
    let p = case!("passing/relations/generic_edges.vpr");
    assert_compiled(
        &p,
        &[
            (
                "issubtype_transitivity",
                Some("issubtype(x0, x1) ∧ issubtype(x1, x2) ⟹ issubtype(x0, x2)"),
            ),
            // `get_basic(list(a))` is built by the instance, not the trigger.
            (
                "subtype_list",
                Some("get_basic(list(x0)) == list_basic(); extends_(list(x0), Seqlike()) (kept)"),
            ),
            ("list_args0", None),
        ],
    );
}

#[test]
fn plain_orders_in_failing_cases() {
    let p = case!("failing/relations/antisymmetry_needs_distinct.vpr");
    assert_compiled(
        &p,
        &[
            ("R_trans", Some(TRANS)),
            ("R_refl", Some("R(x0, x0)")),
            ("R_anti", Some("R(x0, x1) ∧ R(x1, x0) ⟹ x0 == x1")),
        ],
    );
    let p = case!("failing/relations/top_is_not_bottom.vpr");
    assert_compiled(&p, &[("R_top", Some("R(x0, top())"))]);
    let p = case!("failing/relations/near_miss_equivalence_not_transitivity.vpr");
    assert_compiled(&p, &[("R_sym", Some("R(x0, x1) ⟹ R(x1, x0)"))]);
}

/// The former near misses of the shape list are clauses like any other now:
/// each compiles to exactly what it says (the failing cases check that the
/// closure does not prove more), and the guarded ones stay in e-matching.
#[test]
fn near_misses_compile_to_what_they_say() {
    let cases: &[(&str, Program, Option<&str>)] = &[
        (
            "R_trans",
            case!("failing/relations/near_miss_guarded_transitivity.vpr"),
            None,
        ),
        (
            "RS",
            case!("failing/relations/near_miss_mixed_transitivity.vpr"),
            Some("R(x0, x1) ∧ S(x1, x2) ⟹ R(x0, x2)"),
        ),
        (
            "R_odd",
            case!("failing/relations/near_miss_reversed_conclusion.vpr"),
            Some("R(x0, x1) ∧ R(x1, x2) ⟹ R(x2, x0)"),
        ),
        (
            "R_odd",
            case!("failing/relations/near_miss_crossed_premises.vpr"),
            Some("R(x0, x1) ∧ R(x2, x1) ⟹ R(x0, x2)"),
        ),
        (
            "R_trans",
            case!("failing/relations/near_miss_conditional_transitivity.vpr"),
            None,
        ),
        (
            "R_f",
            case!("failing/relations/near_miss_reflexivity.vpr"),
            // `f(a)` is in the trigger `{ R(a, f(a)) }`.
            Some("R(x0, f(x0))"),
        ),
        (
            "R_top",
            case!("failing/relations/near_miss_guarded_top.vpr"),
            None,
        ),
        (
            "E_R",
            case!("failing/relations/near_miss_flipped_generator.vpr"),
            Some("E(x0, x1) ⟹ R(x1, x0)"),
        ),
        (
            "R_anti",
            case!("failing/relations/near_miss_guarded_antisymmetry.vpr"),
            None,
        ),
    ];
    for (axiom, p, want) in cases {
        assert_eq!(compiled(p, axiom).as_deref(), *want, "axiom {axiom}");
    }
}

#[test]
fn inline_axioms() {
    let p = lower(
        r#"
domain T {
  function R(x: T, y: T): Bool
  function N(x: T, y: T): Bool
  function E(x: T, y: T): Bool
  function f(x: T, y: T, z: T): Bool
  function g(x: T): Int
  unique function c(): T

  // a repeated binder
  axiom a1 { (forall a: T, b: T :: { R(a, b) } R(a, b) && R(b, a) ==> R(a, a)) }
  // a tautology
  axiom a2 { (forall a: T, b: T, d: T :: { R(a, b), R(b, d) } R(a, b) && R(b, d) ==> R(b, d)) }
  // a disjunctive conclusion: not Horn
  axiom a3 { (forall a: T, b: T :: { R(a, b) } R(a, b) ==> R(b, a) || N(a, b)) }
  // arithmetic
  axiom a4 { (forall a: T :: { R(a, a) } R(a, a) && g(a) > 0) }
  // a ternary predicate is no relation
  axiom a5 { (forall a: T :: { f(a, a, a) } f(a, a, a)) }
  // no quantifier
  axiom a6 { R(c(), c()) }
  // everything related
  axiom a7 { (forall a: T, b: T :: { R(a, b) } R(a, b)) }
  // asymmetry
  axiom a8 { (forall a: T, b: T :: { R(a, b) } R(a, b) ==> !R(b, a)) }
  // a disequality on an unrelated pair
  axiom a9 {
    (forall a: T, b: T, d: T :: { R(a, b), R(b, d) } R(a, b) && a != d ==> !R(b, a))
  }
  // an irreflexive relation
  axiom a10 { (forall a: T :: { N(a, a) } !N(a, a)) }
  // totality: not Horn
  axiom a11 { (forall a: T, b: T :: { R(a, b) } R(a, b) || R(b, a)) }
  // an equivalence of booleans
  axiom a12 { (forall a: T, b: T :: { E(a, b) } E(a, b) == (R(a, b) && R(b, a))) }
}
"#,
    );
    assert_compiled(
        &p,
        &[
            ("a1", Some("R(x0, x1) ∧ R(x1, x0) ⟹ R(x0, x0)")),
            ("a2", None),
            ("a3", None),
            ("a4", None),
            ("a5", None),
            ("a6", None),
            ("a7", Some("R(x0, x1)")),
            ("a8", Some("R(x0, x1) ∧ R(x1, x0) ⟹ false")),
            ("a9", Some("R(x0, x1) ∧ R(x1, x0) ⟹ x0 == x2")),
            ("a10", Some("N(x0, x0) ⟹ false")),
            ("a11", None),
            (
                "a12",
                Some(
                    "E(x0, x1) ⟹ R(x1, x0); E(x0, x1) ⟹ R(x0, x1); \
                     R(x0, x1) ∧ R(x1, x0) ⟹ E(x0, x1)",
                ),
            ),
        ],
    );
}

/// Connectives written differently compile to the same clauses.
#[test]
fn equivalent_spellings() {
    let p = lower(
        r#"
domain T {
  function R(x: T, y: T): Bool
  function E(x: T, y: T): Bool

  // curried implication
  axiom t1 { (forall a: T, b: T, c: T :: { R(a, b), R(b, c) } R(a, b) ==> (R(b, c) ==> R(a, c))) }
  // flipped disequality
  axiom t2 { (forall a: T, b: T :: { R(a, b) } R(a, b) && b != a ==> !R(b, a)) }
  // negation spelled as == false
  axiom t3 { (forall a: T, b: T :: { R(a, b) } !(a == b) && R(a, b) ==> !R(b, a)) }
  // premises swapped, binders declared in another order
  axiom t5 { (forall c: T, a: T, b: T :: { R(a, b), R(b, c) } R(b, c) && R(a, b) ==> R(a, c)) }
  // antisymmetry as a disjunction
  axiom t6 { (forall a: T, b: T :: { R(a, b) } !R(a, b) || a == b || !R(b, a)) }
  // transitivity as the contrapositive
  axiom t7 { (forall a: T, b: T, c: T :: { R(a, b), R(b, c) } !R(a, c) ==> !(R(a, b) && R(b, c))) }
  // two quantifiers in one axiom
  axiom t4 {
    (forall a: T, b: T :: { E(a, b) } E(a, b) ==> R(a, b)) &&
    (forall a: T :: { R(a, a) } R(a, a))
  }
}
"#,
    );
    let anti = "R(x0, x1) ∧ R(x1, x0) ⟹ x0 == x1";
    assert_compiled(
        &p,
        &[
            ("t1", Some(TRANS)),
            ("t2", Some(anti)),
            ("t3", Some(anti)),
            ("t5", Some("R(x2, x0) ∧ R(x1, x2) ⟹ R(x1, x0)")),
            ("t6", Some(anti)),
            ("t7", Some(TRANS)),
        ],
    );
    // A conjunction of two quantifiers has no single root quantifier: it stays
    // in e-matching.
    assert_eq!(compiled(&p, "t4"), None);
}

/// Meets: a binary meet function, and one over a set (Prusti's lifetimes),
/// whose terms all occur in the triggers, so the closure replaces them.
#[test]
fn meets() {
    let p = case!("passing/relations/meet_lattice.vpr");
    assert_compiled(
        &p,
        &[
            (
                "meet_lower",
                Some("le(meet(x0, x1), x1); le(meet(x0, x1), x0)"),
            ),
            (
                "meet_glb",
                Some("le(x2, x0) ∧ le(x2, x1) ⟹ le(x2, meet(x0, x1))"),
            ),
        ],
    );
    let p = lower(
        r#"
domain Lifetime {
  function included(a: Lifetime, b: Lifetime): Bool
  function intersect(s: Set[Lifetime]): Lifetime
  axiom inc1 {
    (forall s1: Set[Lifetime], s2: Set[Lifetime] :: { included(intersect(s1), intersect(s2)) }
      included(intersect(s1), intersect(s2)) == (s2 subset s1))
  }
  axiom inc2 {
    (forall s1: Set[Lifetime], l: Lifetime :: { included(intersect(s1), l) }
      included(intersect(s1), l) == (l in s1))
  }
  // purely equational: e-matching's business
  axiom single { (forall l: Lifetime :: { intersect(Set(l)) } intersect(Set(l)) == l) }
}
"#,
    );
    assert_compiled(
        &p,
        &[
            (
                "inc1",
                Some(
                    "included(intersect(x0), intersect(x1)) ⟹ x1 subset x0; \
                     x1 subset x0 ⟹ included(intersect(x0), intersect(x1))",
                ),
            ),
            (
                "inc2",
                Some(
                    "included(intersect(x0), x1) ⟹ x1 in x0; \
                     x1 in x0 ⟹ included(intersect(x0), x1)",
                ),
            ),
            ("single", None),
        ],
    );
}

// ---------------------------------------------------------------------------
// The implicate cover
// ---------------------------------------------------------------------------

/// Rows of `f` over `n` independent atoms.
fn table(n: usize, f: impl Fn(u32) -> bool) -> Vec<(u32, bool)> {
    (0..1u32 << n).map(|r| (r, f(r))).collect()
}

#[test]
fn cover_of_an_implication_is_one_clause() {
    // atoms 0, 1, 2: a ∧ b ⟹ c
    let rows = table(3, |r| r & 0b011 != 0b011 || r & 0b100 != 0);
    assert_eq!(implicate_cover(3, &rows), Some(vec![(0b100, 0b011)]));
}

#[test]
fn cover_of_an_equivalence_is_two_clauses() {
    // atoms 0, 1: a ⟺ b
    let rows = table(2, |r| (r & 1 != 0) == (r & 2 != 0));
    let mut cover = implicate_cover(2, &rows).unwrap();
    cover.sort();
    assert_eq!(cover, vec![(0b01, 0b10), (0b10, 0b01)]);
}

#[test]
fn impossible_rows_are_dont_cares() {
    // a ⟹ b, where the row (a, ¬b) is impossible: nothing is ruled out.
    let rows: Vec<(u32, bool)> = table(2, |_| true)
        .into_iter()
        .filter(|&(r, _)| r != 0b01)
        .collect();
    assert_eq!(implicate_cover(2, &rows), Some(vec![]));
}

// ---------------------------------------------------------------------------
// The engine
// ---------------------------------------------------------------------------

fn fact(table: usize, pos: bool, args: [usize; 2]) -> Prem {
    Prem::Fact { table, pos, args }
}

/// The three directions of transitivity over table 0, sort 0.
fn transitivity() -> Vec<Rule> {
    let s: Box<[usize]> = vec![0, 0, 0].into();
    let rule = |prems: Vec<Prem>, concl: Concl| Rule {
        var_sorts: s.clone(),
        prems: prems.into(),
        concl,
    };
    vec![
        rule(
            vec![fact(0, true, [0, 1]), fact(0, true, [1, 2])],
            Concl::Fact {
                table: 0,
                pos: true,
                args: [0, 2],
            },
        ),
        rule(
            vec![fact(0, true, [0, 1]), fact(0, false, [0, 2])],
            Concl::Fact {
                table: 0,
                pos: false,
                args: [1, 2],
            },
        ),
        rule(
            vec![fact(0, true, [1, 2]), fact(0, false, [0, 2])],
            Concl::Fact {
                table: 0,
                pos: false,
                args: [0, 1],
            },
        ),
    ]
}

#[test]
fn engine_closes_a_chain_and_its_contrapositive() {
    let rules = Rules::new(vec![(0, 0)], transitivity());
    let ground = Ground::new(vec![5], &[], |_, _, _| false);
    let mut e = Engine::new(&rules, &ground);
    // 0 → 1 → 2 → 3, and ¬(0 → 4)
    for (a, b) in [(0, 1), (1, 2), (2, 3)] {
        e.insert(0, true, a, b);
    }
    e.insert(0, false, 0, 4);
    e.seed();
    assert!(e.run(usize::MAX));
    assert!(!e.conflict());
    assert!(e.holds(0, true, 0, 3));
    assert!(!e.holds(0, true, 3, 0));
    // Everything 0 reaches cannot reach 4.
    for x in 1..=3 {
        assert!(e.holds(0, false, x, 4), "¬({x} → 4)");
    }
}

#[test]
fn engine_probes_and_rolls_back() {
    let rules = Rules::new(vec![(0, 0)], transitivity());
    let ground = Ground::new(vec![3], &[], |_, _, _| false);
    let mut e = Engine::new(&rules, &ground);
    e.insert(0, true, 0, 1);
    e.insert(0, false, 0, 2);
    e.seed();
    e.run(usize::MAX);
    let mark = e.mark();
    e.insert(0, true, 1, 2);
    e.run(usize::MAX);
    assert!(e.conflict(), "1 → 2 makes 0 → 2");
    e.rollback(mark);
    assert!(!e.conflict());
    assert!(!e.holds(0, true, 1, 2));
    assert!(
        e.holds(0, false, 1, 2),
        "the contrapositive was derived before"
    );
}

#[test]
fn engine_joins_function_tuples() {
    // meet: f(a, b) = m. Rule: le(x, a) ∧ le(x, b) ∧ m = f(a, b) ⟹ le(x, m).
    let rule = Rule {
        var_sorts: vec![0, 0, 0, 0].into(),
        prems: vec![
            Prem::Fn {
                f: 0,
                args: vec![0, 1].into(),
                res: 3,
            },
            fact(0, true, [2, 0]),
            fact(0, true, [2, 1]),
        ]
        .into(),
        concl: Concl::Fact {
            table: 0,
            pos: true,
            args: [2, 3],
        },
    };
    let rules = Rules::new(vec![(0, 0)], vec![rule]);
    let mut meet = FnTable::default();
    meet.push(vec![0, 1].into(), 2);
    let ground = Ground::new(vec![4], std::slice::from_ref(&meet), |_, _, _| false);
    let mut e = Engine::new(&rules, &ground);
    e.insert(0, true, 3, 0);
    e.insert(0, true, 3, 1);
    e.seed();
    e.run(usize::MAX);
    assert!(e.holds(0, true, 3, 2));
}

#[test]
fn engine_merges_and_conflicts_on_distinct() {
    // le(a, b) ∧ le(b, a) ⟹ a = b
    let rule = Rule {
        var_sorts: vec![0, 0].into(),
        prems: vec![fact(0, true, [0, 1]), fact(0, true, [1, 0])].into(),
        concl: Concl::Merge {
            sort: 0,
            args: [0, 1],
        },
    };
    let rules = Rules::new(vec![(0, 0)], vec![rule]);
    let ground = Ground::new(vec![4], &[], |_, a, b| a.max(b) == 3 && a.min(b) == 2);
    let mut e = Engine::new(&rules, &ground);
    e.insert(0, true, 0, 1);
    e.insert(0, true, 1, 0);
    e.seed();
    e.run(usize::MAX);
    assert_eq!(e.merges(), &[(0, 0, 1)]);
    assert!(!e.conflict());
    e.insert(0, true, 2, 3);
    e.insert(0, true, 3, 2);
    e.run(usize::MAX);
    assert!(e.conflict(), "2 and 3 are distinct");
}
