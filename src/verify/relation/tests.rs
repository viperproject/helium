//! Recognition over the relation corpus cases (`tests/cases/*/relations/`):
//! the shape each axiom is recognized as, by name, and — for the near-miss
//! cases — that the near-miss axiom is **not** recognized.

use super::*;
use crate::translate;
use crate::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, typecheck_program, viper_parser,
    walk::AstWalkable,
};
use crate::vmir::Extremum;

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

/// The shape of the axiom called `name`, rendered; `None` if unrecognized.
fn shape(program: &Program, name: &str) -> Option<String> {
    let id = program
        .id(name)
        .unwrap_or_else(|| panic!("no axiom {name}"));
    let Declaration::Axiom(axiom) = &program.decls[id] else {
        panic!("{name} is not an axiom")
    };
    Recognizer::new(program)
        .classify(axiom)
        .map(|s| Named(program, s).to_string())
}

/// `None` in `expected` means "not recognized".
fn assert_shapes(program: &Program, expected: &[(&str, Option<&str>)]) {
    for (name, want) in expected {
        assert_eq!(shape(program, name).as_deref(), *want, "axiom {name}");
    }
}

macro_rules! case {
    ($path:literal) => {
        lower(include_str!(concat!("../../../tests/cases/", $path)))
    };
}

#[test]
fn nagini_axiom_set() {
    let p = case!("passing/relations/negative_facts.vpr");
    assert_shapes(
        &p,
        &[
            ("issubtype_transitivity", Some("transitive issubtype")),
            ("issubtype_reflexivity", Some("reflexive issubtype")),
            (
                "extends_implies_subtype",
                Some("extends_ generates issubtype"),
            ),
            ("issubtype_object", Some("top object of issubtype")),
            (
                "issubtype_exclusion",
                Some("distinct extends_-siblings are isnotsubtype"),
            ),
            ("issubtype_exclusion_2", Some("antisymmetric issubtype")),
            (
                "issubtype_exclusion_propagation",
                Some("isnotsubtype excludes issubtype downwards"),
            ),
            // Ground facts are edges, not relation axioms.
            ("subtype_Left", None),
        ],
    );

    let rels = extract_relations(&p);
    let issubtype = p.id("issubtype").unwrap();
    let r = &rels.relations[&issubtype];
    assert!(r.transitive && r.reflexive && r.antisymmetric && !r.symmetric);
    assert_eq!(r.tops, vec![p.id("object").unwrap()]);
    assert_eq!(r.generators, vec![p.id("extends_").unwrap()]);
    assert_eq!(r.excluded_by, vec![p.id("isnotsubtype").unwrap()]);
    assert_eq!(
        rels.exclusions,
        vec![(p.id("extends_").unwrap(), p.id("isnotsubtype").unwrap())]
    );
    assert_eq!(rels.axioms.len(), 7);
}

#[test]
fn recognized_by_structure_not_name() {
    let p = case!("passing/relations/structural_recognition.vpr");
    assert_shapes(
        &p,
        &[
            ("below_trans", Some("transitive below")),
            ("below_refl", Some("reflexive below")),
            ("link_below", Some("link generates below")),
            ("cmp_trans", Some("transitive cmp")),
            ("links", None),
        ],
    );
}

#[test]
fn generic_edge_axioms_stay_in_ematching() {
    let p = case!("passing/relations/generic_edges.vpr");
    assert_shapes(
        &p,
        &[
            ("issubtype_transitivity", Some("transitive issubtype")),
            ("subtype_list", None),
            ("list_args0", None),
        ],
    );
}

#[test]
fn plain_shapes_in_failing_cases() {
    let p = case!("failing/relations/antisymmetry_needs_distinct.vpr");
    assert_shapes(
        &p,
        &[
            ("R_trans", Some("transitive R")),
            ("R_refl", Some("reflexive R")),
            ("R_anti", Some("antisymmetric R")),
        ],
    );
    let p = case!("failing/relations/top_is_not_bottom.vpr");
    assert_shapes(&p, &[("R_top", Some("top top of R"))]);
    let p = case!("failing/relations/near_miss_equivalence_not_transitivity.vpr");
    assert_shapes(&p, &[("R_sym", Some("symmetric R"))]);
}

#[test]
fn near_misses_are_not_recognized() {
    let cases: &[(&str, Program)] = &[
        (
            "R_trans",
            case!("failing/relations/near_miss_guarded_transitivity.vpr"),
        ),
        (
            "RS",
            case!("failing/relations/near_miss_mixed_transitivity.vpr"),
        ),
        (
            "R_odd",
            case!("failing/relations/near_miss_reversed_conclusion.vpr"),
        ),
        (
            "R_odd",
            case!("failing/relations/near_miss_crossed_premises.vpr"),
        ),
        (
            "R_trans",
            case!("failing/relations/near_miss_conditional_transitivity.vpr"),
        ),
        ("R_f", case!("failing/relations/near_miss_reflexivity.vpr")),
        (
            "R_top",
            case!("failing/relations/near_miss_guarded_top.vpr"),
        ),
        (
            "E_R",
            case!("failing/relations/near_miss_flipped_generator.vpr"),
        ),
        (
            "R_anti",
            case!("failing/relations/near_miss_guarded_antisymmetry.vpr"),
        ),
    ];
    for (axiom, p) in cases {
        assert_eq!(
            shape(p, axiom),
            None,
            "near-miss axiom {axiom} was recognized"
        );
    }
}

/// Inline near misses the corpus does not cover.
#[test]
fn more_near_misses() {
    let p = lower(
        r#"
domain T {
  function R(x: T, y: T): Bool
  function N(x: T, y: T): Bool
  function f(x: T, y: T, z: T): Bool
  function g(x: T): Int
  unique function c(): T

  // transitivity with a repeated binder
  axiom a1 { (forall a: T, b: T :: { R(a, b) } R(a, b) && R(b, a) ==> R(a, a)) }
  // transitivity whose conclusion skips the chain
  axiom a2 { (forall a: T, b: T, d: T :: { R(a, b), R(b, d) } R(a, b) && R(b, d) ==> R(b, d)) }
  // a disjunctive conclusion
  axiom a3 { (forall a: T, b: T :: { R(a, b) } R(a, b) ==> R(b, a) || N(a, b)) }
  // partly a relation axiom: reflexivity plus something else
  axiom a4 { (forall a: T :: { R(a, a) } R(a, a) && g(a) > 0) }
  // a ternary predicate is not a relation
  axiom a5 { (forall a: T :: { f(a, a, a) } f(a, a, a)) }
  // reflexivity at one point only
  axiom a6 { R(c(), c()) }
  // top with a non-constant argument
  axiom a7 { (forall a: T, b: T :: { R(a, b) } R(a, b)) }
  // antisymmetry missing its disequality: asymmetry, a shape of its own
  axiom a8 { (forall a: T, b: T :: { R(a, b) } R(a, b) ==> !R(b, a)) }
  // antisymmetry with the disequality on the wrong pair
  axiom a9 {
    (forall a: T, b: T, d: T :: { R(a, b), R(b, d) } R(a, b) && a != d ==> !R(b, a))
  }
  // propagation with the negation on the wrong side
  axiom a10 {
    (forall a: T, b: T, d: T :: { R(a, b), N(b, d) } R(a, b) && N(b, d) ==> R(a, d))
  }
}
"#,
    );
    assert_eq!(shape(&p, "a8").as_deref(), Some("asymmetric R"));
    for i in (1..=10).filter(|&i| i != 8) {
        assert_eq!(
            shape(&p, &format!("a{i}")),
            None,
            "axiom a{i} was recognized"
        );
    }
}

/// Connectives written differently decompile to the same clauses.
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
  // two shapes in one axiom
  axiom t4 {
    (forall a: T, b: T :: { E(a, b) } E(a, b) ==> R(a, b)) &&
    (forall a: T :: { R(a, a) } R(a, a))
  }
}
"#,
    );
    assert_shapes(
        &p,
        &[
            ("t1", Some("transitive R")),
            ("t2", Some("antisymmetric R")),
            ("t3", Some("antisymmetric R")),
            ("t5", Some("transitive R")),
            ("t6", Some("antisymmetric R")),
            ("t7", Some("transitive R")),
        ],
    );
    // A conjunction of two quantifiers has no single root quantifier: it stays
    // in e-matching (recognition is per root quantifier).
    assert_eq!(shape(&p, "t4"), None);
}

/// The raise pass turns the Nagini axiom set into declarations, marks every
/// recognized axiom raised, and the verifier's theory reads them back.
#[test]
fn raise_nagini_axiom_set() {
    let mut p = case!("passing/relations/negative_facts.vpr");
    raise_relations(&mut p);
    let raised: Vec<&str> = p
        .decls
        .iter_enumerated()
        .filter(|(_, d)| matches!(d, Declaration::Axiom(a) if a.raised))
        .map(|(id, _)| p.name(id))
        .collect();
    assert_eq!(raised.len(), 7, "{raised:?}");
    assert!(!raised.contains(&"subtype_Left"));

    let text = p.to_string();
    for expected in [
        "#[derive(Reflexive, Antisymmetric, Transitive)]\nfunction issubtype(",
        "#[top(issubtype)]\n",
        "rule extends_implies_subtype: forall e0: Ty, e1: Ty :: extends_(e0, e1) ==> issubtype(e0, e1)",
        "rule issubtype_exclusion: forall e0: Ty, e1: Ty, e2: Ty :: extends_(e0, e2) && extends_(e1, e2) && e0 != e1 ==> isnotsubtype(e0, e1)",
        "rule issubtype_exclusion_propagation: forall e0: Ty, e1: Ty, e2: Ty :: issubtype(e0, e1) && isnotsubtype(e1, e2) ==> !issubtype(e0, e2)",
    ] {
        assert!(text.contains(expected), "missing {expected:?} in\n{text}");
    }
    // `issubtype` is reflexive, so the top needs no `R(top, top)` rule.
    assert!(!text.contains("issubtype(object(), object())"));

    let theory = Theory::from_program(&p);
    assert!(!theory.is_empty());
    assert_eq!(crate::vmir::check_relations(&p, true), Ok(()));
}

/// A near-miss axiom is not recognized, so nothing about it is raised.
#[test]
fn raise_skips_near_misses() {
    let mut p = case!("failing/relations/near_miss_guarded_transitivity.vpr");
    let before = p.to_string();
    raise_relations(&mut p);
    let raised = p
        .decls
        .iter()
        .filter(|d| matches!(d, Declaration::Axiom(a) if a.raised))
        .count();
    let recognized = extract_relations(&p).axioms.len();
    assert_eq!(raised, recognized);
    if recognized == 0 {
        assert_eq!(p.to_string(), before);
    }
}

/// A strict total order with both extrema, written as Flo's `K` domain writes
/// it: the misleadingly named `ltTotal` is asymmetry, `ltAntisymmetric` is
/// trichotomy.
const STRICT_ORDER: &str = r#"
domain K {
  function lt(x: K, y: K): Bool
  function bottom(): K
  function top(): K
  axiom bottomIsSmallest { forall a: K :: {lt(a, bottom())} !lt(a, bottom()) }
  axiom topIsLargest { forall a: K :: {lt(top(), a)} !lt(top(), a) }
  axiom ltIrreflexive { forall a: K :: {lt(a, a)} !lt(a, a) }
  axiom ltTotal { forall a: K, b: K :: {lt(a, b)} {lt(b, a)} !lt(a, b) || !lt(b, a) }
  axiom ltAntisymmetric { forall a: K, b: K :: {lt(a, b)} {lt(b, a)} lt(a, b) || lt(b, a) || a == b }
  axiom ltTransitive { forall a: K, b: K, c: K :: {lt(a, b), lt(b, c)} lt(a, b) && lt(b, c) ==> lt(a, c) }
}
"#;

#[test]
fn strict_order_shapes() {
    let p = lower(STRICT_ORDER);
    assert_shapes(
        &p,
        &[
            ("bottomIsSmallest", Some("nothing lt-below bottom")),
            ("topIsLargest", Some("nothing lt-above top")),
            ("ltIrreflexive", Some("irreflexive lt")),
            ("ltTotal", Some("asymmetric lt")),
            ("ltAntisymmetric", Some("trichotomous lt")),
            ("ltTransitive", Some("transitive lt")),
        ],
    );
}

/// In a strict total order the minimal and maximal constants become the weak
/// bottom and top, and every axiom is raised.
#[test]
fn raise_strict_total_order() {
    let mut p = lower(STRICT_ORDER);
    raise_relations(&mut p);
    let raised = p
        .decls
        .iter()
        .filter(|d| matches!(d, Declaration::Axiom(a) if a.raised))
        .count();
    assert_eq!(raised, 6);
    let lt = p.id("lt").unwrap();
    let Declaration::Function(f) = &p.decls[lt] else {
        unreachable!()
    };
    let props = f.relation.unwrap();
    assert!(props.irreflexive && props.antisymmetric && props.transitive && props.total);
    assert!(!props.reflexive);
    for (c, ext) in [("bottom", Extremum::Bottom(lt)), ("top", Extremum::Top(lt))] {
        let Declaration::Function(f) = &p.decls[p.id(c).unwrap()] else {
            unreachable!()
        };
        assert_eq!(f.extremum, Some(ext), "{c}");
    }
    assert_eq!(crate::vmir::check_relations(&p, true), Ok(()));
}

/// Without totality "nothing is below `c`" is not a bottom: the axiom is
/// recognized but stays in e-matching.
#[test]
fn minimal_needs_a_total_order() {
    let mut p = lower(
        r#"
domain K {
  function lt(x: K, y: K): Bool
  function bottom(): K
  axiom bottomIsSmallest { forall a: K :: {lt(a, bottom())} !lt(a, bottom()) }
  axiom ltIrreflexive { forall a: K :: {lt(a, a)} !lt(a, a) }
  axiom ltTransitive { forall a: K, b: K, c: K :: {lt(a, b), lt(b, c)} lt(a, b) && lt(b, c) ==> lt(a, c) }
}
"#,
    );
    assert_shapes(&p, &[("bottomIsSmallest", Some("nothing lt-below bottom"))]);
    raise_relations(&mut p);
    let Declaration::Axiom(ax) = &p.decls[p.id("bottomIsSmallest").unwrap()] else {
        unreachable!()
    };
    assert!(!ax.raised);
    let Declaration::Function(f) = &p.decls[p.id("bottom").unwrap()] else {
        unreachable!()
    };
    assert_eq!(f.extremum, None);
}

/// `∀t. R(c, t)` is a bottom; raised with the rule `R(c, c)`, since the
/// declared bottom is weak.
#[test]
fn bottom_constant() {
    let mut p = lower(
        r#"
domain TYPE {
  function instanceof(a: TYPE, b: TYPE): Bool
  function class_Object(): TYPE
  axiom object_top { forall t: TYPE :: {instanceof(class_Object(), t)} instanceof(class_Object(), t) }
}
"#,
    );
    assert_shapes(
        &p,
        &[("object_top", Some("bottom class_Object of instanceof"))],
    );
    raise_relations(&mut p);
    let text = p.to_string();
    assert!(text.contains("#[bottom(instanceof)]"), "{text}");
    assert!(
        text.contains("instanceof(class_Object(), class_Object())"),
        "{text}"
    );
    assert_eq!(crate::vmir::check_relations(&p, true), Ok(()));
}

/// Formulas close to the new shapes that are not equivalent to any of them.
#[test]
fn strict_near_misses() {
    let p = lower(
        r#"
domain K {
  function lt(x: K, y: K): Bool
  function c(): K
  // Without `a == b` this also forces `lt(a, a)`: stronger than trichotomy.
  axiom connex { forall a: K, b: K :: {lt(a, b)} lt(a, b) || lt(b, a) }
  // Guarded by `a != b`: antisymmetry, not asymmetry.
  axiom anti { forall a: K, b: K :: {lt(a, b)} lt(a, b) && a != b ==> !lt(b, a) }
  // Irreflexivity on one side of an implication only.
  axiom guarded { forall a: K :: {lt(a, a)} lt(a, c()) ==> !lt(a, a) }
}
"#,
    );
    assert_shapes(
        &p,
        &[
            ("connex", None),
            ("anti", Some("antisymmetric lt")),
            ("guarded", None),
        ],
    );
}
