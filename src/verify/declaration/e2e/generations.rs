//! Quantifier instance generations: a matching loop stops at the generation
//! bound, at a fixpoint, with every instance within the bound built.

use super::*;
use crate::verify::rewrite::{FIRST_DEPTH, MAX_GENERATION};

fn verify_all(input: &str) -> (Vec<crate::verify::VerifyResult>, crate::verify::VerifyStats) {
    let analyzed = crate::vmir::analyze(lower(input)).expect("acyclic");
    let (results, _, stats) =
        crate::verify::verify_with_stats(&analyzed, &crate::Config::default());
    (results, stats)
}

fn outcome<'r>(
    results: &'r [crate::verify::VerifyResult],
    name: &str,
) -> &'r Result<(), VerifyError> {
    &results
        .iter()
        .find(|(n, _)| n == name)
        .unwrap_or_else(|| panic!("no result for {name}"))
        .1
}

/// Each instance builds the next trigger term. The loop ends at the bound, as a
/// fixpoint rather than at the iteration limit, and the facts within the bound
/// are derived. Only a goal the e-graph does not prove gets there: `i > 1` takes
/// arithmetic.
#[test]
fn matching_loop_saturates_at_the_generation_bound() {
    let input = r#"
domain Chain {
    function f(x: Int): Int
    function g(x: Int): Int
    axiom grows { forall x: Int :: { f(x) } f(x) == f(g(x)) }
}

method near(a: Int) {
    assert f(a) == f(g(g(g(a))))
}

method deepest(a: Int, i: Int)
    requires i > 3
{
    assert f(a) == f(a) && i > 1
}
"#;
    let (results, stats) = verify_all(input);
    assert!(outcome(&results, "near").is_ok());
    assert!(outcome(&results, "deepest").is_ok());
    assert_eq!(stats.inst_generation_peak, u64::from(MAX_GENERATION));
    assert!(stats.inst_deferred > 0);
}

/// `f(i) == f(i + 1)` from `f(2)`: reaching `f(2 + d)` takes the instance at
/// `i = 1 + d`, whose binding is the literal a generation-`(d - 1)` instance
/// folded. (Not from `f(0)`: `0` and `1` are terms of every graph, so the step to
/// `1` would be free.) Depth `MAX_GENERATION` is derived, one more is not: the e-graph
/// leaves that one to Z3, which proves it only when retried with the axiom.
#[test]
fn derivations_reach_exactly_the_generation_bound() {
    let program = |d: u32| {
        format!(
            r#"
domain Succ {{
    function f(i: Int): Bool
    axiom step {{ forall i: Int :: {{ f(i) }} f(i) == f(i + 1) }}
}}
method m()
    requires f(2)
{{
    assert f({})
}}
"#,
            2 + d
        )
    };
    let (results, stats) = verify_all(&program(MAX_GENERATION));
    assert!(outcome(&results, "m").is_ok());
    assert_eq!(stats.z3_timing.0.retries, 0, "the e-graph derives it");
    let (results, stats) = verify_all(&program(MAX_GENERATION + 1));
    assert!(outcome(&results, "m").is_ok());
    assert_eq!(stats.z3_timing.0.retries, 1, "only Z3, with the axiom");
}

/// An instance deferred at the bound is not forgotten: once the term it matched
/// is congruent to a shallow one, it is built. `P(nx(a))` is the program's; the
/// loop then builds `P(nx^k(a))` at generation `k - 1`, so the instance at
/// `nx^(B+1)(a)` (`B = MAX_GENERATION`) is deferred. `P(b)` is the program's too,
/// and `b == nx^(B+1)(a)` makes them one. (`i > 1` is for Z3, so the graph is at
/// its deepest before the goal names any of these terms.)
#[test]
fn deferred_instance_is_built_once_its_match_becomes_shallow() {
    let nx = |k: u32| (0..k).fold("a".to_string(), |t, _| format!("nx({t})"));
    let program = |last: &str| {
        format!(
            r#"
domain Reach {{
    function nx(x: Ref): Ref
    function P(x: Ref): Bool
    axiom step {{ forall x: Ref :: {{ P(x) }} P(x) ==> P(nx(x)) }}
}}

method m(a: Ref, b: Ref, known: Bool, i: Int)
    requires P(a) && i > 3
    requires known == P(b)
{{
    assert P(nx(a))
    assert i > 1
    {last}
}}
"#
        )
    };
    let frontier = nx(MAX_GENERATION + 1);
    // One step past the bound the instance is deferred, and only Z3, retried
    // with the axiom, proves the goal.
    let (results, stats) = verify_all(&program(&format!("assert P(nx({frontier}))")));
    assert!(outcome(&results, "m").is_ok());
    assert!(stats.inst_deferred > 0);
    assert_eq!(stats.z3_timing.0.retries, 1, "the e-graph alone stops");
    let named = format!("assume b == {frontier}\n    assert P(nx(b))");
    let (results, stats) = verify_all(&program(&named));
    assert_eq!(stats.z3_timing.0.retries, 0, "the e-graph builds it");
    assert!(
        outcome(&results, "m").is_ok(),
        "{:?}",
        outcome(&results, "m")
    );
}

/// The graph is deepened only as far as a goal needs. Each instance of `cases`
/// names two terms it matches anew, so the graph doubles with every generation;
/// the goals need two. The second one is proven by splitting on the goal, which
/// has to be tried before going deeper, not once the live graph is at its deepest.
#[test]
fn a_shallow_proof_does_not_deepen_the_graph() {
    let input = r#"
domain E {
    function A(x: Int): E
    function B(x: Int): E
    function C(x: Int): E
    function a(t: E): Int
    function b(t: E): Int
    function c(t: E): Int
    function tag(t: E): Int
    axiom { forall x: Int :: { A(x) } tag(A(x)) == 1 && a(A(x)) == x }
    axiom { forall x: Int :: { B(x) } tag(B(x)) == 2 && b(B(x)) == x }
    axiom { forall x: Int :: { C(x) } tag(C(x)) == 3 && c(C(x)) == x }
    axiom cases { forall t: E :: { tag(t) } t == A(a(t)) || t == B(b(t)) || t == C(c(t)) }
}
method m(t: E) {
    assert tag(A(0)) == 1
    assert tag(t) == 1 || tag(t) == 2 || tag(t) == 3
}
function f(t: E): Int
    requires tag(t) == 1 || tag(t) == 2 || tag(t) == 3
{ 0 }
function g(t: E): Int { f(t) }
"#;
    let (results, stats) = verify_all(input);
    for name in ["m", "g"] {
        assert!(outcome(&results, name).is_ok(), "{name}");
    }
    assert_eq!(stats.inst_generation_peak, u64::from(FIRST_DEPTH));
    assert_eq!(stats.z3_timing.0.retries, 0);
}
