//! Quantifier instance generations: a matching loop stops at the generation
//! bound, at a fixpoint, with every instance within the bound built; and at the
//! limit of its trigger set, if that comes first. The loops that test the
//! bound state `@helium.depth("inf")`, no limit on the set.

use super::*;
use crate::verify::rewrite::MAX_GENERATION;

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
/// are derived.
#[test]
fn matching_loop_saturates_at_the_generation_bound() {
    let input = r#"
domain Chain {
    function f(x: Int): Int
    function g(x: Int): Int
    axiom grows { @helium.depth("inf") forall x: Int :: { f(x) } f(x) == f(g(x)) }
}

method near(a: Int) {
    assert f(a) == f(g(g(g(a))))
}
"#;
    let (results, stats) = verify_all(input);
    assert!(outcome(&results, "near").is_ok());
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
    axiom step {{ @helium.depth("inf") forall i: Int :: {{ f(i) }} f(i) == f(i + 1) }}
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
/// and `b == nx^(B+1)(a)` makes them one.
#[test]
fn deferred_instance_is_built_once_its_match_becomes_shallow() {
    let nx = |k: u32| (0..k).fold("a".to_string(), |t, _| format!("nx({t})"));
    let program = |last: &str| {
        format!(
            r#"
domain Reach {{
    function nx(x: Ref): Ref
    function P(x: Ref): Bool
    axiom step {{ @helium.depth("inf") forall x: Ref :: {{ P(x) }} P(x) ==> P(nx(x)) }}
}}

method m(a: Ref, b: Ref, known: Bool)
    requires P(a)
    requires known == P(b)
{{
    assert P(nx(a))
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

/// A trigger set that states no depth is matched once on the way to a term: the
/// second step of the chain is left to Z3. With `@helium.depth("2")` the
/// e-graph takes it, and leaves the third. With `@helium.depth("0")` it
/// leaves the first.
#[test]
fn a_chain_is_as_long_as_its_trigger_set_states() {
    let program = |depth: &str, steps: u32| {
        let last = (0..steps).fold("a".to_string(), |t, _| format!("g({t})"));
        format!(
            r#"
domain Chain {{
    function f(x: Int): Int
    function g(x: Int): Int
    axiom grows {{ {depth} forall x: Int :: {{ f(x) }} f(x) == f(g(x)) }}
}}

method m(a: Int) {{
    assert f(a) == f({last})
}}
"#
        )
    };
    let stated = [
        (r#"@helium.depth("0")"#, 0),
        ("", 1),
        (r#"@helium.depth("2")"#, 2),
    ];
    for (depth, reach) in stated {
        let (results, stats) = verify_all(&program(depth, reach));
        assert!(outcome(&results, "m").is_ok());
        assert_eq!(stats.z3_timing.0.retries, 0, "the e-graph derives it");
        assert_eq!(stats.inst_generation_peak, u64::from(reach));

        let (results, stats) = verify_all(&program(depth, reach + 1));
        assert!(outcome(&results, "m").is_ok());
        assert_eq!(stats.z3_timing.0.retries, 1, "only Z3, with the axiom");
        assert!(stats.inst_deferred > 0);
    }
}

/// An `exists` states a depth as a `forall` does: known to be false, it is
/// instantiated along a chain of that length.
#[test]
fn a_negated_exists_has_the_depth_it_states() {
    let verified = |depth: &str| {
        let program = format!(
            r#"
domain Chain {{
    function p(i: Int): Bool
}}

method m()
    requires !({depth} exists i: Int :: {{ p(i) }} p(i) != p(i + 1))
    requires p(2)
{{
    assert p(4)
}}
"#
        );
        verify_named_method_with(&lower(&program), "m", &crate::Config::without_smt()).is_ok()
    };
    assert!(verified(r#"@helium.depth("2")"#));
    assert!(!verified(""), "the default ends the chain after one step");
}

/// A trigger set stated with two limits has the larger: its instances are
/// counted together, however the quantifier is stated. Here the default and
/// three, so a chain of three and no more.
#[test]
fn a_trigger_set_stated_twice_has_the_larger_limit() {
    let program = |steps: u32| {
        format!(
            r#"
domain Chain {{
    function p(i: Int): Bool
}}

method m()
    requires forall i: Int :: {{ p(i) }} p(i) == p(i + 1)
    requires @helium.depth("3") forall i: Int :: {{ p(i) }} p(i) == p(i + 1)
    requires p(0)
{{
    assert p({steps})
}}
"#
        )
    };
    let (results, stats) = verify_all(&program(3));
    assert!(outcome(&results, "m").is_ok());
    assert_eq!(stats.z3_timing.0.retries, 0, "the e-graph derives it");
    assert_eq!(stats.inst_generation_peak, 3);

    let (results, stats) = verify_all(&program(4));
    assert!(outcome(&results, "m").is_ok());
    assert_eq!(stats.z3_timing.0.retries, 1, "only Z3, with the quantifier");
    assert!(stats.inst_deferred > 0);
}

/// "Every value is one of the constructors" builds a value for each
/// constructor, and each of those matches it again. Its trigger set's limit
/// keeps that to the first round: the goal, which does not hold, fails after a
/// handful of instances instead of the `4^8` the generation bound allows (a
/// round is two instances deep).
#[test]
fn a_quantifier_that_feeds_itself_does_not_multiply() {
    let input = r#"
domain Msg {
    function A(x: Msg): Msg
    function B(x: Msg): Msg
    function C(x: Msg): Msg
    function D(x: Msg): Msg
    function a(t: Msg): Msg
    function b(t: Msg): Msg
    function c(t: Msg): Msg
    function d(t: Msg): Msg
    function Leaf(): Msg
    function tag(t: Msg): Int

    axiom { forall x: Msg :: { A(x) } tag(A(x)) == 1 && a(A(x)) == x }
    axiom { forall x: Msg :: { B(x) } tag(B(x)) == 2 && b(B(x)) == x }
    axiom { forall x: Msg :: { C(x) } tag(C(x)) == 3 && c(C(x)) == x }
    axiom { forall x: Msg :: { D(x) } tag(D(x)) == 4 && d(D(x)) == x }
    axiom { tag(Leaf()) == 0 }
    axiom { forall t: Msg :: { tag(t) }
        t == Leaf() || t == A(a(t)) || t == B(b(t)) || t == C(c(t)) || t == D(d(t)) }
}

method m(t: Msg) {
    assert tag(t) == 1
}
"#;
    let (results, stats) = verify_all(input);
    assert!(outcome(&results, "m").is_err());
    // The exhaustiveness instance at `t`, then a constructor's at each value.
    assert_eq!(stats.inst_generation_peak, 2);
    assert!(stats.inst_deferred > 0);
    assert!(stats.inst_matches < 100, "{} instances", stats.inst_matches);
}
