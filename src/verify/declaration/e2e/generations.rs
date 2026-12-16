//! Quantifier instance generations: a matching loop stops at the generation
//! bound, at a fixpoint, with every instance within the bound built.

use super::*;
use crate::verify::rewrite::forall::MAX_GENERATION;

fn verify_all(input: &str) -> (Vec<crate::verify::VerifyResult>, crate::verify::VerifyStats) {
    verify_config(input, &crate::Config::default())
}

fn verify_config(
    input: &str,
    config: &crate::Config,
) -> (Vec<crate::verify::VerifyResult>, crate::verify::VerifyStats) {
    let analyzed = crate::vmir::analyze(lower(input)).expect("acyclic");
    let (results, _, stats) = crate::verify::verify_with_stats(&analyzed, config);
    (results, stats)
}

/// Z3 off, so only the e-graph's instances decide, and
/// `triggers.guard_from_generation` at `from`.
fn egraph_only(from: u32) -> crate::Config {
    let mut config = crate::Config::without_z3();
    config.triggers.guard_from_generation = from;
    config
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
    axiom grows { forall x: Int :: { f(x) } f(x) == f(g(x)) }
}

method near(a: Int) {
    assert f(a) == f(g(g(g(a))))
}
"#;
    let (results, stats) = verify_all(input);
    assert!(outcome(&results, "near").is_ok());
    assert_eq!(stats.sat_bound_stops, 0, "the loop must end at a fixpoint");
    assert_eq!(stats.inst_generation_peak, u64::from(MAX_GENERATION));
    assert!(stats.inst_deferred > 0);
}

/// `f(i) == f(i + 1)` from `f(0)`: reaching `f(d)` takes the instance at
/// `i = d - 1`, whose binding is the literal a generation-`(d - 1)` instance
/// folded. Depth `MAX_GENERATION` is derived, one more is not: the e-graph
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
    requires f(0)
{{
    assert f({d})
}}
"#
        )
    };
    let (results, stats) = verify_all(&program(MAX_GENERATION));
    assert!(outcome(&results, "m").is_ok());
    assert_eq!(stats.z3_timing.0.retries, 0, "the e-graph derives it");
    assert_eq!(stats.sat_bound_stops, 0);
    let (results, stats) = verify_all(&program(MAX_GENERATION + 1));
    assert!(outcome(&results, "m").is_ok());
    assert_eq!(stats.z3_timing.0.retries, 1, "only Z3, with the axiom");
    assert_eq!(stats.sat_bound_stops, 0);
}

/// An instance deferred at the bound is not forgotten: once a union makes its
/// binding shallow, it is built. `P(nx(a))` is the program's; the loop then
/// builds `nx^k(a)` at generation `k - 1`, so the instance at `nx^(B+1)(a)`
/// (`B = MAX_GENERATION`) is deferred, and naming that term with a program
/// variable `b` makes it generation 0.
#[test]
fn deferred_instance_is_built_once_its_binding_becomes_shallow() {
    let nx = |k: u32| (0..k).fold("a".to_string(), |t, _| format!("nx({t})"));
    let program = |last: &str| {
        format!(
            r#"
domain Reach {{
    function nx(x: Ref): Ref
    function P(x: Ref): Bool
    axiom step {{ forall x: Ref :: {{ P(x) }} P(x) ==> P(nx(x)) }}
}}

method m(a: Ref, b: Ref)
    requires P(a)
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

/// `P(x) ==> f(x) == f(nx(x))` on `{f(x)}`: each instance builds the next
/// trigger term, and `P` is known of none of them. The instance on the
/// program's own `f(a)` is built anyway, the one after it waits.
const CONDITIONAL_CHAIN: &str = r#"
domain Chain {
    function P(x: Ref): Bool
    function nx(x: Ref): Ref
    function f(x: Ref): Int
    axiom step { forall x: Ref :: { f(x) } P(x) ==> f(x) == f(nx(x)) }
}
"#;

#[test]
fn a_loop_stops_where_its_condition_is_unknown() {
    let input = format!(
        "{CONDITIONAL_CHAIN}\nmethod m(a: Ref)\n{{\n    assume f(a) == 1\n    assert f(a) > 0\n    assert false\n}}"
    );
    let (results, stats) = verify_config(&input, &egraph_only(2));
    assert!(outcome(&results, "m").is_err());
    assert_eq!(stats.inst_generation_peak, 1);
    assert_eq!(stats.inst_deferred, 0);
    assert!(stats.inst_guard_skips > 0);
    // Switched off, only the generation bound ends it.
    let (_, stats) = verify_config(&input, &egraph_only(0));
    assert_eq!(stats.inst_generation_peak, u64::from(MAX_GENERATION));
    assert!(stats.inst_deferred > 0);
}

/// The second instance is skipped while `P(nx(a))` is unknown (the first
/// `assert` saturates without it) and built once it is assumed: a skipped
/// instance is not remembered as done.
#[test]
fn a_deep_instance_is_built_once_its_condition_is_known() {
    let body = |learn: &str| {
        format!(
            "{CONDITIONAL_CHAIN}\nmethod m(a: Ref)\n{{\n    assume P(a) && f(a) == 1\n    assert f(nx(a)) == 1\n    {learn}\n    assert f(nx(nx(a))) == 1\n}}"
        )
    };
    // `f(nx(nx(a)))` in the goal does not help: the missing step is at `nx(a)`.
    let (results, _) = verify_config(&body("assume P(nx(a))"), &egraph_only(2));
    assert!(
        outcome(&results, "m").is_ok(),
        "{:?}",
        outcome(&results, "m")
    );
    let (results, _) = verify_config(&body(""), &egraph_only(2));
    assert!(outcome(&results, "m").is_err());
}
