//! Tests that specifically combine two or more of permissions / predicates /
//! branching / functions in one shape, as opposed to the single-topic tests
//! in the sibling modules.

use super::*;

/// Only a unit that asks the solver something makes one. The quantified
/// permission is there because it is checked in a throwaway graph, which opens
/// a solver scope.
#[test]
fn a_solver_is_made_only_for_a_query() {
    let z3_timing = |assertion: &str| {
        let input = format!(
            r#"
field f: Int
method client(s: Set[Ref], x: Int, y: Int)
    requires forall r: Ref :: {{ r.f }} r in s ==> acc(r.f)
    requires x > 2 && y > x
{{
    assert {assertion}
}}
"#
        );
        let analyzed = crate::vmir::analyze(lower(&input)).expect("acyclic");
        let (results, _, stats) =
            crate::verify::verify_with_stats(&analyzed, &crate::Config::default());
        assert!(results.iter().all(|(_, r)| r.is_ok()), "{results:?}");
        stats.z3_timing
    };
    let unasked = z3_timing("x > 2");
    assert_eq!((unasked.calls, unasked.init), (0, 0.0));
    let asked = z3_timing("x + y > 5");
    assert!(asked.calls > 0 && asked.init > 0.0, "{asked:?}");
}

/// Taking permissions one by one asks many times whether a path can be taken (the goal
/// `false`). Once the rules have run, the graph knows most of the answers, and the known
/// comparisons are searched for fewer than one goal in five. If that came before the rules,
/// it would be done for half of them.
#[test]
fn comparisons_are_not_searched_for_every_path() {
    let calls: String = (0..8).map(|i| format!("    part(a, {i})\n")).collect();
    let input = format!(
        r#"
field f: Int
domain Array {{
    function loc(a: Array, i: Int): Ref
    function array(r: Ref): Array
    function index(r: Ref): Int
    axiom {{ forall a: Array, i: Int :: {{ loc(a, i) }} array(loc(a, i)) == a && index(loc(a, i)) == i }}
}}
method part(a: Array, i: Int)
    requires acc(loc(a, i).f)
    ensures acc(loc(a, i).f)
method client(a: Array, n: Int)
    requires 8 <= n
    requires forall i: Int :: {{ loc(a, i) }} 0 <= i && i < n ==> acc(loc(a, i).f)
{{
{calls}}}
"#
    );
    let analyzed = crate::vmir::analyze(lower(&input)).expect("acyclic");
    let (results, _, stats) =
        crate::verify::verify_with_stats(&analyzed, &crate::Config::default());
    assert!(results.iter().all(|(_, r)| r.is_ok()), "{results:?}");
    assert!(stats.linear_tried * 5 < stats.prove_calls, "{stats:?}");
}

#[test]
fn branch_selects_predicate_instance_by_argument() {
    // Which predicate instance gets folded depends on the branch; using
    // whichever one the taken branch actually established must work, and
    // must not accidentally borrow permission from the other instance.
    let input = r#"
field f: Int

predicate cell(r: Ref)
{ acc(r.f) }

method client(x: Ref, y: Ref, c: Bool)
{
    inhale acc(x.f) && acc(y.f)

    if (c) {
        fold cell(x)
    } else {
        fold cell(y)
    }

    if (c) {
        unfold cell(x)
        assert perm(x.f) == write
    } else {
        unfold cell(y)
        assert perm(y.f) == write
    }
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn heap_dep_function_call_guarded_by_branch_needs_fold_on_both_arms() {
    // A heap-dependent function's `Snap` needs the predicate footprint;
    // folding it on only one arm before a call that runs on both arms
    // must fail on the arm that didn't fold.
    let input = r#"
field f: Int

predicate cell(r: Ref)
{ acc(r.f) }

function get(r: Ref): Int
    requires acc(cell(r), write)
{
    unfolding acc(cell(r), write) in r.f
}

method client(r: Ref, c: Bool)
{
    inhale acc(r.f)

    if (c) {
        fold cell(r)
    }

    var a: Int := get(r)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(
        matches!(result, Err(ref err) if matches!(err.root_cause(), VerifyError::InsufficientPermission)),
        "expected InsufficientPermission, got {result:?}"
    );
}
