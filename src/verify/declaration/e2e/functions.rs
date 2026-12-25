//! Function-focused tests: permission threading through heap-dependent call
//! chains, distinct from the pure heap-free contract-propagation tests in
//! `mod.rs` (`function_post_propagates_transitively` and friends).

use super::*;

#[test]
fn heap_dep_call_chain_threads_footprint_through_two_hops() {
    // `outer` calls `inner`, which itself calls `get` -- the footprint
    // sufficiency check at each `Snap` must thread through both hops using
    // only the single `acc(x.f)` the top-level caller holds.
    let input = r#"
field f: Int

function get(x: Ref): Int
    requires acc(x.f)
{ x.f }

function inner(x: Ref): Int
    requires acc(x.f)
{ get(x) + 1 }

function outer(x: Ref): Int
    requires acc(x.f)
{ inner(x) + 1 }

method m(y: Ref)
    requires acc(y.f)
{
    var a: Int := outer(y)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "m");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn heap_dep_call_chain_missing_footprint_at_outer_hop_fails() {
    // Same chain, but `m` holds no permission at all -- the very first
    // `Snap` (at `outer`'s call site) must fail, not silently succeed
    // because a deeper hop happens to need less.
    let input = r#"
field f: Int

function get(x: Ref): Int
    requires acc(x.f)
{ x.f }

function inner(x: Ref): Int
    requires acc(x.f)
{ get(x) + 1 }

function outer(x: Ref): Int
    requires acc(x.f)
{ inner(x) + 1 }

method m(y: Ref)
{
    var a: Int := outer(y)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "m");
    assert!(
        matches!(result, Err(ref err) if matches!(err.root_cause(), VerifyError::InsufficientPermission)),
        "expected InsufficientPermission, got {result:?}"
    );
}

/// Only an `@opaque()` function with a body gets a token `f%open`, whether or not a call
/// reveals it.
#[test]
fn only_an_opaque_function_has_an_open_token() {
    let program = lower(
        r#"
@opaque() function hidden(i: Int): Int ensures result > i { i + 1 }
@opaque() function revealed(i: Int): Int { i + 1 }
function plain(i: Int): Int { i + 1 }

method m()
{
    assert hidden(3) > plain(3) && @reveal() revealed(3) == 4
}
"#,
    );
    let registry = crate::verify::func_registry::FuncRegistry::new(&program);
    let has_token = |name| registry.open_token(program.id(name).unwrap()).is_some();
    assert!(has_token("hidden"));
    assert!(has_token("revealed"));
    assert!(!has_token("plain"));
    assert!(!has_token("hidden#ensures"));
}

/// Marks set by hand on a domain function. Viper has no way to write them.
#[test]
fn a_mark_makes_a_parameter_injective() {
    let program = lower(
        r#"
domain D {
  function pair(first: Int, second: Int): D
  function wrap(n: Int): D
  function unwrap(d: D): D
  axiom { forall n: Int :: { unwrap(wrap(n)) } unwrap(wrap(n)) == pair(n, 0) }
}

method first(a: Int, b: Int, x: Int, y: Int)
  requires pair(a, x) == pair(b, y)
{
  assert a == b
}

method second(a: Int, b: Int, x: Int, y: Int)
  requires pair(a, x) == pair(b, y)
{
  assert x == y
}

method set_of_two(a: Int, b: Int, x: Int)
  requires a != b
{
  assert |Set(pair(a, x), pair(b, x))| == 2
}

method through_a_branch(a: Int, b: Int, x: Int, k: Bool)
  requires a != b && pair(a, x) == (k ? pair(a, x) : pair(b, x))
{
  assert k
}

// The solver needs the inverse of each application it is told of.
method by_cases(a: Int, b: Int, c: Int, d: Int, x: Int, z: D)
  requires a != c && a != d && b != c && b != d
  requires z == pair(a, x) || z == pair(b, x)
  requires z == pair(c, x) || z == pair(d, x)
{
  assert false
}

// It needs the inverse of `pair(a, 0)`, too, which it builds itself from the axiom.
method by_cases_of_an_axiom(a: Int, b: Int, c: Int, z: D)
  requires a != c && b != c
  requires z == wrap(a) || z == wrap(b)
  requires unwrap(z) == pair(c, 0)
{
  assert false
}
"#,
    );
    let mut marked = program.clone();
    let pair = marked.id("pair").unwrap();
    let vmir::Declaration::Function(f) = &mut marked.decls[pair] else {
        panic!("a domain function is a function");
    };
    f.params.mark_injective(0);
    for name in [
        "first",
        "set_of_two",
        "through_a_branch",
        "by_cases",
        "by_cases_of_an_axiom",
    ] {
        assert!(verify_named_method(&program, name).is_err(), "{name}");
        verify_named_method(&marked, name).unwrap();
    }
    assert!(verify_named_method(&marked, "second").is_err());
}

/// What a function is known for does not depend on whether another one has it as its
/// precondition.
#[test]
fn a_contract_keeps_its_injective_parameters() {
    let mut program = lower(
        r#"
domain D {
  function q(b: Bool): Bool
}

function uses(b: Bool): Int

method m(a: Bool, b: Bool)
  requires q(a) == q(b)
{
  assert a == b
}
"#,
    );
    let [q, uses] = ["q", "uses"].map(|name| program.id(name).unwrap());
    let vmir::Declaration::Function(f) = &mut program.decls[uses] else {
        panic!("a function is declared as one");
    };
    f.requires = Some(q);
    assert!(verify_named_method(&program, "m").is_err());
    let vmir::Declaration::Function(f) = &mut program.decls[q] else {
        panic!("a domain function is a function");
    };
    f.params.mark_injective(0);
    verify_named_method(&program, "m").unwrap();
}

#[test]
#[should_panic(expected = "function `f` has injective parameters")]
fn a_function_with_a_body_cannot_have_injective_parameters() {
    let mut program = lower("function f(n: Int): Bool { n > 0 } method m() { assert f(1) }");
    let f = program.id("f").unwrap();
    let vmir::Declaration::Function(f) = &mut program.decls[f] else {
        panic!("a function is declared as one");
    };
    f.params.mark_injective(0);
    let _ = verify_named_method(&program, "m");
}
