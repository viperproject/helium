//! Permission-accounting focused tests: fractional merges, aliasing via
//! over-permissioning, chained exhales, conditional permission amounts.

use super::*;

#[test]
fn fractional_perm_merge_reads_back_summed() {
    // Two disjoint-fraction inhales of the same chunk must merge additively.
    let input = r#"
field f: Int

method client(x: Ref)
{
    inhale acc(x.f, 1/4)
    inhale acc(x.f, 1/2)

    assert perm(x.f) == 3/4
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn chained_partial_exhales_exceeding_held_fails() {
    // Two sequential partial exhales that together exceed the held
    // permission must be rejected on the second, not silently clamped to 0.
    let input = r#"
field f: Int

method client(x: Ref)
{
    inhale acc(x.f, 3/4)

    exhale acc(x.f, 1/2)
    exhale acc(x.f, 1/2)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(
        matches!(result, Err(ref err) if matches!(err.root_cause(), VerifyError::InsufficientPermission)),
        "expected InsufficientPermission, got {result:?}"
    );
}

#[test]
fn conditional_perm_amount_exhaled_by_same_condition() {
    // A conditionally-inhaled permission amount can be exhaled back by the
    // same condition, regardless of which branch `b` takes.
    let input = r#"
field f: Int

method client(x: Ref, b: Bool)
{
    inhale b ? acc(x.f, 1/1) : acc(x.f, 1/2)

    exhale b ? acc(x.f, 1/1) : acc(x.f, 1/2)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn conditional_perm_amount_wrong_branch_exhale_fails() {
    // Exhaling the amount for the OTHER branch unconditionally must fail:
    // only 1/2 was inhaled, but a full 1/1 is demanded unconditionally.
    let input = r#"
field f: Int

method client(x: Ref)
{
    inhale acc(x.f, 1/2)

    exhale acc(x.f, 1/1)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(
        matches!(result, Err(ref err) if matches!(err.root_cause(), VerifyError::InsufficientPermission)),
        "expected InsufficientPermission, got {result:?}"
    );
}

#[test]
fn heap_dep_call_with_fractional_share_suffices() {
    // Function preconditions are lowered to **wildcards** (a function only needs
    // *some* positive share to read), so a heap-dependent call requires only a
    // positive fraction at the call site — not the written amount. Holding 1/2
    // when the callee's `requires acc(x.f)` names the full amount now suffices
    // (the wildcard exhale assumes `w < 1/2`). Contrast
    // `heap_dep_call_without_permission_fails`: holding *no* permission still
    // fails, since a wildcard cannot be taken from an empty location.
    let input = r#"
field f: Int

function get(x: Ref): Int
    requires acc(x.f)
{ x.f }

method m(y: Ref)
    requires acc(y.f, 1/2)
{
    var a: Int := get(y)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "m");
    assert!(
        result.is_ok(),
        "a positive fractional share satisfies a wildcard precondition, got {result:?}"
    );
}

#[test]
fn conditionally_held_perm_reads_back_gated() {
    // A guard-hoisted merge stores a conditionally-held chunk as a flat guard
    // cube over a guard-free `1/1` amount. A `perm()` read must reconstruct that
    // gating (`perm_value`), or it reports the chunk as fully held on the arm
    // that gave it away — and `assert acc(x.f, write)` then succeeds on a state
    // where `exhale acc(x.f)` fails.
    let input = r#"
field f: Int

method client(x: Ref, b: Bool)
    requires acc(x.f)
{
    if (b) { } else { exhale acc(x.f) }

    assert acc(x.f, write)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(
        result.is_err(),
        "permission is only held on the `b` arm, got {result:?}"
    );
}

#[test]
fn conditionally_held_perm_expression_is_not_write() {
    // Same defect through the `perm()` expression itself: the amount is
    // `b ? 1/1 : 0`, so neither `== write` nor `== none` is provable.
    let input = r#"
field f: Int

method client(x: Ref, b: Bool)
    requires acc(x.f)
{
    if (b) { } else { exhale acc(x.f) }

    assert perm(x.f) == write
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(
        result.is_err(),
        "perm(x.f) is `b ? 1/1 : 0`, got {result:?}"
    );
}

#[test]
fn unconditionally_held_perm_still_reads_back_full() {
    // Guard-gating must not cost the ordinary case: with both arms keeping the
    // permission the chunk carries no residual guard and reads back as `write`.
    let input = r#"
field f: Int

method client(x: Ref, b: Bool)
    requires acc(x.f)
{
    if (b) { } else { }

    assert acc(x.f, write)
    assert perm(x.f) == write
    exhale acc(x.f, write)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn injectivity_is_only_assumed_on_inhale_when_requested() {
    let p = lower(
        r#"
field f: Int
method receive(xs: Seq[Ref]) {
    inhale forall i: Int :: 0 <= i && i < |xs| ==> acc(xs[i].f)
}
method reachable(xs: Seq[Ref]) {
    inhale forall i: Int :: 0 <= i && i < |xs| ==> acc(xs[i].f)
    assert false
}
method undefined(xs: Seq[Ref]) {
    inhale forall i: Int :: 0 <= i && i <= |xs| ==> acc(xs[i].f)
}
method take(xs: Seq[Ref]) {
    exhale forall i: Int :: 0 <= i && i < |xs| ==> acc(xs[i].f)
}
method negative(x: Ref) {
    inhale forall y: Ref :: y == x ==> acc(y.f, -write)
}
"#,
    );
    let mut config = crate::Config::default();
    let injective = |e: VerifyError| {
        matches!(
            e.root_cause(),
            VerifyError::SideCondition("quantified permission might not be injective")
        )
    };
    assert!(verify_named_method(&p, "receive").is_err_and(injective));
    config.prover.assume_injectivity_on_inhale = true;
    verify_named_method_with(&p, "receive", &config).unwrap();
    assert!(
        verify_named_method_with(&p, "reachable", &config)
            .is_err_and(|e| matches!(e.root_cause(), VerifyError::AssertionFailed))
    );
    assert!(
        verify_named_method_with(&p, "undefined", &config).is_err_and(|e| matches!(
            e.root_cause(),
            VerifyError::SideCondition("sequence index may be out of bounds")
        ))
    );
    assert!(verify_named_method_with(&p, "take", &config).is_err_and(injective));
    assert!(
        verify_named_method_with(&p, "negative", &config).is_err_and(|e| matches!(
            e.root_cause(),
            VerifyError::SideCondition("permission may be negative")
        ))
    );
}

/// `source` with `callee#requires` changed to a resource whose amounts are per share,
/// and every call of `callee` made at a half of it. There is no syntax for such a call.
fn with_half_calls(source: &str) -> vmir::Program {
    let mut program = lower(source);
    let requires = program
        .id("callee#requires")
        .expect("callee has a precondition");
    let half = vmir::Literal::Real(num::BigRational::new(1.into(), 2.into()));
    for decl in program.decls.iter_mut() {
        match decl {
            vmir::Declaration::Resource(r)
                if program.interner.resolve(&r.name) == "callee#requires" =>
            {
                r.amounts = vmir::Amounts::PerShare;
            }
            vmir::Declaration::Method(m) => {
                for inst in m.blocks.iter_mut().flat_map(|b| b.body.iter_mut()) {
                    if let InstKind::Heap(HeapInst::Exhale { call, perm, .. }) = &mut inst.kind
                        && call.resource == requires
                    {
                        *perm = vmir::PermVal::Amount(Val::Literal(half.clone()));
                    }
                }
            }
            _ => {}
        }
    }
    vmir::analyze(program)
        .expect("a resource per share may be used at a half")
        .program
}

/// The amounts of a resource are per share because it says so, not because it is a
/// predicate: a method called at a half of its precondition takes a half of each amount.
#[test]
fn a_precondition_per_share_is_taken_at_a_half() {
    let program = with_half_calls(
        r#"
field f: Int

method callee(x: Ref, y: Ref)
  requires acc(x.f) && acc(y.f)

method takes_two_halves(x: Ref)
  requires acc(x.f)
{
  callee(x, x)
}

method keeps_a_half(x: Ref, y: Ref)
  requires acc(x.f) && acc(y.f)
{
  callee(x, y)
  assert perm(x.f) == 1/2
}

method is_not_dead(x: Ref)
  requires acc(x.f)
{
  callee(x, x)
  assert false
}
"#,
    );
    verify_named_method(&program, "takes_two_halves").unwrap();
    verify_named_method(&program, "keeps_a_half").unwrap();
    assert!(verify_named_method(&program, "is_not_dead").is_err());
}

/// The other side: its body concludes nothing from the limit of a location.
#[test]
fn a_precondition_per_share_does_not_tell_locations_apart() {
    let source = r#"
field f: Int

function different(b: Bool): Bool
  requires b
{ true }

method callee(x: Ref, y: Ref)
  requires acc(x.f) && acc(y.f) && different(x != y)
"#;
    verify_named_resource(&lower(source), "callee#requires").unwrap();
    assert!(verify_named_resource(&with_half_calls(source), "callee#requires").is_err());
}

/// `source`, where the function `different` requires the whole of each location. The
/// translation makes every amount there a `wildcard`, which has no limit.
fn with_whole_amounts(source: &str) -> (vmir::Program, MemberId) {
    let mut program = lower(source);
    let requires = program.id("different#requires").unwrap();
    let vmir::Declaration::Resource(r) = &mut program.decls[requires] else {
        panic!("a precondition with permissions is a resource");
    };
    for inst in &mut r.body.insts {
        if let InstKind::Heap(HeapInst::Add { perm, .. }) = &mut inst.kind {
            *perm = vmir::PermVal::write();
        }
    }
    (program, requires)
}

fn make_exact(program: &mut vmir::Program, resource: MemberId) {
    if let vmir::Declaration::Resource(r) = &mut program.decls[resource] {
        r.amounts = vmir::Amounts::Exact;
    }
}

/// A function opens its precondition as a whole, but a call shows only shares of it. So
/// its body concludes nothing from the limit of a location.
#[test]
fn a_function_does_not_tell_the_locations_of_its_precondition_apart() {
    let (mut program, requires) = with_whole_amounts(
        r#"
field f: Int

function different(x: Ref, y: Ref): Bool
  requires acc(x.f) && acc(y.f)
  ensures x != y
{ true }

method wrong(x: Ref)
  requires acc(x.f)
{
  assert different(x, x)
  assert false
}
"#,
    );
    let analyzed = vmir::analyze(program.clone()).unwrap().program;
    assert!(verify_named_function(&analyzed, "different").is_err());
    assert!(verify_named_method(&analyzed, "wrong").is_err());
    // Nor if it does not name what it opens as its precondition.
    let mut unnamed = program.clone();
    let id = unnamed.id("different").unwrap();
    let vmir::Declaration::Function(f) = &mut unnamed.decls[id] else {
        unreachable!()
    };
    f.requires = None;
    assert!(verify_named_function(&unnamed, "different").is_err());
    // A precondition with exact amounts is one that nobody can call or open.
    make_exact(&mut program, requires);
    assert!(vmir::analyze(program).is_err());
}

/// The same for the postcondition of a function.
#[test]
fn a_function_postcondition_does_not_tell_the_locations_of_its_precondition_apart() {
    let (program, _) = with_whole_amounts(
        r#"
field f: Int

function needs(b: Bool): Bool
  requires b
{ true }

function different(x: Ref, y: Ref): Bool
  requires acc(x.f) && acc(y.f)
  ensures needs(x != y)
"#,
    );
    assert!(verify_named_function(&program, "different#ensures").is_err());
}

/// The same for the postcondition of a method, which opens the precondition to read the
/// old state.
#[test]
fn a_postcondition_does_not_tell_the_locations_of_its_precondition_apart() {
    let source = r#"
field f: Int

function needs(b: Bool): Bool
  requires b
{ true }

method callee(x: Ref, y: Ref)
  requires acc(x.f) && acc(y.f)
  ensures old(x.f) == old(x.f) && needs(x != y)
"#;
    assert!(verify_named_resource(&with_half_calls(source), "callee#ensures").is_err());
    verify_named_resource(&lower(source), "callee#ensures").unwrap();
}

/// A call in the body of a quantifier asks for a share like any other call.
#[test]
fn a_call_in_a_quantifier_does_not_use_an_exact_resource() {
    let mut program = lower(
        r#"
field f: Int

function get(x: Ref): Int
  requires acc(x.f)
{ x.f }

method reads(s: Set[Ref])
  requires forall x: Ref :: { x in s } x in s ==> acc(x.f)
{
  assert forall x: Ref :: { x in s } x in s ==> get(x) == get(x)
}
"#,
    );
    vmir::analyze(program.clone()).unwrap();
    let requires = program.id("get#requires").unwrap();
    make_exact(&mut program, requires);
    assert!(matches!(
        vmir::analyze(program),
        Err(vmir::AnalysisError::IllFormed(e)) if e.rule.contains("whose amounts are exact")
    ));
}

/// The contract of a method is taken at `write`, however that is written.
#[test]
fn a_contract_with_exact_amounts_is_used_as_a_whole() {
    use vmir::{BinOp, Inst, PermVal, PureInst, Type};
    let program = lower(
        r#"
field f: Int

method m(x: Ref)
  requires acc(x.f)
  ensures acc(x.f)
{}
"#,
    );
    let at = |first: i32, second: i32| {
        let part = |n: i32| {
            let part = num::BigRational::new(n.into(), 4.into());
            vmir::Val::Literal(vmir::Literal::Real(part))
        };
        let sum = PureInst::Binary(BinOp::AddR, part(first), part(second));
        let mut program = program.clone();
        let id = program.id("m").unwrap();
        let vmir::Declaration::Method(m) = &mut program.decls[id] else {
            unreachable!()
        };
        let values = m.iter_insts().filter(|i| match &i.kind {
            InstKind::Pure(..) => true,
            InstKind::Heap(hi) => hi.yields_val(),
            _ => false,
        });
        let sum_at = vmir::Val::Temp(values.count());
        let body = &mut m.blocks.last_mut().unwrap().body;
        let exhale = body
            .iter()
            .rposition(|i| matches!(i.kind, InstKind::Heap(HeapInst::Exhale { .. })));
        let exhale = exhale.unwrap();
        let InstKind::Heap(HeapInst::Exhale { perm, .. }) = &mut body[exhale].kind else {
            unreachable!()
        };
        *perm = PermVal::Amount(sum_at);
        let sum = InstKind::Pure(Type::Real, sum);
        body.insert(
            exhale,
            Inst::new(crate::position::Position::NOWHERE, Default::default(), sum),
        );
        let analyzed = vmir::analyze(program).unwrap().program;
        verify_named_method(&analyzed, "m")
    };
    at(2, 2).unwrap();
    assert!(at(1, 2).is_err());
}
