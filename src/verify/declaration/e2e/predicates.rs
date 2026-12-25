//! Predicate-focused tests: fold/unfold body conjuncts, argument-identity,
//! and pure (heap-free) predicate bodies.

use super::*;

#[test]
fn fold_checks_body_conjunct_not_just_field_presence() {
    // `zeroed`'s body pairs a heap chunk with a pure constraint on its
    // value. Folding when the constraint doesn't hold must fail, not just
    // check the field is present.
    let input = r#"
field f: Int

predicate zeroed(r: Ref)
{ acc(r.f) && r.f == 0 }

method client(r: Ref)
{
    inhale acc(r.f)
    r.f := 1

    fold zeroed(r)
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(
        result.is_err(),
        "fold should fail when the body conjunct r.f == 0 doesn't hold, got {result:?}"
    );
}

#[test]
fn unfold_without_held_permission_fails() {
    // Unfolding a predicate instance the method never inhaled must fail.
    let input = r#"
field f: Int

predicate cell(r: Ref)
{ acc(r.f) }

method client(r: Ref)
{
    unfold cell(r)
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
fn predicate_argument_identity_keeps_instances_independent() {
    // Folding/unfolding `cell(x)` must not touch the permission held for
    // `cell(y)` when `x != y` -- instances are identified by argument.
    let input = r#"
field f: Int

predicate cell(r: Ref)
{ acc(r.f) }

method client(x: Ref, y: Ref)
{
    inhale acc(x.f) && acc(y.f) && x != y

    fold cell(x)

    assert perm(y.f) == write
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn pure_bool_predicate_body_carries_fact_through_unfold() {
    // A predicate body with NO heap access, just a pure boolean: inhaling
    // `q(false)` assumes `false` in the path even though there's no chunk
    // to produce, so unfolding must deliver that fact. Same shape of bug
    // class as `../../../cases/pred_merge.vpr` (a pure conjunct hiding
    // inside a predicate body that a syntactic-only framer could drop).
    let input = r#"
predicate q(b: Bool)
{ b }

method client()
{
    inhale acc(q(false))
    unfold q(false)

    assert false
}
"#;
    let program = lower(input);
    let result = verify_named_method(&program, "client");
    assert!(result.is_ok(), "expected Ok, got {result:?}");
}

#[test]
fn a_definition_grows_with_its_arms() {
    // The arms of an enum, each with a call in front of its permission and all of them
    // behind the same long condition. A walk states the token of each call once, and
    // shares the steps of the condition: one more arm costs the same whatever their number.
    let steps = |arms: usize| {
        let any: Vec<String> = (0..arms).map(|i| format!("tag(x.f) == {i}")).collect();
        let arm = |i| format!("(tag(x.f) == {i} ==> acc(arm(x, {i})))");
        let slots: Vec<String> = (0..arms).map(arm).collect();
        let program = lower(&format!(
            r#"
field f: Int
function tag(n: Int): Int requires 0 <= n
predicate arm(x: Ref, i: Int)
predicate enumeration(x: Ref) {{ acc(x.f) && 0 <= x.f && ({}) && {} }}
"#,
            any.join(" || "),
            slots.join(" && ")
        ));
        let mut alloc = crate::verify::func_registry::FuncRegistry::new(&program);
        let (certs, _, _) = build_all_certs(&program, &crate::Config::default(), &mut alloc);
        let definition = &certs[&program.id("enumeration#body").expect("the resource")];
        assert_eq!(definition.footprint.len(), arms + 1);
        let tokens = definition
            .footprint
            .iter()
            .map(|slot| slot.tokens.steps.len());
        tokens.sum::<usize>() + definition.bool.steps.len()
    };
    let (four, eight, twelve) = (steps(4), steps(8), steps(12));
    assert!(four < eight, "the arms have steps: {four}, {eight}");
    assert_eq!(
        twelve - eight,
        eight - four,
        "{four}, {eight}, {twelve} steps"
    );
}

/// An inhale only names the Boolean of its resource: without the `assume` behind it, the
/// permissions are there and nothing else.
#[test]
fn an_inhale_does_not_assume_its_boolean() {
    let source = r#"
field f: Int
predicate cell(x: Ref) { acc(x.f) && 0 <= x.f }

method opens(x: Ref)
  requires acc(cell(x))
  ensures acc(x.f) && 0 <= x.f
{
  unfold acc(cell(x))
}

method writes(x: Ref)
  requires acc(cell(x))
  ensures acc(x.f)
{
  unfold acc(cell(x))
  x.f := x.f + 1
}
"#;
    let program = lower(source);
    let mut without_assumes = lower(source);
    for name in ["opens", "writes"] {
        verify_named_method(&program, name).unwrap();
        let id = without_assumes.id(name).expect("declared above");
        let vmir::Declaration::Method(method) = &mut without_assumes.decls[id] else {
            panic!("`{name}` is a method");
        };
        for block in method.blocks.iter_mut() {
            block
                .body
                .retain(|inst| !matches!(inst.kind, InstKind::Assume(_)));
        }
    }
    let without_assumes = vmir::analyze(without_assumes).expect("no cycle").program;
    verify_named_method(&without_assumes, "writes").unwrap();
    assert!(matches!(
        verify_named_method(&without_assumes, "opens"),
        Err(e) if matches!(e.root_cause(), VerifyError::AssertionFailed)
    ));
}
