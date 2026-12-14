//! The raise pass: recognized relation axioms become VMIR relation
//! declarations (`vmir::RelationProps`, `vmir::Extremum`, `vmir::Rule`), and
//! the verifier reads its [`Theory`] back from those declarations.
//!
//! | [`Shape`] | declaration |
//! |---|---|
//! | `Transitive`, `Reflexive`, `Irreflexive`, `Symmetric`, `Antisymmetric` | the property on `R` |
//! | `Asymmetric` | `irreflexive` and `antisymmetric` on `R` |
//! | `Trichotomous` | `total` on `R` |
//! | `Top { rel, top }` | `#[top(R)]` on `top`, plus the rule `R(top(), top())` unless `R` is reflexive |
//! | `Bottom { rel, bottom }` | `#[bottom(R)]` on `bottom`, plus the rule `R(bottom(), bottom())` unless `R` is reflexive |
//! | `Minimal { rel, c }` | `#[bottom(R)]` on `c`, only once `R` is irreflexive, antisymmetric and total |
//! | `Maximal { rel, c }` | `#[top(R)]` on `c`, likewise |
//! | `Generates { base: E, rel: R }` | `rule: E(a,b) ==> R(a,b)` |
//! | `Exclusive { base: E, neg: N }` | `rule: E(a,c) && E(b,c) && a != b ==> N(a,b)` |
//! | `Propagates { rel: R, neg: N }` | `rule: R(a,b) && N(b,c) ==> !R(a,c)` |
//!
//! Each row is equivalent to its shape. `Top` and `Bottom` need the extra rule
//! because the declared extremum is the weak `∀a ≠ t. R(a,t)`; `Exclusive`
//! needs one rule, not two, because swapping `a` and `b` gives `N(b,a)`.
//!
//! `Minimal` and `Maximal` are the exception: `∀a. ¬R(a,c)` alone is no
//! declaration (a rule may name only an extremum constant). But in a strict
//! total order (irreflexive, antisymmetric, total — all raised from other
//! axioms) it is equivalent to the weak bottom `∀a ≠ c. R(c,a)`: totality
//! turns "nothing below" into "below everything else", and antisymmetry plus
//! irreflexivity turn it back. So the raised axioms together stay equivalent
//! to the declarations together. Otherwise the axiom stays in e-matching.
//!
//! A raised axiom is kept, with [`Axiom::raised`](crate::vmir::Axiom::raised)
//! set: e-matching skips it and the declarations stand in for it, but its
//! `forall` stays asserted so the Z3 rung still reads it. Removing it waits for
//! the Z3 lowering of the declarations.

use crate::vmir::{
    Declaration, Extremum, MemberId, Premise, Program, RelArg, RelLit, RelationProps, Rule, Type,
    check_relations,
};

use super::{Shape, extract_relations};

/// Raise every recognized relation axiom of `program` (see the module docs).
///
/// An axiom whose shape names a member outside the declaration fragment (a
/// `unique` relation, a constant that is already the extremum of another
/// relation, …) is left alone. If the raised declarations fail the fragment
/// check ([`check_relations`]), nothing is raised: the program is left as it was.
/// `SILVER_OXIDE_NO_RELATIONS` turns the pass off: every axiom is e-matched.
///
/// Recognition builds throwaway verifier contexts, which reset the per-unit
/// instantiation memo: run it before verification, never inside a unit.
pub fn raise_relations(program: &mut Program) {
    if std::env::var_os("SILVER_OXIDE_NO_RELATIONS").is_some() {
        return;
    }
    // Recognition saturates throwaway e-graphs; keep that work out of the
    // run's cost metrics, which describe the verification itself.
    let before = crate::verify::stats::with_stats(std::mem::take);
    let found = extract_relations(program);
    drop(crate::verify::rewrite::take_rule_timing());
    crate::verify::stats::with_stats(|s| *s = before);
    if found.axioms.is_empty() {
        return;
    }
    let mut raised = program.clone();
    let mut extrema: Vec<(MemberId, MemberId, MemberId)> = Vec::new(); // (axiom, rel, constant)
    let mut strict: Vec<(MemberId, MemberId, MemberId, Extremum)> = Vec::new(); // (axiom, rel, c, ext)
    for &(axiom, shape) in &found.axioms {
        match shape {
            // Decided below, once every property of `rel` is known.
            Shape::Minimal { rel, c } => strict.push((axiom, rel, c, Extremum::Bottom(rel))),
            Shape::Maximal { rel, c } => strict.push((axiom, rel, c, Extremum::Top(rel))),
            _ => {
                if raise_one(&mut raised, axiom, shape) {
                    match shape {
                        Shape::Top { rel, top: c } | Shape::Bottom { rel, bottom: c } => {
                            extrema.push((axiom, rel, c))
                        }
                        _ => {}
                    }
                    mark_raised(&mut raised, axiom);
                }
            }
        }
    }
    // A minimal (maximal) element of a strict total order is its weak bottom
    // (top); see the module docs.
    for (axiom, rel, c, ext) in strict {
        let strict_total =
            props(&raised, rel).is_some_and(|p| p.irreflexive && p.antisymmetric && p.total);
        if strict_total && set_extremum(&mut raised, rel, c, ext) {
            mark_raised(&mut raised, axiom);
        }
    }
    // `Top` is `∀a. R(a, top())`, so it includes `R(top(), top())`, which the
    // declared extremum leaves to reflexivity; `Bottom` likewise.
    for (axiom, rel, c) in extrema {
        if !props(&raised, rel).is_some_and(|p| p.reflexive) {
            let t = RelArg::Const(c);
            push_rule(&mut raised, axiom, 0, vec![], lit(rel, t, t, true));
        }
    }
    // Fragment only: the declarations are equivalent to the raised axioms, so
    // they are consistent exactly when those axioms are.
    match check_relations(&raised, false) {
        Ok(()) => *program = raised,
        // `raise_one` already kept to the fragment, so this is a mismatch
        // between the two: keep the axioms as they are.
        Err(e) => eprintln!("[relations] not raised: {e}"),
    }
}

/// Raise one axiom; `false` if a member it names is outside the fragment.
fn raise_one(p: &mut Program, axiom: MemberId, shape: Shape) -> bool {
    let (a, b, c) = (RelArg::Var(0), RelArg::Var(1), RelArg::Var(2));
    match shape {
        Shape::Transitive { rel }
        | Shape::Reflexive { rel }
        | Shape::Irreflexive { rel }
        | Shape::Symmetric { rel }
        | Shape::Antisymmetric { rel }
        | Shape::Asymmetric { rel }
        | Shape::Trichotomous { rel } => {
            let Some(f) = relation_fn(p, rel) else {
                return false;
            };
            let props = f.relation.get_or_insert_with(RelationProps::default);
            match shape {
                Shape::Transitive { .. } => props.transitive = true,
                Shape::Reflexive { .. } => props.reflexive = true,
                Shape::Irreflexive { .. } => props.irreflexive = true,
                Shape::Symmetric { .. } => props.symmetric = true,
                Shape::Antisymmetric { .. } => props.antisymmetric = true,
                Shape::Asymmetric { .. } => {
                    props.irreflexive = true;
                    props.antisymmetric = true;
                }
                _ => props.total = true,
            }
            true
        }
        Shape::Top { rel, top } => set_extremum(p, rel, top, Extremum::Top(rel)),
        Shape::Bottom { rel, bottom } => set_extremum(p, rel, bottom, Extremum::Bottom(rel)),
        Shape::Minimal { .. } | Shape::Maximal { .. } => {
            unreachable!("raised by `raise_relations` once the order is known")
        }
        Shape::Generates { base, rel } => {
            if relation_fn(p, base).is_none() || relation_fn(p, rel).is_none() {
                return false;
            }
            let premises = vec![Premise::Rel(lit(base, a, b, true))];
            push_rule(p, axiom, 2, premises, lit(rel, a, b, true));
            true
        }
        Shape::Exclusive { base, neg } => {
            if relation_fn(p, base).is_none() || relation_fn(p, neg).is_none() {
                return false;
            }
            let premises = vec![
                Premise::Rel(lit(base, a, c, true)),
                Premise::Rel(lit(base, b, c, true)),
                Premise::Ne(a, b),
            ];
            push_rule(p, axiom, 3, premises, lit(neg, a, b, true));
            true
        }
        Shape::Propagates { rel, neg } => {
            if relation_fn(p, rel).is_none() || relation_fn(p, neg).is_none() {
                return false;
            }
            let premises = vec![
                Premise::Rel(lit(rel, a, b, true)),
                Premise::Rel(lit(neg, b, c, true)),
            ];
            push_rule(p, axiom, 3, premises, lit(rel, a, c, false));
            true
        }
    }
}

fn mark_raised(p: &mut Program, axiom: MemberId) {
    let Declaration::Axiom(ax) = &mut p.decls[axiom] else {
        unreachable!("the recognizer classifies axioms only");
    };
    ax.raised = true;
}

/// Declare the constant `c` the extremum `ext` of `rel`; `false` if `rel` or
/// `c` cannot carry it (not an abstract constant of `rel`'s sort, or already
/// another extremum).
fn set_extremum(p: &mut Program, rel: MemberId, c: MemberId, ext: Extremum) -> bool {
    if relation_fn(p, rel).is_none() {
        return false;
    }
    let sort = sort(p, rel);
    let Some(Declaration::Function(f)) = p.decls.get_mut(c) else {
        return false;
    };
    let abstract_const = f.params.is_empty()
        && f.body.is_none()
        && f.requires.is_none()
        && f.ensures.is_none()
        && f.ty_params.count() == 0
        && f.relation.is_none()
        && f.ret == sort;
    if !abstract_const {
        return false;
    }
    match f.extremum {
        None => f.extremum = Some(ext),
        Some(e) if e == ext => {}
        Some(_) => return false,
    }
    true
}

/// `rel` as a mutable function, if it may carry relation declarations: the
/// recognizer's relation symbols, minus constants.
fn relation_fn(p: &mut Program, rel: MemberId) -> Option<&mut crate::vmir::Function> {
    if !super::is_relation_symbol(p, rel) {
        return None;
    }
    match &mut p.decls[rel] {
        Declaration::Function(f) if !f.unique && f.extremum.is_none() => Some(f),
        _ => None,
    }
}

fn props(p: &Program, rel: MemberId) -> Option<RelationProps> {
    match &p.decls[rel] {
        Declaration::Function(f) => f.relation,
        _ => None,
    }
}

/// The sort of relation symbol `rel`.
fn sort(p: &Program, rel: MemberId) -> Type {
    match &p.decls[rel] {
        Declaration::Function(f) => f.params.iter().next().expect("binary").clone(),
        _ => unreachable!("a relation symbol is a function"),
    }
}

fn lit(rel: MemberId, a: RelArg, b: RelArg, pos: bool) -> RelLit {
    RelLit {
        rel,
        args: [a, b],
        pos,
    }
}

/// Append a rule named after `axiom`, over `vars` binders of the conclusion's
/// sort. Appending keeps every existing `MemberId`.
fn push_rule(
    p: &mut Program,
    axiom: MemberId,
    vars: usize,
    premises: Vec<Premise>,
    conclusion: RelLit,
) {
    let name = match &p.decls[axiom] {
        Declaration::Axiom(ax) => ax.name,
        _ => unreachable!("the recognizer classifies axioms only"),
    };
    let vars = vec![sort(p, conclusion.rel); vars];
    p.decls.push(Declaration::Rule(Rule {
        name,
        vars,
        premises,
        conclusion,
    }));
}
