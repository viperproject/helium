//! The raise pass: recognized relation axioms become VMIR relation
//! declarations (`vmir::RelationProps`, `vmir::Extremum`, `vmir::Rule`), and
//! the verifier reads its [`Theory`] back from those declarations.
//!
//! | [`Shape`] | declaration |
//! |---|---|
//! | `Transitive`, `Reflexive`, `Symmetric`, `Antisymmetric` | the property on `R` |
//! | `Top { rel, top }` | `#[top(R)]` on `top`, plus the rule `R(top(), top())` unless `R` is reflexive |
//! | `Generates { base: E, rel: R }` | `rule: E(a,b) ==> R(a,b)` |
//! | `Exclusive { base: E, neg: N }` | `rule: E(a,c) && E(b,c) && a != b ==> N(a,b)` |
//! | `Propagates { rel: R, neg: N }` | `rule: R(a,b) && N(b,c) ==> !R(a,c)` |
//!
//! Each row is equivalent to its shape. `Top` needs the extra rule because the
//! declared extremum is the weak `∀a ≠ t. R(a,t)`; `Exclusive` needs one rule,
//! not two, because swapping `a` and `b` gives `N(b,a)`.
//!
//! A raised axiom is kept, with [`Axiom::raised`](crate::vmir::Axiom::raised)
//! set: e-matching skips it and the declarations stand in for it, but its
//! `forall` stays asserted so the Z3 rung still reads it. Removing it waits for
//! the Z3 lowering of the declarations.

use crate::vmir::{
    Declaration, Extremum, MemberId, Premise, Program, RelArg, RelLit, RelationProps, Rule, Type,
    check_relations,
};

use super::{Shape, Theory, extract_relations};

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
    let mut tops: Vec<(MemberId, MemberId, MemberId)> = Vec::new(); // (axiom, rel, top)
    for &(axiom, shape) in &found.axioms {
        if raise_one(&mut raised, axiom, shape) {
            if let Shape::Top { rel, top } = shape {
                tops.push((axiom, rel, top));
            }
            let Declaration::Axiom(ax) = &mut raised.decls[axiom] else {
                unreachable!("the recognizer classifies axioms only");
            };
            ax.raised = true;
        }
    }
    // `Top` is `∀a. R(a, top())`, so it includes `R(top(), top())`, which the
    // declared extremum leaves to reflexivity.
    for (axiom, rel, top) in tops {
        if !props(&raised, rel).is_some_and(|p| p.reflexive) {
            let t = RelArg::Const(top);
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
        | Shape::Symmetric { rel }
        | Shape::Antisymmetric { rel } => {
            let Some(f) = relation_fn(p, rel) else {
                return false;
            };
            let props = f.relation.get_or_insert_with(RelationProps::default);
            match shape {
                Shape::Transitive { .. } => props.transitive = true,
                Shape::Reflexive { .. } => props.reflexive = true,
                Shape::Symmetric { .. } => props.symmetric = true,
                _ => props.antisymmetric = true,
            }
            true
        }
        Shape::Top { rel, top } => {
            if relation_fn(p, rel).is_none() {
                return false;
            }
            let sort = sort(p, rel);
            let Some(Declaration::Function(f)) = p.decls.get_mut(top) else {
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
                None => f.extremum = Some(Extremum::Top(rel)),
                Some(Extremum::Top(r)) if r == rel => {}
                Some(_) => return false,
            }
            true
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

impl Theory {
    /// The theory the `relation-closure` rule decides, read from `program`'s
    /// relation declarations: the inverse of [`raise_relations`].
    ///
    /// Panics on a declaration the current rule cannot decide (irreflexive,
    /// total, bottom, or a rule of another form): until the matrix engine
    /// replaces it, ignoring one would silently drop facts.
    pub(crate) fn from_program(program: &Program) -> Theory {
        let mut shapes = Vec::new();
        let unsupported = |what: &str, id: MemberId| -> ! {
            unimplemented!(
                "relation declaration `{}`: {what} is not supported by relation-closure yet",
                program.name(id)
            )
        };
        let reflexive = |rel| props(program, rel).is_some_and(|p| p.reflexive);
        // Ground `R(t(), t())` rules, by `(R, t)`: they complete a `Top`.
        let mut self_loops = Vec::new();
        for (id, decl) in program.decls.iter_enumerated() {
            match decl {
                Declaration::Function(f) => {
                    if let Some(p) = f.relation {
                        if p.irreflexive {
                            unsupported("Irreflexive", id);
                        }
                        if p.total {
                            unsupported("Total", id);
                        }
                        let flags = [
                            (p.transitive, Shape::Transitive { rel: id }),
                            (p.reflexive, Shape::Reflexive { rel: id }),
                            (p.symmetric, Shape::Symmetric { rel: id }),
                            (p.antisymmetric, Shape::Antisymmetric { rel: id }),
                        ];
                        shapes.extend(flags.into_iter().filter_map(|(on, s)| on.then_some(s)));
                    }
                    match f.extremum {
                        Some(Extremum::Top(rel)) => shapes.push(Shape::Top { rel, top: id }),
                        Some(Extremum::Bottom(_)) => unsupported("bottom", id),
                        None => {}
                    }
                }
                Declaration::Rule(rule) => match rule_shape(rule) {
                    Some(RuleShape::Shape(s)) => shapes.push(s),
                    Some(RuleShape::SelfLoop(rel, t)) => self_loops.push((rel, t)),
                    None => unsupported("this rule form", id),
                },
                _ => {}
            }
        }
        // `relation-closure` treats a top as `∀a. R(a, top())`, so it needs
        // `R(top(), top())` from reflexivity or a ground rule.
        for s in &shapes {
            if let Shape::Top { rel, top } = *s
                && !reflexive(rel)
                && !self_loops.contains(&(rel, top))
            {
                unsupported("a top of a non-reflexive relation without R(top, top)", top);
            }
        }
        Theory::from_shapes(shapes)
    }
}

enum RuleShape {
    Shape(Shape),
    /// `R(t(), t())`
    SelfLoop(MemberId, MemberId),
}

/// The [`Shape`] a rule spells, exactly as [`raise_one`] writes it.
fn rule_shape(rule: &Rule) -> Option<RuleShape> {
    use RelArg::{Const, Var};
    let pos = |l: &RelLit| l.pos.then_some((l.rel, l.args));
    let concl = &rule.conclusion;
    match (rule.vars.len(), rule.premises.as_slice()) {
        (0, []) => match (concl.pos, concl.args) {
            (true, [Const(t), Const(u)]) if t == u => Some(RuleShape::SelfLoop(concl.rel, t)),
            _ => None,
        },
        (2, [Premise::Rel(e)]) => match (pos(e)?, pos(concl)?) {
            ((base, [Var(0), Var(1)]), (rel, [Var(0), Var(1)])) => {
                Some(RuleShape::Shape(Shape::Generates { base, rel }))
            }
            _ => None,
        },
        (
            3,
            [
                Premise::Rel(e1),
                Premise::Rel(e2),
                Premise::Ne(Var(0), Var(1)),
            ],
        ) => match (pos(e1)?, pos(e2)?, pos(concl)?) {
            ((b1, [Var(0), Var(2)]), (b2, [Var(1), Var(2)]), (neg, [Var(0), Var(1)]))
                if b1 == b2 =>
            {
                Some(RuleShape::Shape(Shape::Exclusive { base: b1, neg }))
            }
            _ => None,
        },
        (3, [Premise::Rel(r), Premise::Rel(n)]) if !concl.pos => {
            match (pos(r)?, pos(n)?, (concl.rel, concl.args)) {
                ((r1, [Var(0), Var(1)]), (neg, [Var(1), Var(2)]), (r2, [Var(0), Var(2)]))
                    if r1 == r2 =>
                {
                    Some(RuleShape::Shape(Shape::Propagates { rel: r1, neg }))
                }
                _ => None,
            }
        }
        _ => None,
    }
}
