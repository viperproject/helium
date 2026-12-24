//! The axioms of a quantified chunk set's value map (see
//! `FuncRegistry::value_map`), built with the collection axioms' term language:
//!
//! ```text
//! forall m, a, v, r :: {lookup(store(m, a, v), r)}
//!     lookup(store(m, a, v), r) == (r == a ? v : lookup(m, r))
//! forall c, m1, m2, r :: {lookup(join(c, m1, m2), r)}
//!     lookup(join(c, m1, m2), r) == (c ? lookup(m1, r) : lookup(m2, r))
//! forall m, T, S :: {covers(restrict(m, T), S) is true}
//!     covers(restrict(m, T), S) ==> within(S, T)
//! forall m, T, S :: {restrict(restrict(m, T), S), within(S, T) is true}
//!     within(S, T) ==> restrict(restrict(m, T), S) == restrict(m, S)
//! ```
//!
//! Read-over-write and read-over-join are each one unconditional equation: the
//! e-graph's `ite` rule picks the branch once its condition is decided either
//! way. For the last two, see `heap::restrict`; what `lookup` gives of a restricted
//! map is said where its locations are defined. Ground per location kind (the map,
//! address and value types are fixed by it), so the recipes have no type parameters.
//!
//! Each axiom comes with the outermost function that no other axiom is about (`store`,
//! `join`, `covers`, `within`): it is stated where that function occurs, and nowhere else.

use super::{STerm, Skolems, Steps, eq, implies, ite, trigger, v};
use crate::verify::func_registry::ValueFunction;
use crate::verify::heap::LocationKind;
use crate::verify::lang::FuncId;
use crate::verify::quant::QuantRecipe;
use crate::verify::rewrite::PreparedTrigger;
use crate::vmir::{CollKind, Type};

/// The axioms of `kind`'s value map, its functions `f`, each with the function where it is stated.
pub(crate) fn recipes(kind: &LocationKind, f: ValueFunction) -> Vec<(FuncId, QuantRecipe)> {
    let addr = Type::Addr {
        group: kind.group,
        value: Box::new(kind.value.clone()),
        bound: kind.bound.clone(),
    };
    let map = Type::ValueMap(Box::new(addr.clone()));
    let lookup = |m, r| STerm::App(f.lookup, vec![m, r]);

    // Read-over-write. Binders: m, a, v, r.
    let (m, a, val, r) = (v(0), v(1), v(2), v(3));
    let stored = STerm::App(f.store, vec![m.clone(), a.clone(), val.clone()]);
    let read = lookup(stored, r.clone());
    let body = eq(read.clone(), ite(eq(r.clone(), a), val, lookup(m, r)));
    let over_write = axiom(
        kind,
        Box::new([map.clone(), addr.clone(), kind.value.clone(), addr.clone()]),
        &[(&read, None)],
        &body,
    );

    // Read-over-join. Binders: c, m1, m2, r.
    let (c, m1, m2, r) = (v(0), v(1), v(2), v(3));
    let joined = STerm::App(f.join, vec![c.clone(), m1.clone(), m2.clone()]);
    let read = lookup(joined, r.clone());
    let body = eq(read.clone(), ite(c, lookup(m1, r.clone()), lookup(m2, r)));
    let over_join = axiom(
        kind,
        Box::new([Type::Bool, map.clone(), map.clone(), addr.clone()]),
        &[(&read, None)],
        &body,
    );

    // The parts of a restricted map. Binders: m, T, S.
    let (m, all, part) = (v(0), v(1), v(2));
    let locs = Type::Locations(Box::new(addr));
    let bound: Box<[Type]> = Box::new([map, locs.clone(), locs]);
    let restrict = |m, s| STerm::App(f.restrict, vec![m, s]);
    let restricted = restrict(m.clone(), all.clone());
    let within = STerm::App(f.within, vec![part.clone(), all]);
    let covers = STerm::App(f.covers, vec![restricted.clone(), part.clone()]);
    let covered = axiom(
        kind,
        bound.clone(),
        &[(&covers, Some(true))],
        &implies(covers.clone(), within.clone()),
    );
    let twice = restrict(restricted, part.clone());
    let of_part = axiom(
        kind,
        bound,
        &[(&twice, None), (&within, Some(true))],
        &implies(within.clone(), eq(twice.clone(), restrict(m, part))),
    );

    vec![
        (f.store, over_write),
        (f.join, over_join),
        (f.covers, covered),
        (f.within, of_part),
    ]
}

/// The recipe of `forall bound :: {triggers} body`, each trigger with the value it must have.
fn axiom(
    kind: &LocationKind,
    bound: Box<[Type]>,
    triggers: &[(&STerm, Option<bool>)],
    body: &STerm,
) -> QuantRecipe {
    // The terms are all `App`s, `Bin`s and `Ite`s, so the collection kind,
    // element type and witnesses the builder carries are never consulted.
    let unused = CollKind::Seq;
    let skolems = Skolems { funcs: vec![] };
    let mut steps = Steps {
        next: bound.len(),
        insts: Vec::new(),
        kind: unused,
        tys: Box::new([kind.value.clone()]),
        skolems: &skolems,
    };
    let res = steps.emit(body);
    QuantRecipe {
        n_caps: 0,
        bound,
        n_tys: 0,
        own_tys: vec![],
        groups: vec![
            triggers
                .iter()
                .map(|&(term, must_be)| PreparedTrigger {
                    term: trigger(term, unused, std::slice::from_ref(&kind.value)),
                    must_be,
                })
                .collect(),
        ],
        insts: steps.insts,
        res,
        guard: None,
    }
}
