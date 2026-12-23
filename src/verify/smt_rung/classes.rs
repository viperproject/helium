//! E-classes: the type of each, and the constant that stands for it.

use super::expr::Expr;
use super::sorts::sort;
use crate::HashMap;
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::lang::Symbolic;
use crate::verify::smt::{Op, Sort, Term};
use crate::vmir::{BinOp, Polarity, Type};

/// What `pc |- goal` asks the solver to refute: the path condition's literals
/// and the negated goal.
pub(super) fn build_query(ctxt: &mut VerifyContext, goal: Id, pc: &[(Id, Polarity)]) -> Vec<Term> {
    pc.iter()
        .chain([&(goal, Polarity::Negative)])
        .map(|(id, polarity)| {
            let c = class_const_given_sort(ctxt, *id, &Sort::Bool).term;
            match polarity {
                Polarity::Positive => c,
                Polarity::Negative => Term::op(Op::Not, [c]),
            }
        })
        .collect()
}

/// The constant `c_{r}` of `id`'s current root `r`, at `sort`. At the class's
/// sort it is made on first use and cached in [`SmtTranslation::consts`](super::SmtTranslation::consts).
///
/// A caller may ask at another sort: an operand is read at its parameter's
/// sort, which can differ from the class's. That gets a constant of its own,
/// never cached: a different constant (see [`SmtTranslation::declare_fun`](super::SmtTranslation::declare_fun)), so
/// the fact it is in says nothing about the class. Weaker, still sound. So does
/// a class without a certain sort, whose merges never reached the solver either.
pub(super) fn class_const_given_sort(ctxt: &mut VerifyContext, id: Id, sort: &Sort) -> Expr {
    let root = ctxt.egraph.find(id);
    let i = usize::from(root);
    if let Some(Some(c)) = ctxt.smt.consts.get(i)
        && c.sort == *sort
    {
        return c.clone();
    }
    let c = ctxt.smt.constant(format!("c_{root}"), sort);
    let cached = ctxt.smt.consts.get(i).is_some_and(Option::is_some);
    if !cached && class_type(ctxt, root).is_some_and(|ty| self::sort(ctxt, &ty) == *sort) {
        let consts = &mut ctxt.smt.consts;
        if consts.len() <= i {
            consts.resize(i + 1, None);
        }
        consts[i] = Some(c.clone());
    }
    c
}

/// The operands `args`, each read at the sort of its parameter.
pub(super) fn operand_consts(ctxt: &mut VerifyContext, args: &[Id], params: &[Type]) -> Vec<Expr> {
    assert_eq!(args.len(), params.len(), "one operand for each parameter");
    args.iter()
        .zip(params)
        .map(|(arg, ty)| {
            let sort = sort(ctxt, ty);
            class_const_given_sort(ctxt, *arg, &sort)
        })
        .collect()
}

/// `None` when the class's type is not certain (see [`class_type`]).
pub(super) fn class_const(ctxt: &mut VerifyContext, id: Id) -> Option<Expr> {
    let typ = class_type(ctxt, id)?;
    let sort = sort(ctxt, &typ);
    Some(class_const_given_sort(ctxt, id, &sort))
}

/// The type of e-class `id` (translation.typ, "Class sorts"), or `None` when no
/// node of the class has a certain type. Unlike `types::infer_type` this never
/// takes the first typed node of a class unchecked: without a sort the class
/// cannot be declared, so its facts are
/// left out instead.
///
/// Cached per canonical id. Only `Some` is cached: a type survives merges,
/// "unknown" may not.
pub(super) fn class_type(ctxt: &mut VerifyContext, id: Id) -> Option<Type> {
    // Take the cache out so `ctxt` can be borrowed immutably (and the class's
    // nodes iterated in place) while the cache is filled.
    let mut cache = std::mem::take(&mut ctxt.smt.class_types);
    let ty = cached_class_type(ctxt, &mut cache, &mut Vec::new(), id);
    ctxt.smt.class_types = cache;
    ty
}

/// `visiting` holds the classes whose `Ite` nodes are being followed, so an
/// `Ite` cycle back into one of them counts as uncertain instead of looping.
fn cached_class_type(
    ctxt: &VerifyContext,
    cache: &mut HashMap<Id, Type>,
    visiting: &mut Vec<Id>,
    id: Id,
) -> Option<Type> {
    let id = ctxt.egraph.find(id);
    if let Some(ty) = cache.get(&id) {
        return Some(ty.clone());
    }
    if visiting.contains(&id) {
        return None;
    }
    let nodes = ctxt.egraph.class_terms(id);
    // Nodes with a type of their own first: no recursion, and nearly every
    // class has one.
    let ty = nodes
        .iter()
        .find_map(|n| local_node_type(ctxt, n))
        .or_else(|| {
            visiting.push(id);
            let ty = nodes.iter().find_map(|n| match n {
                Symbolic::Ite([_, then, els]) => cached_class_type(ctxt, cache, visiting, *then)
                    .or_else(|| cached_class_type(ctxt, cache, visiting, *els)),
                _ => None,
            });
            visiting.pop();
            ty
        });
    debug_assert!(
        ty.as_ref().is_none_or(|ty| nodes
            .iter()
            .filter_map(|n| local_node_type(ctxt, n))
            .all(|other| other == *ty)),
        "e-class {id} mixes types"
    );
    if let Some(ty) = &ty {
        cache.insert(id, ty.clone());
    }
    ty
}

/// The type of one e-node from the node alone, or `None` when it is not
/// certain. An `Ite` takes its branches' type, so it is `None` here and left to
/// [`cached_class_type`].
fn local_node_type(ctxt: &VerifyContext, node: &Symbolic) -> Option<Type> {
    match node {
        Symbolic::Lit(lit) => Some(crate::verify::types::lit_type(lit)),
        Symbolic::Fresh(u) => ctxt.fresh_types.get(u).cloned(),
        Symbolic::Binary(op, _) => match op {
            BinOp::Eq | BinOp::LtI | BinOp::LtR => Some(Type::Bool),
            // Arithmetic yields its operand type.
            _ => op.sort(),
        },
        Symbolic::RealCast(_) => Some(Type::Real),
        Symbolic::Forall(..) => Some(Type::Bool),
        Symbolic::Ite(_) => None,
        Symbolic::FuncApp(f, tys, _) => Some(ctxt.func_ret_type(*f, tys)),
        Symbolic::CollLit(kind, elem_ty, _) => Some(Type::coll(*kind, [(**elem_ty).clone()])),
        Symbolic::Coll(tys, op, _) => Some(op.result_type(tys)),
    }
}
