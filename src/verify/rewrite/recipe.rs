//! Axiom recipes and instance building: the pure forms an axiom or function body
//! is recorded as (`AxiomPure`/`AxiomInst`), and the machinery that materializes
//! one into the e-graph under a substitution.
//!
//! Independent of quantifiers — `forall` triggering (see `super::forall`) is one
//! consumer of `build_instance`, and function unfolding is another.

use egg::{EGraph, Id};

use crate::verify::analysis::ConstFold;
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::vmir::{BinOp, CollKind, CollOp, Literal, Polarity, Type, Val};

use super::*;

/// A pure step of a prepared body. Mirrors the `PureInst` subset legal in an
/// axiom, with every callee resolved to its verifier `FuncId` up front (the
/// applier has no registry access). Its type arguments are ground, except in a
/// generic axiom's quantifier, where they may mention its `Generic(i)` until an
/// instantiation substitutes them ([`AxiomInst::node`]).
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum AxiomPure {
    Binary(BinOp, Val, Val),
    Ternary(Val, Val, Val),
    RealCast(Val),
    App {
        func: FuncId,
        type_args: Vec<Type>,
        args: Vec<Val>,
    },
    Coll {
        tys: Box<[Type]>,
        op: CollOp,
        args: Vec<Val>,
    },
    CollLit {
        kind: CollKind,
        elem_ty: Type,
        elem: Val,
    },
}

/// One instruction of a prepared body: a value-producing pure step, an
/// assumption (stitched from a callee's `#ensures`) merged with `true`, or a
/// nested `forall` — materialized as a [`Symbolic::Forall`] node whose capture
/// children are resolved through the *enclosing* instance's temps, so an outer
/// instantiation bakes its σ into the inner quantifier and the generic rule picks
/// the new node up on the next iteration.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum AxiomInst {
    Val(AxiomPure),
    Assume(Val),
    Forall {
        recipe: RecipeId,
        /// The inner node's type payload (see [`Symbolic::Forall`]), in the
        /// enclosing body's type parameters: open (`Generic(i)`) until the
        /// enclosing instantiation substitutes it.
        type_args: Vec<Type>,
        caps: Vec<Val>,
    },
    /// A callee's `f%pre(args)` presence token, materialized alongside the
    /// application it accompanies (the eval walk's `declaration.rs` counterpart
    /// adds both at a value-position call). Like [`Self::Assume`] it occupies **no**
    /// temp slot: its value is never read, so temp numbering stays the inst
    /// numbering of the body it was prepared from.
    ///
    /// `guards` is the **body-internal** path condition of the call that produced
    /// the token (a `forall` body's `i > 0 ==> g(i) == ..` puts `i > 0` here), in
    /// body-temp space, outermost-first. Released as `guards ==> token` inside the
    /// enclosing gate, so instantiating the quantifier at a σ where the condition
    /// fails does not fire the callee's own axioms.
    Token {
        func: FuncId,
        /// The call's type arguments: the token is per instantiation, like the
        /// application it accompanies.
        type_args: Vec<Type>,
        args: Vec<Val>,
        guards: Vec<(Val, Polarity)>,
    },
}

impl AxiomInst {
    /// Construct a step once, substituting types as we go. The builder supplies
    /// e-class IDs, while a guard probe supplies operand positions for folding.
    pub(super) fn node(&self, types: &[Type], mut get: impl FnMut(&Val) -> Id) -> Option<Symbolic> {
        let ty = |t: &Type| {
            if types.is_empty() {
                t.clone()
            } else {
                t.subst_generics(types)
            }
        };
        let subst = |ts: &[Type]| ts.iter().map(ty).collect();
        Some(match self {
            Self::Val(v) => match v {
                AxiomPure::Binary(op, l, r) => Symbolic::Binary(*op, [get(l), get(r)]),
                AxiomPure::Ternary(c, t, e) => Symbolic::Ite([get(c), get(t), get(e)]),
                AxiomPure::RealCast(v) => Symbolic::RealCast(get(v)),
                AxiomPure::App {
                    func,
                    type_args,
                    args,
                } => Symbolic::FuncApp(*func, subst(type_args), args.iter().map(get).collect()),
                AxiomPure::Coll { tys, op, args } => {
                    Symbolic::Coll(subst(tys), *op, args.iter().map(get).collect())
                }
                AxiomPure::CollLit {
                    kind,
                    elem_ty,
                    elem,
                } => Symbolic::CollLit(*kind, Box::new(ty(elem_ty)), get(elem)),
            },
            Self::Forall {
                recipe,
                type_args,
                caps,
            } => Symbolic::Forall(*recipe, subst(type_args), caps.iter().map(get).collect()),
            Self::Token {
                func,
                type_args,
                args,
                ..
            } => Symbolic::FuncApp(*func, subst(type_args), args.iter().map(get).collect()),
            Self::Assume(_) => return None,
        })
    }
}

/// Add a prepared body (of an axiom, a quantifier, or a function definition) to
/// the e-graph, seeding the value slots with `vals_seed` (the captures ++
/// bound-variable σ for a quantifier, the arguments for a function definition;
/// empty for a closed axiom). Runs the body's `Assume`s (merging each with
/// `true`) and returns the changed e-classes together with the body's `res`
/// e-class id. The caller decides how to discharge `res` (an axiom merges it
/// with `true`; a quantifier guards it; a function unfold unions it with the
/// call e-class).
pub(crate) fn build_instance(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    insts: &[AxiomInst],
    res: &Val,
    vals_seed: &[Id],
    changed: &mut Vec<Id>,
) -> Id {
    let vals = build_instance_vals(egraph, insts, vals_seed, changed);
    resolve_val(egraph, &vals, res)
}

/// [`build_instance`], additionally releasing the truth of each temp in
/// `token_steps` — the orphan `g%pre(gargs)` tokens a resource recipe carries
/// (see [`BodyRecipe::token_steps`](crate::verify::cert::BodyRecipe::token_steps)).
/// Rebuilding a step only *adds* the token node, which makes `g` materializable;
/// merging it with `true` is what activates `g`'s own axioms, and is what lets a
/// contract-introduced function application unfold at a client.
///
/// Two guard layers apply, outer first. `outer` is the **graft site's** path
/// condition: a resource grafted on one arm of a branch must not release its
/// callees' axioms on the other, exactly as a function call's token carries the
/// pc it was minted under. (There is no enclosing `f%pre` truth to inherit — a
/// resource has no pre-token — so this is the whole outer gate.) Then each
/// token's own **body-internal** guards: a call under a condition inside the
/// resource body must not release its callee's axioms where that condition fails.
///
/// Viper scopes an `unfolding`'s *heap*, not the facts derived under it —
/// `joiner.join` resets `h`/`g`/`oldHeaps` and re-assumes the recorded path
/// conditions in `conditionalized` form (`Joiner.scala`,
/// `PathConditions.scala:263`). So a token minted inside one legitimately
/// outlives it, guarded by the branch conditions it was derived under, which is
/// what `outer` carries.
/// The conjunction of a guard cube as one boolean e-class, `None` when empty.
/// `And` has no e-node — a conjunction is `ite(a, b, false)` and a negated
/// literal is `ite(g, false, true)`, matching the encoding elsewhere.
fn cube_id(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    guards: &[(Id, crate::vmir::Polarity)],
) -> Option<Id> {
    if guards.is_empty() {
        return None;
    }
    let true_ = egraph.add(Symbolic::Lit(Literal::Bool(true)));
    let false_ = egraph.add(Symbolic::Lit(Literal::Bool(false)));
    let mut acc = true_;
    for (g, pol) in guards.iter().rev() {
        acc = match pol {
            Polarity::Positive => egraph.add(Symbolic::Ite([*g, acc, false_])),
            Polarity::Negative => egraph.add(Symbolic::Ite([*g, false_, acc])),
        };
    }
    Some(acc)
}

pub(crate) fn build_instance_releasing_tokens(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    insts: &[AxiomInst],
    res: &Val,
    vals_seed: &[Id],
    token_steps: &[crate::verify::cert::TokenStep],
    outer: &[(Id, crate::vmir::Polarity)],
    changed: &mut Vec<Id>,
) -> Id {
    // Most recipes propagate no callee token, and then this *is* `build_instance`.
    if token_steps.is_empty() {
        return build_instance(egraph, insts, res, vals_seed, changed);
    }
    let vals = build_instance_vals(egraph, insts, vals_seed, changed);
    // One cube node for the whole graft, not one guard spine per token: a
    // footprint with `t` tokens under a `d`-deep pc costs `d + t` nodes this way
    // instead of `d * t`. `And` has no e-node (booleans are `Ite`-only), so the
    // cube is `ite(g1, ite(g2, .., true), false)` and `ite-reduce` collapses it
    // wherever the literals are known.
    let cube = cube_id(egraph, outer);
    for ts in token_steps {
        let tok = resolve_val(egraph, &vals, &ts.token);
        let inner = fold_guards(egraph, &vals, &ts.guards, tok);
        let true_ = egraph.add(Symbolic::Lit(Literal::Bool(true)));
        let rel = match cube {
            None => inner,
            Some(c) => egraph.add(Symbolic::Ite([c, inner, true_])),
        };
        if egraph.union(rel, true_) {
            changed.push(egraph.find(rel));
        }
    }
    resolve_val(egraph, &vals, res)
}

/// Resolve a recipe-space `Val` against a built instance's temp slots.
pub(super) fn resolve_val(egraph: &mut EGraph<Symbolic, ConstFold>, vals: &[Id], v: &Val) -> Id {
    match v {
        Val::Temp(n) => vals[*n],
        Val::Literal(lit) => egraph.add(Symbolic::Lit(lit.clone())),
    }
}

/// [`build_instance`], but returning the **full** temp-slot map (seed ++ one
/// `Id` per step) so the caller can resolve several recipe values against one
/// built instance (a function definition's `res` plus its exported facts).
pub(crate) fn build_instance_vals(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    insts: &[AxiomInst],
    vals_seed: &[Id],
    changed: &mut Vec<Id>,
) -> Vec<Id> {
    build_instance_vals_guarded(egraph, insts, vals_seed, changed, None, &[])
}

/// [`build_instance_vals`] with the enclosing release gate, so a `g%pre` token
/// the body propagates is released as `token_guard ==> g%pre(gargs)` rather than
/// outright. Pass the guard the enclosing release itself sits behind: a
/// function unfold's `f%pre(fargs)` class, or a quantifier's own e-class. `None`
/// releases the propagated token unguarded (status quo).
pub(crate) fn build_instance_vals_guarded(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    insts: &[AxiomInst],
    vals_seed: &[Id],
    changed: &mut Vec<Id>,
    token_guard: Option<Id>,
    types: &[Type],
) -> Vec<Id> {
    let mut vals: Vec<Id> = vals_seed.to_vec();
    for inst in insts {
        let release = match inst {
            AxiomInst::Assume(v) => resolve_val(egraph, &vals, v),
            _ => {
                let node = inst.node(types, |v| resolve_val(egraph, &vals, v)).unwrap();
                // A collection equality shares its class with the untyped one.
                let eq = match &node {
                    Symbolic::Coll(_, op, args) if op.is_eq() => Some([args[0], args[1]]),
                    _ => None,
                };
                let id = egraph.add(node);
                if let Some(args) = eq {
                    let other = egraph.add(Symbolic::Binary(BinOp::Eq, args));
                    if egraph.union(id, other) {
                        changed.push(egraph.find(id))
                    }
                }
                let AxiomInst::Token { guards, .. } = inst else {
                    vals.push(id);
                    continue;
                };
                // A presence token occupies no temp. Its own guards sit inside
                // the enclosing function or quantifier's release condition.
                let guarded = fold_guards(egraph, &vals, guards, id);
                if let Some(g) = token_guard {
                    let t = egraph.add(Symbolic::Lit(Literal::Bool(true)));
                    egraph.add(Symbolic::Ite([g, guarded, t]))
                } else {
                    guarded
                }
            }
        };
        let t = egraph.add(Symbolic::Lit(Literal::Bool(true)));
        if egraph.union(release, t) {
            changed.push(egraph.find(release))
        }
    }
    vals
}
