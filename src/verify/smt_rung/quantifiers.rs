//! A quantifier recipe as a quantified term with its triggers.

use super::classes::class_const;
use super::collections::{coll_to_smt_checked, coll_unit_checked};
use super::expr::{Expr, app, binary, ite, to_real};
use super::functions::{apply_function_checked, param_types};
use super::nodes::literal_to_smt;
use super::sorts::{sort, type_args};
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::lang::RecipeId;
use crate::verify::quant::RecipeTable;
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, TermHead};
use crate::verify::smt::{Binder, Quantifier, Sort, Symbol, Term};
use crate::vmir::{BinOp, Polarity, Type, Val};

/// The weight of a collection axiom's Z3 quantifier: an instance costs this
/// much more than its generation, so Z3 stops instantiating sooner along a
/// chain. Z3 has no generation bound like the e-graph's, and the
/// concatenation-index axioms build an index term the next one matches
/// (`t[i - |s|]`, then `(s ++ t)[n + |s|]`, ...); each new index on a sorted
/// sequence then pairs with every other one in a `{s[i], s[j]}` trigger. At
/// weight 0 `insert_sorted` runs out of resources after 18k instances; at 10
/// it is proved with 2.5k. The set axioms get the same weight: their
/// membership axioms feed each other new `x in s` terms the same way.
const COLL_AXIOM_WEIGHT: u32 = 10;

/// Recipe `rid` at the ground type arguments `tys`, with captures `caps`, as a
/// quantifier, the captures read as the capture classes' constants. `None`
/// when a capture has no certain sort or a body step does not fit its
/// operands' sorts. A generic quantifier holds at every type, so each instance
/// is sound on its own (see `instantiate::forall_type_args` for which ones are asserted).
pub(super) fn forall_to_smt(
    ctxt: &mut VerifyContext,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Id],
    says: Says,
) -> Option<Term> {
    // Lock a clone of the `Arc`, so the guard borrows this local and `ctxt` stays
    // free for `&mut`. Nothing in the SMT rung interns, so no writer can wait on it.
    let table = std::sync::Arc::clone(ctxt.alloc.quant_table());
    let table = table.read().expect("recipe table lock");
    let caps: Vec<Expr> = caps
        .iter()
        .map(|c| class_const(ctxt, *c))
        .collect::<Option<_>>()?;
    translate_for_all(ctxt, &table, rid, tys, &caps, says)
}

/// What a quantified term says at each binding.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Says {
    /// What the quantifier says.
    Body,
    /// What the check of its body has shown about the calls in it, besides their
    /// preconditions: that the locations they read are held
    /// ([`Calls::shown`](crate::verify::rewrite::Calls::shown)).
    Shown,
}

/// Recipe `rid` at type arguments `tys` (ground) with its captures bound to
/// `caps`, as `∀ b. {triggers} res`.
///
/// The body is walked like `Body::build` walks it into the
/// e-graph, over the same canonical space: `caps ++ binders ++ one slot per
/// step`, so the environment grows exactly as its temps do. The recipe's
/// guard is left out: it only decides when the e-graph builds an instance and
/// is no part of what the quantifier says.
///
/// A nested `Forall` is translated in place, its captures resolved in this
/// environment (they may be this quantifier's binders). The recipe's calls are
/// no part of what the quantifier says: they are stated behind its token, which
/// the solver sees as an unexplained boolean constant.
///
/// Each step is a `let` around the body, since a later step may use it
/// several times (see [`Term`]).
///
/// Binder names carry the recipe id, which keeps a nested quantifier's apart
/// from its encloser's (a recipe never contains itself).
fn translate_for_all(
    ctxt: &mut VerifyContext,
    table: &RecipeTable,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Expr],
    says: Says,
) -> Option<Term> {
    let recipe = table.get(rid);
    debug_assert_eq!(
        recipe.n_caps,
        caps.len(),
        "capture arity of forall#{}",
        rid.0
    );
    debug_assert_eq!(recipe.n_tys, tys.len(), "type arity of forall#{}", rid.0);
    let bounds: Vec<(Symbol, Sort)> = recipe
        .bound
        .iter()
        .enumerate()
        .map(|(i, ty)| {
            let s = sort(ctxt, &ty.subst_generics(tys));
            (Symbol::from(format!("q{}@b{i}", rid.0)), s)
        })
        .collect();
    let bound_terms: Vec<Expr> = bounds.iter().map(|(x, s)| app(x, &[], s)).collect();
    let mut lookup: Vec<Expr> = caps.iter().chain(&bound_terms).cloned().collect();
    let mut steps: Vec<(Symbol, Term)> = Vec::new();
    let mut step = |value: Expr| {
        let name = Symbol::from(format!("q{}@t{}", rid.0, steps.len()));
        steps.push((name.clone(), value.term));
        app(&name, &[], &value.sort)
    };
    for instr in &recipe.insts {
        match instr {
            AxiomInst::Val(pure) => {
                let value = translate_axiom_pure(ctxt, &lookup, tys, pure)?;
                lookup.push(step(value));
            }
            AxiomInst::Forall {
                recipe,
                type_args,
                caps,
            } => {
                let inner_tys: Vec<Type> =
                    type_args.iter().map(|t| t.subst_generics(tys)).collect();
                let inner_caps: Vec<Expr> = caps
                    .iter()
                    .map(|v| translate_val(ctxt, &lookup, v))
                    .collect();
                let inner =
                    translate_for_all(ctxt, table, *recipe, &inner_tys, &inner_caps, Says::Body)?;
                lookup.push(step(Expr::bool(inner)));
            }
        }
    }
    let body = match says {
        Says::Body => translate_val(ctxt, &lookup, &recipe.res).of_sort(&Sort::Bool)?,
        Says::Shown => {
            let shown = table.calls(rid).into_iter().flat_map(|c| c.shown());
            let shown = shown.cloned().collect::<Vec<_>>();
            let facts = shown.iter().map(|call| {
                let types: Vec<Type> = call
                    .type_args
                    .iter()
                    .map(|t| t.subst_generics(tys))
                    .collect();
                let args: Vec<Expr> = (call.args.iter())
                    .map(|v| translate_val(ctxt, &lookup, v))
                    .collect();
                let mut fact = apply_function_checked(ctxt, &call.token, &types, &args)?;
                for (guard, polarity) in call.guards.iter().rev() {
                    let guard = translate_val(ctxt, &lookup, guard);
                    let otherwise = Expr::bool(Term::bool(true));
                    fact = match polarity {
                        Polarity::Positive => ite(guard, fact, otherwise)?,
                        Polarity::Negative => ite(guard, otherwise, fact)?,
                    };
                }
                fact.of_sort(&Sort::Bool)
            });
            Term::and(facts.collect::<Option<Vec<Term>>>()?)
        }
    };
    let body = steps
        .into_iter()
        .rev()
        .fold(body, |body, step| Term::let_in([step], body));
    // A quantifier that binds only types (a generic axiom's root, see
    // `vmir::Forall::ty_binders`) is, at ground `tys`, just its body: there is
    // nothing left to quantify over, and its triggers (made of `Wild`s) only
    // ever chose the type arguments.
    if bounds.is_empty() {
        return Some(body);
    }

    // One multi-pattern per trigger group; the groups are alternatives. MBQI is
    // off in Z3, so these are the only way it instantiates the quantifier.
    let weight = if table.is_coll_axiom(rid) {
        COLL_AXIOM_WEIGHT
    } else {
        0
    };
    // Named after the recipe and its type arguments, for Z3's `smt.qi.profile`.
    let name = format!("forall#{}{}", rid.0, type_args(tys));
    let quantifier = |bounds: Vec<(Symbol, Sort)>, patterns: Vec<Vec<Term>>| -> Term {
        let quantifier = Quantifier::new(Binder::Forall, bounds, body.clone())
            .weight(weight)
            .qid(name.as_str());
        patterns
            .into_iter()
            .fold(quantifier, Quantifier::pattern)
            .into()
    };
    let mut groups = Vec::with_capacity(recipe.groups.len());
    for (g, group) in recipe.groups.iter().enumerate() {
        let mut wilds = Vec::new();
        let prefix = format!("q{}@g{g}", rid.0);
        let terms: Vec<Term> = group
            .iter()
            // A true- or false-trigger is an ordinary pattern here: the body keeps its
            // implication, so the solver needs no restriction to stay exact.
            .map(|t| {
                trigger_to_smt(ctxt, &t.term, tys, caps, &bound_terms, &prefix, &mut wilds)
                    .map(|e| e.term)
            })
            .collect::<Option<_>>()?;
        groups.push((terms, wilds));
    }
    if groups.iter().all(|(_, wilds)| wilds.is_empty()) {
        let patterns = groups.into_iter().map(|(terms, _)| terms).collect();
        return Some(quantifier(bounds, patterns));
    }
    // A group with a `Wild` binds it to a variable of its own, which every
    // pattern of the quantifier would have to mention: one quantifier per
    // group, all over the same body (the extra variables occur in none).
    let per_group: Vec<Term> = groups
        .into_iter()
        .map(|(pattern, wilds)| {
            let bounds = bounds.iter().cloned().chain(wilds).collect();
            quantifier(bounds, vec![pattern])
        })
        .collect();
    Some(Term::and(per_group))
}

/// One value step of a recipe body over the environment `lookup`, at the
/// recipe's type arguments `tys`. Operands are terms here, not e-classes, so each
/// carries its own sort; a step whose operands do not fit is `None` (a solver
/// would reject it).
fn translate_axiom_pure(
    ctxt: &mut VerifyContext,
    lookup: &[Expr],
    tys: &[Type],
    instr: &AxiomPure,
) -> Option<Expr> {
    let ty = |t: &Type| t.subst_generics(tys);
    let mut val = |v: &Val| translate_val(ctxt, lookup, v);
    match instr {
        AxiomPure::Binary(op, lhs, rhs) => binary(*op, val(lhs), val(rhs)),
        AxiomPure::Ternary(cond, then, els) => ite(val(cond), val(then), val(els)),
        AxiomPure::RealCast(v) => to_real(val(v)),
        AxiomPure::App {
            func,
            type_args,
            args,
        } => {
            let args: Vec<Expr> = args.iter().map(val).collect();
            let type_args: Vec<Type> = type_args.iter().map(ty).collect();
            apply_function_checked(ctxt, func, &type_args, &args)
        }
        // A body reads a collection equality as SMT-LIB's (see `coll_to_smt`).
        AxiomPure::Coll { op, args, .. } if op.is_eq() => {
            binary(BinOp::Eq, val(&args[0]), val(&args[1]))
        }
        AxiomPure::Coll { tys, op, args } => {
            let args: Vec<Expr> = args.iter().map(val).collect();
            let tys: Vec<Type> = tys.iter().map(ty).collect();
            coll_to_smt_checked(ctxt, &tys, *op, &args)
        }
        AxiomPure::CollLit {
            kind,
            elem_ty,
            elem,
        } => {
            let elem = val(elem);
            coll_unit_checked(ctxt, *kind, &ty(elem_ty), &elem)
        }
    }
}

/// A recipe operand: a slot of the environment, or a literal.
fn translate_val(ctxt: &mut VerifyContext, lookup: &[Expr], instr: &Val) -> Expr {
    match instr {
        Val::Literal(lit) => literal_to_smt(ctxt, lit),
        Val::Temp(id) => lookup[*id].clone(),
    }
}

/// A trigger term over the quantifier's captures and binders, at its type
/// arguments `tys`.
/// A `Wild` argument of an application becomes a fresh variable named after
/// `prefix`, pushed onto `wilds` for the quantifier to bind.
fn trigger_to_smt(
    ctxt: &mut VerifyContext,
    term: &PreparedTerm,
    tys: &[Type],
    caps: &[Expr],
    bounds: &[Expr],
    prefix: &str,
    wilds: &mut Vec<(Symbol, Sort)>,
) -> Option<Expr> {
    match term {
        PreparedTerm::Bound(i) => Some(bounds[*i].clone()),
        PreparedTerm::Capture(i) => Some(caps[*i].clone()),
        PreparedTerm::Lit(lit) => Some(literal_to_smt(ctxt, lit)),
        PreparedTerm::Wild => {
            unreachable!("a `Wild` occurs only in a quantifier without value binders")
        }
        PreparedTerm::App { head, args } => {
            // The parameter types, for a `Wild` argument's variable.
            let ground =
                |ts: &[Type]| -> Vec<Type> { ts.iter().map(|t| t.subst_generics(tys)).collect() };
            let params = match head {
                _ if !args.contains(&PreparedTerm::Wild) => Vec::new(),
                TermHead::Func { func, type_args } => param_types(ctxt, func, &ground(type_args)),
                TermHead::Coll(coll_tys, op) => op.operand_types(&ground(coll_tys)),
                TermHead::CollLit(_, elem_ty) => ground(std::slice::from_ref(elem_ty)),
            };
            let args: Vec<Expr> = args
                .iter()
                .enumerate()
                .map(|(i, a)| match a {
                    PreparedTerm::Wild => {
                        let s = sort(ctxt, &params[i]);
                        let name = Symbol::from(format!("{prefix}@w{}", wilds.len()));
                        wilds.push((name.clone(), s.clone()));
                        Some(app(&name, &[], &s))
                    }
                    a => trigger_to_smt(ctxt, a, tys, caps, bounds, prefix, wilds),
                })
                .collect::<Option<_>>()?;
            let ty = |t: &Type| t.subst_generics(tys);
            match head {
                TermHead::Func { func, type_args } => {
                    let type_args: Vec<Type> = type_args.iter().map(ty).collect();
                    apply_function_checked(ctxt, func, &type_args, &args)
                }
                TermHead::Coll(coll_tys, op) => {
                    let coll_tys: Vec<Type> = coll_tys.iter().map(ty).collect();
                    coll_to_smt_checked(ctxt, &coll_tys, *op, &args)
                }
                TermHead::CollLit(kind, elem_ty) => match &args[..] {
                    [elem] => coll_unit_checked(ctxt, *kind, &ty(elem_ty), elem),
                    _ => None,
                },
            }
        }
    }
}
