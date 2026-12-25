//! A quantifier recipe as a quantified term with its triggers.

use super::classes::class_consts;
use super::collections::{CollFn, coll_apply, coll_unit};
use super::expr::{Expr, app, binary, ite, to_real};
use super::functions::{apply_function, param_types};
use super::nodes::literal_to_smt;
use super::sorts::{sort, type_args};
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::lang::{FuncId, RecipeId};
use crate::verify::rewrite::{AxiomInst, AxiomPure, Call, Gate, PreparedTerm, TermHead};
use crate::verify::smt::{Binder, Literal, Op, Quantifier, Sort, Symbol, Term};
use crate::vmir::{BinOp, Polarity, Type, Val};
use std::sync::Arc;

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

/// The weight of a quantifier that says what a function means. Z3 adds up the
/// weights along a chain of instances and stops at its threshold of 100. So at
/// weight 1 it counts how often it has opened one definition on top of another,
/// and a chain without end (`p(i) ==> f(i)`, where `f(i)` is `p(g(i))`) stops after
/// 100 of them. A larger weight only allows shorter chains. At weight 0 only the
/// resource limit stops them.
pub(super) const FUNCTION_AXIOM_WEIGHT: u32 = 1;

/// The weight of a quantifier of the program: Z3 may use it any number of times.
pub(super) const PROGRAM_WEIGHT: u32 = 0;

/// `checked` of [`forall_to_smt`] for a quantifier whose calls are allowed without a further
/// condition: an axiom about a function (its own token is in front of them), or a quantifier
/// nested in another one (they stand where its token stood, behind the same conditions).
pub(super) const CHECKED_EVERYWHERE: &Term = &Term::Literal(Literal::Bool(true));

/// A quantifier, in two parts.
pub(super) struct Quantified {
    /// What it says.
    pub(super) says: Term,
    /// `∀ b. {triggers} checked ==> guards ==> f%pre(args)` for the calls in its body,
    /// if it has any and they were asked for: the tokens the e-graph assumes with an
    /// instance, and what the check has shown of a call's locations. Without the tokens
    /// nothing is known about `f(args)` (`declaration::function_axioms`), and they are no
    /// part of what the quantifier says: a goal does not have to prove them.
    ///
    /// Where a quantifier with tokens is false, the solver makes up a value for `b`, but
    /// no term of a trigger, so nothing would say what the calls at that value mean. So
    /// it has a function `value`, which is true everywhere: `says` is
    /// `∀ b. {triggers} value(b) ==> body`, and `calls` is
    /// `∀ b. {triggers} {value(b)} value(b) && (checked ==> ..)`. A value that is made up
    /// comes with the term `value(b)`, which triggers `calls`.
    ///
    /// The entries behind [`Calls::made`] are left out. They supply the induction
    /// hypothesis, which is nothing that a function says: it belongs to the walk of
    /// the body that is being verified, and the e-graph has it for the instances it
    /// finds.
    ///
    /// [`Calls::made`]: crate::verify::rewrite::Calls
    pub(super) calls: Option<Term>,
}

/// Recipe `rid` at the ground type arguments `tys`, with captures `caps`, as a
/// quantifier, the captures read as the capture classes' constants. A generic
/// quantifier holds at every type, so each instance is sound on its own (see
/// `instantiate::forall_type_args` for which ones are asserted).
///
/// It and the quantifiers nested in it get `weight`, unless they are axioms about
/// collections, which have [their own](COLL_AXIOM_WEIGHT).
///
/// `checked` is the condition under which its calls are known to be allowed. Without it,
/// nothing is said about the calls, neither its own nor those of a
/// quantifier nested in it.
pub(super) fn forall_to_smt(
    ctxt: &mut VerifyContext,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Id],
    weight: u32,
    checked: Option<&Term>,
) -> Quantified {
    let caps = class_consts(ctxt, caps);
    translate_for_all(ctxt, rid, tys, &caps, weight, checked)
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
/// no part of what the quantifier says, but [a part of their own](Quantified::calls),
/// which includes the calls of a nested quantifier, in the place of its token.
///
/// Each step is a `let` around the body, since a later step may use it
/// several times (see [`Term`]).
///
/// Binder names carry the recipe id, which keeps a nested quantifier's apart
/// from its encloser's (a recipe never contains itself).
fn translate_for_all(
    ctxt: &mut VerifyContext,
    rid: RecipeId,
    tys: &[Type],
    caps: &[Expr],
    weight: u32,
    checked: Option<&Term>,
) -> Quantified {
    let recipe = Arc::clone(ctxt.alloc.recipes.get(rid));
    let calls = ctxt.alloc.recipes.calls(rid).cloned();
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
    // The calls of each nested quantifier, which is what its token stands for.
    type Token<'a> = (FuncId, &'a [Type], &'a [Val]);
    let mut nested: Vec<(Token, Term)> = Vec::new();
    let calls_of = |nested: &[(Token, Term)], token| {
        let (_, calls) = nested.iter().find(|n| n.0 == token)?;
        Some(Expr::bool(calls.clone()))
    };
    // Whether this quantifier states the token of a nested one, and with it its calls. A
    // definition that the heap makes for a quantified permission does not: it is assumed on
    // every path, and the calls in it were checked on one (`FuncRegistry::add_fresh_recipe`).
    let states = |token: FuncId| {
        let applies = |inst: &AxiomInst| matches!(inst, AxiomInst::Val(AxiomPure::App { func, .. }) if *func == token);
        recipe.insts.iter().any(applies)
            || (calls.iter().flat_map(|calls| &calls.calls))
                .any(|call| call.gate == Gate::Checked && call.token == token)
    };
    let mut steps: Vec<(Symbol, Term)> = Vec::new();
    let mut step = |value: Expr| {
        let name = Symbol::from(format!("q{}@t{}", rid.0, steps.len()));
        steps.push((name.clone(), value.term));
        app(&name, &[], &value.sort)
    };
    for instr in &recipe.insts {
        match instr {
            AxiomInst::Val(pure) => {
                let value = match pure {
                    AxiomPure::App {
                        func,
                        type_args,
                        args,
                    } if let Some(calls) = calls_of(&nested, (*func, type_args, args)) => calls,
                    pure => translate_axiom_pure(ctxt, &lookup, tys, pure),
                };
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
                let token = (ctxt.alloc.recipes.calls(*recipe))
                    .map(|calls| calls.checked)
                    .filter(|&token| checked.is_some() && states(token));
                let inner = translate_for_all(
                    ctxt,
                    *recipe,
                    &inner_tys,
                    &inner_caps,
                    weight,
                    token.map(|_| CHECKED_EVERYWHERE),
                );
                if let (Some(token), Some(calls)) = (token, inner.calls) {
                    nested.push(((token, type_args, caps), calls));
                }
                lookup.push(step(Expr::bool(inner.says)));
            }
        }
    }
    let says = (recipe.says.iter())
        .map(|v| translate_val(ctxt, &lookup, v).of_sort(&Sort::Bool))
        .collect::<Vec<_>>();
    let says = Term::and(says);
    let calls = match &calls {
        Some(calls) if checked.is_some() => {
            let is_said = |call: &&Call| matches!(call.gate, Gate::Checked | Gate::Shown);
            (calls.calls.iter().filter(is_said))
                .map(|call| {
                    let token = match calls_of(&nested, (call.token, &call.type_args, &call.args)) {
                        Some(calls) => calls.term,
                        None => {
                            let args: Vec<Expr> = (call.args.iter())
                                .map(|v| translate_val(ctxt, &lookup, v))
                                .collect();
                            let types: Vec<Type> = (call.type_args.iter())
                                .map(|t| t.subst_generics(tys))
                                .collect();
                            apply_function(ctxt, &call.token, &types, &args).term
                        }
                    };
                    let guards = (call.guards.iter())
                        .map(|(v, polarity)| {
                            let guard = translate_val(ctxt, &lookup, v).of_sort(&Sort::Bool);
                            match polarity {
                                Polarity::Positive => guard,
                                Polarity::Negative => Term::op(Op::Not, [guard]),
                            }
                        })
                        .collect::<Vec<_>>();
                    Term::op(Op::Implies, [Term::and(guards), token])
                })
                .collect()
        }
        _ => Vec::new(),
    };
    let calls = checked
        .filter(|_| !calls.is_empty())
        .map(|checked| Term::op(Op::Implies, [checked.clone(), Term::and(calls)]));
    let with_steps = |body: Term| {
        steps
            .iter()
            .rev()
            .fold(body, |body, step| Term::let_in([step.clone()], body))
    };
    // A quantifier that binds only types (a generic axiom's root, see
    // `vmir::Forall::ty_binders`) is, at ground `tys`, just its body: there is
    // nothing left to quantify over, and its triggers (made of `Wild`s) only
    // ever chose the type arguments.
    if bounds.is_empty() {
        return Quantified {
            says: with_steps(says),
            calls: calls.map(with_steps),
        };
    }

    // One multi-pattern per trigger group; the groups are alternatives. MBQI is
    // off in Z3, so these are the only way it instantiates the quantifier.
    let weight = if ctxt.alloc.recipes.is_coll_axiom(rid) {
        COLL_AXIOM_WEIGHT
    } else {
        weight
    };
    // Named after the recipe and its type arguments, for Z3's `smt.qi.profile`.
    let name = format!("forall#{}{}", rid.0, type_args(tys));
    let mut groups = Vec::with_capacity(recipe.groups.len());
    for (g, group) in recipe.groups.iter().enumerate() {
        let mut wilds = Vec::new();
        let prefix = format!("q{}@g{g}", rid.0);
        let terms: Vec<Term> = group
            .iter()
            // A true- or false-trigger is an ordinary pattern here: the body keeps its
            // implication, so the solver needs no restriction to stay exact.
            .map(|t| {
                trigger_to_smt(ctxt, &t.term, tys, caps, &bound_terms, &prefix, &mut wilds).term
            })
            .collect();
        groups.push((terms, wilds));
    }
    let quantify = |groups: &[(Vec<Term>, Vec<(Symbol, Sort)>)], body: Term| {
        let body = with_steps(body);
        let quantifier = |bounds: Vec<(Symbol, Sort)>, patterns: Vec<Vec<Term>>| -> Term {
            let quantifier = Quantifier::new(Binder::Forall, bounds, body.clone())
                .weight(weight)
                .qid(name.as_str());
            patterns
                .into_iter()
                .fold(quantifier, Quantifier::pattern)
                .into()
        };
        if groups.iter().all(|(_, wilds)| wilds.is_empty()) {
            let patterns = groups.iter().map(|(terms, _)| terms.clone()).collect();
            return quantifier(bounds.clone(), patterns);
        }
        // A group with a `Wild` binds it to a variable of its own, which every
        // pattern of the quantifier would have to mention: one quantifier per
        // group, all over the same body (the extra variables occur in none).
        let per_group: Vec<Term> = groups
            .iter()
            .map(|(pattern, wilds)| {
                let bounds = bounds.iter().chain(wilds).cloned().collect();
                quantifier(bounds, vec![pattern.clone()])
            })
            .collect();
        Term::and(per_group)
    };
    let Some(calls) = calls else {
        return Quantified {
            says: quantify(&groups, says),
            calls: None,
        };
    };
    let sorts = bounds.iter().map(|(_, sort)| sort.clone()).collect();
    let value = (ctxt.smt).declare_fun(format!("{name}@value"), sorts, &Sort::Bool);
    let value = app(&value.name, &bound_terms, &value.ret).term;
    let says = quantify(&groups, Term::op(Op::Implies, [value.clone(), says]));
    groups.push((vec![value.clone()], Vec::new()));
    Quantified {
        says,
        calls: Some(quantify(&groups, Term::and(vec![value, calls]))),
    }
}

/// One value step of a recipe body over the environment `lookup`, at the
/// recipe's type arguments `tys`.
fn translate_axiom_pure(
    ctxt: &mut VerifyContext,
    lookup: &[Expr],
    tys: &[Type],
    instr: &AxiomPure,
) -> Expr {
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
            apply_function(ctxt, func, &type_args, &args)
        }
        // A body reads a collection equality as SMT-LIB's (see `coll_apply`).
        AxiomPure::Coll { op, args, .. } if op.is_eq() => {
            binary(BinOp::Eq, val(&args[0]), val(&args[1]))
        }
        AxiomPure::Coll { tys, op, args } => {
            let args: Vec<Expr> = args.iter().map(val).collect();
            let tys: Vec<Type> = tys.iter().map(ty).collect();
            coll_apply(ctxt, CollFn::Op(*op), &tys, &args)
        }
        AxiomPure::CollLit {
            kind,
            elem_ty,
            elem,
        } => {
            let elem = val(elem);
            coll_unit(ctxt, *kind, &ty(elem_ty), elem)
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
) -> Expr {
    match term {
        PreparedTerm::Bound(i) => bounds[*i].clone(),
        PreparedTerm::Capture(i) => caps[*i].clone(),
        PreparedTerm::Lit(lit) => literal_to_smt(ctxt, lit),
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
                        app(&name, &[], &s)
                    }
                    a => trigger_to_smt(ctxt, a, tys, caps, bounds, prefix, wilds),
                })
                .collect();
            let ty = |t: &Type| t.subst_generics(tys);
            match head {
                TermHead::Func { func, type_args } => {
                    let type_args: Vec<Type> = type_args.iter().map(ty).collect();
                    apply_function(ctxt, func, &type_args, &args)
                }
                TermHead::Coll(coll_tys, op) => {
                    let coll_tys: Vec<Type> = coll_tys.iter().map(ty).collect();
                    coll_apply(ctxt, CollFn::Op(*op), &coll_tys, &args)
                }
                TermHead::CollLit(kind, elem_ty) => {
                    coll_unit(ctxt, *kind, &ty(elem_ty), args[0].clone())
                }
            }
        }
    }
}
