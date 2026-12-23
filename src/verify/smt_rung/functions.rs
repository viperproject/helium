//! Applications of Helium's functions: uninterpreted ones, and the
//! constructors, projections and testers of datatypes.

use super::classes::operand_consts;
use super::expr::{Expr, app};
use super::sorts::{datatype, sort, type_args};
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::func_registry::FuncKind;
use crate::verify::lang::FuncId;
use crate::verify::smt::{Sort, Term};
use crate::vmir::Type;

/// `⟦f[ty](args)⟧` for e-class arguments: each class read at its parameter's
/// sort, then [`apply_function`].
pub(super) fn translate_function(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Id],
) -> Expr {
    let params = param_types(ctxt, f_id, ty);
    let args = operand_consts(ctxt, args, &params);
    apply_function(ctxt, f_id, ty, &args)
}

/// [`apply_function`] for arguments built inside a quantifier body, whose sorts
/// come from the terms themselves. `None` when one does not match the parameter
/// it is passed to: that application is ill-sorted, and dropping the fact is
/// sound.
pub(super) fn apply_function_checked(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Expr],
) -> Option<Expr> {
    let params = param_types(ctxt, f_id, ty);
    if !sorts_fit(ctxt, &params, args) {
        return None;
    }
    Some(apply_function(ctxt, f_id, ty, args))
}

/// `f[ty](args)` over arguments already translated to their parameter sorts.
pub(super) fn apply_function(
    ctxt: &mut VerifyContext,
    f_id: &FuncId,
    ty: &[Type],
    args: &[Expr],
) -> Expr {
    let function_type = ctxt.alloc.kind(f_id);

    match function_type {
        // A function, a domain function, or a field/predicate address
        // or a resource function
        // function: all are `vmir::Function`s.
        FuncKind::Decl(id) => {
            let (params, ret) = ctxt.function_signature(id, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
        // ADT construction
        FuncKind::Cons { variant, head } => {
            let adt_ty = ctxt.adt_type(head, ty);
            let adt = datatype(ctxt, &adt_ty);
            let ctor = &adt.constructors[variant];
            app(&ctor.name, args, &Sort::Named(adt.name.clone()))
        }
        // ADT projection
        FuncKind::Proj {
            head,
            variant,
            field,
        } => {
            let adt_ty = ctxt.adt_type(head, ty);
            let adt = datatype(ctxt, &adt_ty);
            let selector = &adt.constructors[variant].selectors[field];
            app(&selector.name, args, &selector.sort)
        }
        // ADT tester `Adt::Ctor?`: the datatype's own recognizer for `variant`.
        FuncKind::IsVariant { head, variant } => {
            let adt_ty = ctxt.adt_type(head, ty);
            let adt = datatype(ctxt, &adt_ty);
            let ctor = adt.constructors[variant].name.clone();
            Expr::bool(Term::is(ctor, args[0].term.clone()))
        }
        // `f#lim`: same signature as `f`, only the id (and so the name) differs.
        // `f(x) == f#lim(x)` reaches the solver only where the e-graph already has it.
        FuncKind::Limited(func) => {
            let (params, ret) = ctxt.function_signature(func, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
        // Over `f`'s own parameters, returning `Bool`.
        FuncKind::PreToken(func) | FuncKind::MadeToken(func) => {
            let (params, _) = ctxt.function_signature(func, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &Type::Bool, args)
        }
        FuncKind::ForallToken => {
            unreachable!("a quantifier's token is never declared to the solver")
        }
        // A skolem function is uninterpreted: its axioms reach the solver only as the
        // ground facts the e-graph instantiated.
        FuncKind::Skolem(i) => {
            let (params, ret) = ctxt.alloc.skolem_signature(i, ty);
            uninterpreted_app(ctxt, *f_id, ty, &params, &ret, args)
        }
    }
}

/// `f[tys](args)` as an application of the uninterpreted function
/// `fn{f}<tys>` with signature `params -> ret`. The name carries the type
/// arguments because one `FuncId` serves every instantiation
/// (translation.typ, "Function applications").
fn uninterpreted_app(
    ctxt: &mut VerifyContext,
    f: FuncId,
    tys: &[Type],
    params: &[Type],
    ret: &Type,
    args: &[Expr],
) -> Expr {
    assert_eq!(
        params.len(),
        args.len(),
        "arity mismatch applying fn{}",
        f.0
    );

    let cached = |ctxt: &VerifyContext| ctxt.smt.func_cache.get(&f)?.get(tys).cloned();
    let decl = cached(ctxt).unwrap_or_else(|| {
        let domain: Vec<Sort> = params.iter().map(|t| sort(ctxt, t)).collect();
        let range = sort(ctxt, ret);
        let name = format!("fn{}{}", f.0, type_args(tys));
        let decl = ctxt.smt.declare_fun(name, domain, &range);
        ctxt.smt
            .func_cache
            .entry(f)
            .or_default()
            .insert(tys.into(), decl.clone());
        decl
    });
    app(&decl.name, args, &decl.ret)
}

/// The parameter types of `f` at instantiation `tys`: the sorts its arguments
/// must have when passed to [`apply_function`].
pub(super) fn param_types(ctxt: &VerifyContext, f_id: &FuncId, ty: &[Type]) -> Vec<Type> {
    match ctxt.alloc.kind(f_id) {
        FuncKind::Decl(m)
        | FuncKind::Limited(m)
        | FuncKind::PreToken(m)
        | FuncKind::MadeToken(m) => ctxt.function_signature(m, ty).0,
        FuncKind::Cons { head, variant } => ctxt.field_types(head, variant, ty),
        FuncKind::Proj { head, .. } | FuncKind::IsVariant { head, .. } => {
            vec![ctxt.adt_type(head, ty)]
        }
        FuncKind::ForallToken => {
            unreachable!("a quantifier's token is never declared to the solver")
        }
        FuncKind::Skolem(i) => ctxt.alloc.skolem_signature(i, ty).0,
    }
}

/// Whether `args` has exactly the sorts of `params`.
pub(super) fn sorts_fit(ctxt: &mut VerifyContext, params: &[Type], args: &[Expr]) -> bool {
    assert_eq!(params.len(), args.len(), "arity mismatch");
    params
        .iter()
        .zip(args)
        .all(|(param, arg)| arg.sort == sort(ctxt, param))
}
