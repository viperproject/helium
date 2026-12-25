//! Applications of Helium's functions: uninterpreted ones, and the
//! constructors, projections and testers of datatypes.

use super::FunDecl;
use super::expr::{Expr, app};
use super::sorts::{datatype, sort, type_args};
use crate::verify::context::VerifyContext;
use crate::verify::func_registry::FuncKind;
use crate::verify::lang::FuncId;
use crate::verify::smt::{Sort, Term};
use crate::vmir::Type;

/// `f[tys](args)`. The parameter types go through [`sort`], also where nothing here needs
/// their sorts: that records them for `instantiate::forall_type_args`.
pub(super) fn apply_function(
    ctxt: &mut VerifyContext,
    f: &FuncId,
    tys: &[Type],
    args: &[Expr],
) -> Expr {
    for ty in param_types(ctxt, f, tys) {
        sort(ctxt, &ty);
    }
    match ctxt.alloc.kind(f) {
        // ADT construction
        FuncKind::Cons { variant, head } => {
            let adt_ty = ctxt.adt_type(head, tys);
            let adt = datatype(ctxt, &adt_ty);
            app(
                &adt.constructors[variant].name,
                args,
                &Sort::Named(adt.name.clone()),
            )
        }
        // ADT projection
        FuncKind::Proj {
            head,
            variant,
            field,
        } => {
            let adt_ty = ctxt.adt_type(head, tys);
            let selector = &datatype(ctxt, &adt_ty).constructors[variant].selectors[field];
            app(&selector.name, args, &selector.sort)
        }
        // ADT tester `Adt::Ctor?`: the datatype's own recognizer for `variant`.
        FuncKind::IsVariant { head, variant } => {
            let adt_ty = ctxt.adt_type(head, tys);
            let adt = datatype(ctxt, &adt_ty);
            let ctor = adt.constructors[variant].name.clone();
            Expr::bool(Term::is(ctor, args[0].term.clone()))
        }
        // Everything else is uninterpreted. The solver knows the ground facts that the
        // e-graph has of them, and in a question with the program's quantifiers the
        // axioms of the functions (`instantiate::foralls_and_functions`).
        FuncKind::Decl(_)
        | FuncKind::Limited(_)
        | FuncKind::PreToken(_)
        | FuncKind::MadeToken(_)
        | FuncKind::OpenToken(_)
        | FuncKind::Skolem(_) => {
            let decl = uninterpreted(ctxt, *f, tys);
            app(&decl.name, args, &decl.ret)
        }
        FuncKind::ForallToken => {
            unreachable!("a quantifier's token is never declared to the solver")
        }
    }
}

/// The uninterpreted function `fn{f}<tys>`, declared on first use. The name carries
/// the type arguments because one `FuncId` serves every instantiation
/// (translation.typ, "Function applications").
fn uninterpreted<'c>(ctxt: &'c mut VerifyContext, f: FuncId, tys: &[Type]) -> &'c FunDecl {
    let known = ctxt.smt.func_cache.get(&f);
    if known.is_none_or(|instances| !instances.contains_key(tys)) {
        let params = param_types(ctxt, &f, tys);
        let domain: Vec<Sort> = params.iter().map(|t| sort(ctxt, t)).collect();
        let ret = ctxt.func_ret_type(f, tys);
        let range = sort(ctxt, &ret);
        let name = format!("fn{}{}", f.0, type_args(tys));
        let decl = ctxt.smt.declare_fun(name, domain, &range);
        let instances = ctxt.smt.func_cache.entry(f).or_default();
        instances.insert(tys.into(), decl);
    }
    &ctxt.smt.func_cache[&f][tys]
}

/// The parameter types of `f` at instantiation `tys`.
pub(super) fn param_types(ctxt: &VerifyContext, f_id: &FuncId, ty: &[Type]) -> Vec<Type> {
    match ctxt.alloc.kind(f_id) {
        FuncKind::Decl(m)
        | FuncKind::Limited(m)
        | FuncKind::PreToken(m)
        | FuncKind::MadeToken(m)
        | FuncKind::OpenToken(m) => ctxt.function_signature(m, ty).0,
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
