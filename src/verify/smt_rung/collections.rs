//! Sequences, sets, multisets and maps: uninterpreted sorts and functions.

use super::expr::{Expr, app};
use super::functions::sorts_fit;
use super::sorts::sort;
use crate::verify::context::VerifyContext;
use crate::verify::smt::Sort;
use crate::vmir::{CollKind, CollOp, Type};

/// A collection function of the SMT encoding (see [`coll_apply`]): an
/// operation, or the singleton constructor of a literal.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum CollFn {
    Op(CollOp),
    Unit(CollKind),
}

/// `f(args)` on a collection of type arguments `tys`, its operands already at
/// `f`'s parameter sorts. Like Silicon, Helium does not hand collections to Z3's sequence or
/// array theories: Z3 rewrites its `seq.nth`, so a trigger on an index would
/// never match. A collection is a value of an uninterpreted sort, each
/// operation an uninterpreted function per instantiation, declared on first
/// use, and what the solver knows about them is what the collection axioms
/// (`verify::builtin_axioms`) say.
pub(super) fn coll_apply(ctxt: &mut VerifyContext, f: CollFn, tys: &[Type], args: &[Expr]) -> Expr {
    let key: (CollFn, Box<[Type]>) = (f, tys.into());
    if !ctxt.smt.coll_funcs.contains_key(&key) {
        let (token, params, ret) = match f {
            CollFn::Op(op) => (op.token(), op.operand_types(tys), op.result_type(tys)),
            CollFn::Unit(kind) => (
                match kind {
                    CollKind::Seq => "seq.unit",
                    CollKind::Set => "set.unit",
                    CollKind::Multiset => "mset.unit",
                    CollKind::Map => unreachable!("a map has no one-element literal"),
                },
                tys.to_vec(),
                Type::coll(kind, tys),
            ),
        };
        let domain: Vec<Sort> = params.iter().map(|t| sort(ctxt, t)).collect();
        let range = sort(ctxt, &ret);
        let tys: Vec<String> = tys.iter().map(|t| t.to_string()).collect();
        let name = format!("{token}<{}>", tys.join(", "));
        let decl = ctxt.smt.declare_fun(name, domain, &range);
        ctxt.smt.coll_funcs.insert(key.clone(), decl);
    }
    let decl = &ctxt.smt.coll_funcs[&key];
    app(&decl.name, args, &decl.ret)
}

/// `⟦op(args)⟧`, its operands already at the sorts [`CollOp::operand_types`]
/// gives: an application of `op`'s function (see [`coll_apply`]). That holds
/// for a typed equality too, the term the extensionality axioms trigger on: an
/// e-class holding one also holds the untyped `l == r`, which reaches the solver
/// as SMT-LIB's `=`, and a quantifier body reads it as that equality (see
/// `quantifiers::translate_axiom_pure`).
pub(super) fn coll_to_smt(
    ctxt: &mut VerifyContext,
    tys: &[Type],
    op: CollOp,
    args: &[Expr],
) -> Expr {
    coll_apply(ctxt, CollFn::Op(op), tys, args)
}

/// [`coll_to_smt`] for operands built inside a quantifier body, whose sorts
/// come from the terms themselves: `None` when one does not fit the operation.
pub(super) fn coll_to_smt_checked(
    ctxt: &mut VerifyContext,
    tys: &[Type],
    op: CollOp,
    args: &[Expr],
) -> Option<Expr> {
    let params = op.operand_types(tys);
    sorts_fit(ctxt, &params, args).then(|| coll_to_smt(ctxt, tys, op, args))
}

/// The singleton collection `Seq(elem)`, `Set(elem)` or `Multiset(elem)`,
/// `None` when `elem` is not of sort `elem_ty`.
pub(super) fn coll_unit_checked(
    ctxt: &mut VerifyContext,
    kind: CollKind,
    elem_ty: &Type,
    elem: &Expr,
) -> Option<Expr> {
    sorts_fit(
        ctxt,
        std::slice::from_ref(elem_ty),
        std::slice::from_ref(elem),
    )
    .then(|| {
        coll_apply(
            ctxt,
            CollFn::Unit(kind),
            std::slice::from_ref(elem_ty),
            std::slice::from_ref(elem),
        )
    })
}
