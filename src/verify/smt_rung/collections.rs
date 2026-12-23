//! Sequences, sets, multisets and maps: uninterpreted sorts and functions.

use super::expr::{Expr, app};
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

/// `f(args)` on a collection of type arguments `tys`. Like Silicon, Helium does not
/// hand collections to Z3's sequence or array theories: Z3 rewrites its `seq.nth`,
/// so a trigger on an index would never match. A collection is a value of an
/// uninterpreted sort, each operation an uninterpreted function per instantiation,
/// declared on first use, and what the solver knows about them is what the
/// collection axioms (`verify::builtin_axioms`) say.
///
/// A typed equality, the term the extensionality axioms trigger on, is such a
/// function too. Its e-class also holds the untyped `l == r`, which reaches the
/// solver as SMT-LIB's `=`, and a quantifier body reads it as that equality (see
/// `quantifiers::translate_axiom_pure`).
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

/// The singleton collection `Seq(elem)`, `Set(elem)` or `Multiset(elem)`.
pub(super) fn coll_unit(
    ctxt: &mut VerifyContext,
    kind: CollKind,
    elem_ty: &Type,
    elem: Expr,
) -> Expr {
    let elem_ty = std::slice::from_ref(elem_ty);
    coll_apply(ctxt, CollFn::Unit(kind), elem_ty, &[elem])
}
