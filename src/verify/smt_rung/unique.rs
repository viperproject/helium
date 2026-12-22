//! The unique constants of a sort are pairwise distinct.

use super::FunDecl;
use super::expr::app;
use super::functions::apply_function;
use super::sorts::sort;
use crate::verify::context::VerifyContext;
use crate::verify::func_registry::FuncKind;
use crate::verify::lang::FuncId;
use crate::verify::smt::{ConstructorDec, DatatypeDec, Declaration, Sort};
use crate::vmir::{self, Type};

/// A sort's unique constants: the enumeration `Unique@T`, one nullary
/// constructor per unique constant of sort `T`, and the tag function
/// `unique@T: T -> Unique@T`.
pub(super) struct UniqueSort {
    tag: FunDecl,
    enumeration: DatatypeDec,
    /// The constant behind each constructor, by constructor index.
    members: Vec<(FuncId, Box<[Type]>)>,
}

/// Every non-generic unique constant's sort, asserted up front: Silicon states
/// `(distinct …)` per sort as a global background fact, so it holds whether or
/// not the unit mentions the constants (three unique `Bool` constants make
/// every unit vacuous). Asserted here, in the solver only, rather than by adding the
/// constants to the e-graph.
pub(super) fn assert_global_unique_sorts(ctxt: &mut VerifyContext) {
    for f in ctxt.alloc.unique_fns() {
        let FuncKind::Decl(member) = ctxt.alloc.kind(&f) else {
            panic!("unique function fn{} is not a declared function", f.0);
        };
        let vmir::Declaration::Function(fun) = &ctxt.decls[member] else {
            panic!("unique function fn{} is not a `Function` declaration", f.0);
        };
        if fun.ty_params.count() == 0 {
            let ret = fun.ret.clone();
            assert_unique_sort(ctxt, &ret);
        }
    }
}

/// `unique@T(cᵢ) == Unique@T::cᵢ` for every unique constant `cᵢ` of sort `ty`,
/// once per solver scope. The enumeration's constructors are pairwise
/// distinct, so the constants are: Silicon's `(distinct …)` for the sort, one
/// fact per constant. Only `Unique@T` is finite, never `T`: a value of `T`
/// need not be a unique constant, and `unique@T` says nothing about one that
/// is not.
///
/// A generic unique function is asserted per instantiation, with all the
/// constants of that sort, the first time a unit meets the sort.
pub(super) fn assert_unique_sort(ctxt: &mut VerifyContext, ty: &Type) {
    if ctxt.smt.unique_sorts_asserted.contains(ty) {
        return;
    }
    if !ctxt.smt.unique_sorts.contains_key(ty) {
        let members = unique_members(ctxt, ty);
        assert!(!members.is_empty(), "no unique constant has sort {ty}");
        let mut constructors = Vec::with_capacity(members.len());
        for (f, _) in &members {
            let FuncKind::Decl(member) = ctxt.alloc.kind(f) else {
                unreachable!("checked by `unique_members`")
            };
            let name = ctxt
                .interner
                .resolve(&ctxt.decls[member].name())
                .to_string();
            let name = format!("Unique@{ty}::{name}#{}", f.0);
            constructors.push(ConstructorDec::nullary(name));
        }
        let enumeration = DatatypeDec::new(format!("Unique@{ty}"), constructors);
        ctxt.smt
            .solver
            .get()
            .declare(&Declaration::Datatypes(vec![enumeration.clone()]));
        let domain = sort(ctxt, ty);
        let ret = Sort::Named(enumeration.name.clone());
        let tag = ctxt
            .smt
            .declare_fun(format!("unique@{ty}"), vec![domain], &ret);
        ctxt.smt.unique_sorts.insert(
            ty.clone(),
            UniqueSort {
                tag,
                enumeration,
                members,
            },
        );
    }
    let members = ctxt.smt.unique_sorts[ty].members.clone();
    for (i, (f, tys)) in members.iter().enumerate() {
        let constant = apply_function(ctxt, f, tys, &[]);
        let unique = &ctxt.smt.unique_sorts[ty];
        let member = &unique.enumeration.constructors[i].name;
        let fact = app(&unique.tag.name, &[constant], &unique.tag.ret).eq(&app(
            member,
            &[],
            &unique.tag.ret,
        ));
        ctxt.smt.assert(&fact);
    }
    ctxt.smt.unique_sorts_asserted.insert(ty.clone());
}

/// The unique constants of sort `ty`: every unique function whose return type
/// matches `ty`, at the instantiation that match fixes. A unique function is
/// nullary, so its return type mentions each of its type parameters and the
/// match binds them all.
fn unique_members(ctxt: &VerifyContext, ty: &Type) -> Vec<(FuncId, Box<[Type]>)> {
    let mut members = Vec::new();
    for f in ctxt.alloc.unique_fns() {
        let FuncKind::Decl(member) = ctxt.alloc.kind(&f) else {
            panic!("unique function fn{} is not a declared function", f.0);
        };
        let vmir::Declaration::Function(fun) = &ctxt.decls[member] else {
            panic!("unique function fn{} is not a `Function` declaration", f.0);
        };
        let mut out = vec![None; fun.ty_params.count()];
        if fun.ret.match_generics(ty, &mut out) {
            let tys = out
                .into_iter()
                .map(|t| t.expect("a nullary function's return type binds every type parameter"))
                .collect();
            members.push((f, tys));
        }
    }
    members
}

/// The return type of the unique function `f` at `tys`.
pub(super) fn unique_ret_type(ctxt: &VerifyContext, f: FuncId, tys: &[Type]) -> Type {
    let FuncKind::Decl(member) = ctxt.alloc.kind(&f) else {
        panic!("unique function fn{} is not a declared function", f.0);
    };
    let (params, ret) = ctxt.function_signature(member, tys);
    assert!(
        params.is_empty(),
        "unique function fn{} must be nullary",
        f.0
    );
    ret
}
