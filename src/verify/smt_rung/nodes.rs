//! One e-node as a term over its operands' class constants.

use super::classes::{class_const, class_const_given_sort, class_type};
use super::collections::{CollFn, coll_apply, coll_to_smt};
use super::expr::{Expr, binary, ite, to_real};
use super::functions::translate_function;
use super::sorts::sort;
use crate::verify::context::VerifyContext;
use crate::verify::lang::Symbolic;
use crate::verify::smt::{Sort, Term};
use crate::vmir::{Literal, Type};
use itertools::Itertools;

/// `⟦symbol⟧`, or `None` when an operand's sort is not certain.
pub(super) fn symbol_to_smt(ctxt: &mut VerifyContext, symbol: &Symbolic) -> Option<Expr> {
    Some(match symbol {
        Symbolic::Fresh(i) => {
            let ty = ctxt.fresh_types.get(i)?.clone();
            let sort = sort(ctxt, &ty);
            ctxt.smt.constant(format!("fresh{i}"), &sort)
        }
        Symbolic::Lit(literal) => literal_to_smt(ctxt, literal),
        Symbolic::Binary(op, [l, r]) => {
            // `Eq` is the only operator without a fixed operand sort; either
            // side fixes it.
            let operand_ty = match op.sort() {
                Some(ty) => ty,
                None => class_type(ctxt, *l).or_else(|| class_type(ctxt, *r))?,
            };
            let sort = sort(ctxt, &operand_ty);
            let l = class_const_given_sort(ctxt, *l, &sort);
            let r = class_const_given_sort(ctxt, *r, &sort);
            binary(*op, l, r).expect("both operands were read at the operator's sort")
        }
        Symbolic::Ite([cond, then, els]) => {
            let then_ty = class_type(ctxt, *then).or_else(|| class_type(ctxt, *els))?;
            let sort = sort(ctxt, &then_ty);
            let cond = class_const_given_sort(ctxt, *cond, &Sort::Bool);
            let then = class_const_given_sort(ctxt, *then, &sort);
            let els = class_const_given_sort(ctxt, *els, &sort);
            ite(cond, then, els).expect("the branches were read at one sort")
        }
        Symbolic::FuncApp(id, ty, args) => translate_function(ctxt, id, ty, args),
        Symbolic::RealCast(id) => {
            to_real(class_const(ctxt, *id)?).expect("a cast to Real is of an Int")
        }
        Symbolic::Forall(..) => {
            unreachable!("a quantifier is asserted per instance (`forall_fact`)")
        }
        Symbolic::Coll(tys, op, args) => {
            // Each operand read at the sort the operation takes it at.
            let params = op.operand_types(tys);
            let args: Vec<Expr> = args
                .iter()
                .zip_eq(&params)
                .map(|(arg, ty)| {
                    let s = sort(ctxt, ty);
                    class_const_given_sort(ctxt, *arg, &s)
                })
                .collect();
            coll_to_smt(ctxt, tys, *op, &args)
        }
        Symbolic::CollLit(kind, elem_ty, elem) => {
            let s = sort(ctxt, elem_ty);
            let elem = class_const_given_sort(ctxt, *elem, &s);
            coll_apply(
                ctxt,
                CollFn::Unit(*kind),
                std::slice::from_ref(&**elem_ty),
                &[elem],
            )
        }
    })
}

pub(super) fn literal_to_smt(ctxt: &mut VerifyContext, literal: &Literal) -> Expr {
    match literal {
        Literal::Null => {
            let sort = sort(ctxt, &Type::Ref);
            ctxt.smt.constant("null".into(), &sort)
        }
        Literal::Bool(value) => Expr::bool(Term::bool(*value)),
        Literal::Int(value) => Expr::new(Term::int(value.clone()), Sort::Int),
        Literal::Real(value) => Expr::new(Term::real(value.clone()), Sort::Real),
    }
}
