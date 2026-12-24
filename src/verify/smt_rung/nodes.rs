//! One e-node as a term over its operands' class constants.

use super::classes::{class_const, class_consts};
use super::collections::{CollFn, coll_apply, coll_unit};
use super::expr::{Expr, binary, ite, to_real};
use super::functions::apply_function;
use super::sorts::sort;
use crate::verify::context::VerifyContext;
use crate::verify::lang::Symbolic;
use crate::verify::smt::{Sort, Term};
use crate::vmir::{Literal, Type};

/// `⟦symbol⟧`. Not for a quantifier, which is asserted per instance (`forall_fact`).
pub(super) fn symbol_to_smt(ctxt: &mut VerifyContext, symbol: &Symbolic) -> Expr {
    match symbol {
        Symbolic::Fresh(i) => {
            let ty = ctxt.fresh_types[i].clone();
            let sort = sort(ctxt, &ty);
            ctxt.smt.constant(format!("fresh{i}"), &sort)
        }
        Symbolic::Lit(literal) => literal_to_smt(ctxt, literal),
        Symbolic::Binary(op, [l, r]) => binary(*op, class_const(ctxt, *l), class_const(ctxt, *r)),
        Symbolic::Ite([cond, then, els]) => ite(
            class_const(ctxt, *cond),
            class_const(ctxt, *then),
            class_const(ctxt, *els),
        ),
        Symbolic::FuncApp(f, tys, args) => {
            let args = class_consts(ctxt, args);
            // As with the parameter types in `apply_function`: this records the type.
            let ret = ctxt.func_ret_type(*f, tys);
            sort(ctxt, &ret);
            apply_function(ctxt, f, tys, &args)
        }
        Symbolic::RealCast(id) => to_real(class_const(ctxt, *id)),
        Symbolic::Forall(..) => unreachable!("a quantifier is asserted per instance"),
        Symbolic::Coll(tys, op, args) => {
            let args = class_consts(ctxt, args);
            coll_apply(ctxt, CollFn::Op(*op), tys, &args)
        }
        Symbolic::CollLit(kind, elem_ty, elem) => {
            let elem = class_const(ctxt, *elem);
            coll_unit(ctxt, *kind, elem_ty, elem)
        }
    }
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
