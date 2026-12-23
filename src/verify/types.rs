//! Types in the **type-free** e-graph: `Symbolic` nodes carry none, but each has
//! one, read off its shape, the types of the `Fresh` values and the functions'
//! signatures.

use crate::dhash::HashMap;
use crate::verify::egraph::{EGraph, Id};

use crate::verify::lang::{FuncId, Symbolic};
use crate::vmir::{BinOp, Literal, Type};

/// The type of `id`'s class, read off the term built as `id`. Any of its terms would
/// do: the typechecker gives both sides of an equality one type, and every rule merges
/// terms of one type. An `ite` has the type of its branches, which were built before
/// it, so following them ends.
pub(crate) fn type_of(
    egraph: &EGraph,
    fresh_types: &HashMap<u32, Type>,
    func_ret: impl Fn(FuncId, &[Type]) -> Type,
    id: Id,
) -> Type {
    let mut term = egraph.term(id);
    while let Symbolic::Ite([_, then, _]) = term {
        term = egraph.term(then);
    }
    match term {
        Symbolic::Lit(lit) => lit_type(&lit),
        Symbolic::Fresh(u) => fresh_types[&u].clone(),
        Symbolic::Binary(BinOp::Eq | BinOp::LtI | BinOp::LtR, _) | Symbolic::Forall(..) => {
            Type::Bool
        }
        Symbolic::Binary(op, _) => op.sort().expect("arithmetic has one operand type"),
        Symbolic::RealCast(_) => Type::Real,
        Symbolic::Ite(_) => unreachable!("followed to a branch"),
        // Addresses are ordinary function applications: a field or predicate address
        // function has its `Addr{..}` return type in its signature like any other.
        Symbolic::FuncApp(f, tys, _) => func_ret(f, &tys),
        Symbolic::Coll(tys, op, _) => op.result_type(&tys),
        Symbolic::CollLit(kind, elem_ty, _) => Type::coll(kind, [*elem_ty]),
    }
}

/// Type of a literal value.
pub(crate) fn lit_type(lit: &Literal) -> Type {
    match lit {
        Literal::Null => Type::Ref,
        Literal::Bool(_) => Type::Bool,
        Literal::Int(_) => Type::Int,
        Literal::Real(_) => Type::Real,
    }
}
