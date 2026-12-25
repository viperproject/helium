//! Injective parameters ([`Params`](crate::vmir::Params)): a function has an inverse
//! for each of them, which gives the argument back.

use std::sync::Arc;

use super::expr::{Expr, app};
use super::sorts::type_args;
use crate::verify::context::VerifyContext;
use crate::verify::lang::FuncId;
use crate::verify::smt::{Binder, Quantifier, Term};
use crate::vmir::Type;

/// `inverse_i(value) == args_i` for each injective parameter `i` of `f`, where `value` is
/// `f[tys](args)`.
pub(super) fn inverse_facts(
    ctxt: &mut VerifyContext,
    f: FuncId,
    tys: &[Type],
    args: &[Expr],
    value: &Expr,
) -> Vec<Term> {
    let symbols = Arc::clone(ctxt.egraph.symbols());
    let positions = symbols.injective_positions(f);
    let mut facts = Vec::with_capacity(positions.len());
    for &i in positions {
        let name = format!("fn{}{}@inverse{i}", f.0, type_args(tys));
        let domain = vec![value.sort.clone()];
        let inverse = ctxt.smt.declare_fun(name, domain, &args[i].sort);
        let argument = app(&inverse.name, std::slice::from_ref(value), &inverse.ret);
        facts.push(argument.eq(&args[i]));
    }
    facts
}

/// Assert the same for all arguments, of every function declared so far: for the
/// applications that the solver builds itself from the program's quantifiers and from what
/// the functions in them say. Call it after `foralls_and_functions`, which declares the
/// functions that they name.
pub(super) fn assert_inverses(ctxt: &mut VerifyContext) {
    let mut declared = Vec::new();
    for (&f, instances) in &ctxt.smt.func_cache {
        if !ctxt.egraph.symbols().injective_positions(f).is_empty() {
            declared.extend(
                instances
                    .iter()
                    .map(|(tys, decl)| (f, tys.clone(), decl.clone())),
            );
        }
    }
    for (f, tys, decl) in declared {
        let sorts = ctxt.smt.declared_funs[&decl.name].0.clone();
        let vars = || (0..).map(|i| format!("x{i}")).zip(sorts.iter().cloned());
        let args: Vec<Expr> = vars()
            .map(|(name, sort)| app(&name.into(), &[], &sort))
            .collect();
        let value = app(&decl.name, &args, &decl.ret);
        let facts = inverse_facts(ctxt, f, &tys, &args, &value);
        let axiom = Quantifier::new(Binder::Forall, vars(), Term::and(facts))
            .pattern([value.term])
            .qid(format!("{}@inverse", decl.name.as_str()));
        ctxt.smt.assert(&axiom.into());
    }
}
