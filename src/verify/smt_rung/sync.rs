//! Keeping the solver's facts up to date with the e-graph.

use super::classes::{class_const, class_consts, class_fact};
use super::injective::inverse_facts;
use super::instantiate::instantiate_coll_axioms;
use super::nodes::symbol_to_smt;
use super::unique::{assert_global_unique_sorts, assert_unique_sort};
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::func_registry::FuncKind;
use crate::verify::lang::Symbolic;

/// One equation `c_{class} == ⟦node⟧` per e-node (translation.typ, "The e-graph").
///
/// Every fact is stated over the current roots, so of the merges since the
/// last sync only those whose absorbed id the solver may have seen need to
/// reach it: those get `c_absorbed == c_root`. The constant of an id absorbed
/// before any fact mentioned it occurs in no fact, and never will (`find`
/// skips it from now on), so an equation for it would say nothing. On the
/// benchmarks that is nearly every merge, a third of all facts.
pub(super) fn sync_facts(ctxt: &mut VerifyContext) {
    assert_global_unique_sorts(ctxt);
    let start = ctxt.smt.max_node_id;
    let end = ctxt.egraph.len();
    for i in start..end {
        let id = Id::from(i);
        let node = ctxt.egraph.term(id);
        // A quantifier is asserted per instance, after the ground facts: a
        // collection axiom once it can match, a program's only on a retry.
        if let Symbolic::Forall(rid, ..) = node {
            let coll_axiom = ctxt.alloc.recipes.is_coll_axiom(rid);
            let tr = &mut ctxt.smt;
            if coll_axiom {
                tr.coll_axiom_nodes.push(i);
            } else {
                tr.program_foralls.push(i);
            }
            continue;
        }
        // A quantifier's token is the constant of its class: it has no signature
        // to declare it by.
        if let Symbolic::FuncApp(f, ..) = node
            && matches!(ctxt.alloc.kind(&f), FuncKind::ForallToken)
        {
            continue;
        }
        let expr = symbol_to_smt(ctxt, &node);
        // A generic unique constant: its sort at this instantiation is met
        // here first (a non-generic one's is already asserted, see
        // `assert_global_unique_sorts`).
        if let Symbolic::FuncApp(f, tys, _) = &node
            && !tys.is_empty()
            && ctxt.alloc.is_unique(*f)
        {
            let ret = ctxt.func_ret_type(*f, tys);
            assert_unique_sort(ctxt, &ret);
        }
        let fact = class_fact(ctxt, id, &expr);
        ctxt.smt.assert(&fact);
        if let Symbolic::FuncApp(f, tys, args) = &node
            && !ctxt.egraph.symbols().injective_positions(*f).is_empty()
        {
            let args = class_consts(ctxt, args);
            let value = class_const(ctxt, id);
            for fact in inverse_facts(ctxt, *f, tys, &args, &value) {
                ctxt.smt.assert(&fact);
            }
        }
    }
    ctxt.smt.max_node_id = end;

    // The node facts above made constants for current roots only, so an
    // absorbed id with a constant got it before this sync, or from a query
    // since (goal, path condition, retry), and facts may mention it. Linked
    // to its root now rather than to its absorber, so a chain of merges since
    // the last sync needs no constants for the ids in between.
    let start = ctxt.smt.max_merges_is;
    let end = ctxt.egraph.absorbed().len();
    for i in start..end {
        let absorbed = ctxt.egraph.absorbed()[i];
        let Some(Some(c_absorbed)) = ctxt.smt.consts.get(absorbed.index()).cloned() else {
            continue;
        };
        let c_root = class_const(ctxt, absorbed);
        ctxt.smt.assert(&c_absorbed.eq(&c_root));
    }
    ctxt.smt.max_merges_is = end;
    instantiate_coll_axioms(ctxt);
}
