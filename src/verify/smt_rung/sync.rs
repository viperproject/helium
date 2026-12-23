//! Keeping the solver's facts up to date with the e-graph.

use super::classes::{class_const, class_const_given_sort};
use super::instantiate::instantiate_coll_axioms;
use super::nodes::symbol_to_smt;
use super::unique::{assert_global_unique_sorts, assert_unique_sort, unique_ret_type};
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::func_registry::FuncKind;
use crate::verify::lang::Symbolic;

/// One equation `c_{class} == ⟦node⟧` per e-node (translation.typ, "The e-graph").
/// An equation that needs a sort we cannot determine is dropped with a warning:
/// leaving out an assumption only weakens what the solver knows, so it stays sound.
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
        // collection axiom for good, a program's only on a retry.
        if let Symbolic::Forall(rid, ..) = node {
            let coll_axiom = ctxt
                .alloc
                .quant_table()
                .read()
                .expect("recipe table lock")
                .is_coll_axiom(rid);
            let tr = &mut ctxt.smt;
            if coll_axiom {
                tr.coll_axiom_nodes.push(i);
            } else {
                tr.program_foralls.push(i);
            }
            continue;
        }
        // A quantifier's token is the constant of its class: its captures have
        // no recorded types to declare it over.
        if let Symbolic::FuncApp(f, ..) = node
            && matches!(ctxt.alloc.kind(&f), FuncKind::ForallToken)
        {
            continue;
        }
        let Some(expr) = symbol_to_smt(ctxt, &node) else {
            eprintln!(
                "[smt] warning: an operand of `{node}` has no certain type; dropping its fact"
            );
            continue;
        };
        // A generic unique constant: its sort at this instantiation is met
        // here first (a non-generic one's is already asserted, see
        // `assert_global_unique_sorts`).
        if let Symbolic::FuncApp(f, tys, _) = &node
            && !tys.is_empty()
            && ctxt.alloc.is_unique(*f)
        {
            let ret = unique_ret_type(ctxt, *f, tys);
            assert_unique_sort(ctxt, &ret);
        }
        let class = ctxt.egraph.find(id);
        let Some(c) = class_const(ctxt, class) else {
            eprintln!("[smt] warning: could not create the class_const for {class}");
            continue;
        };
        ctxt.smt.assert(&c.eq(&expr));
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
        let c_root = class_const_given_sort(ctxt, absorbed, &c_absorbed.sort);
        ctxt.smt.assert(&c_absorbed.eq(&c_root));
    }
    ctxt.smt.max_merges_is = end;
    instantiate_coll_axioms(ctxt);
}
