//! The solver scope of a throwaway graph (`VerifyContext::with_scratch_graph`).

use super::failed::FailedQueries;
use crate::HashMap;
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::stats;
use crate::vmir::Type;

/// The translator state that names e-graph ids, saved while a throwaway graph
/// stands in for the live one (`VerifyContext::with_scratch_graph`).
pub(crate) struct ScratchScope {
    max_node_id: usize,
    max_merges_is: usize,
    class_types: HashMap<Id, Type>,
    program_foralls: Vec<usize>,
    coll_axiom_nodes: Vec<usize>,
    coll_axiom_instances: crate::dhash::HashSet<(usize, Box<[Type]>)>,
    unique_sorts_asserted: crate::dhash::HashSet<Type>,
    /// The live graph's id count: the clone's ids start here.
    live_ids: usize,
}

/// Open a solver scope before the live graph is swapped for a throwaway clone.
/// The clone hands out ids past the live graph's, and those ids are handed out
/// again once the live graph is back, for different terms. Everything the solver
/// learns about them has to go with the clone; that the constants stay declared
/// says nothing about them.
pub(crate) fn enter_scratch(ctxt: &mut VerifyContext) -> ScratchScope {
    ctxt.smt.solver.push(1);
    ctxt.smt.failed = FailedQueries::default();
    let tr = &ctxt.smt;
    ScratchScope {
        max_node_id: tr.max_node_id,
        max_merges_is: tr.max_merges_is,
        class_types: tr.class_types.clone(),
        program_foralls: tr.program_foralls.clone(),
        coll_axiom_nodes: tr.coll_axiom_nodes.clone(),
        coll_axiom_instances: tr.coll_axiom_instances.clone(),
        unique_sorts_asserted: tr.unique_sorts_asserted.clone(),
        live_ids: ctxt.egraph.len(),
    }
}

/// Drop what the solver learned on the throwaway graph: its facts (`pop`), the
/// watermarks past the live graph, and the sorts and constants cached for its
/// ids (a reused id may name a term of another sort). The
/// quantifier lists and the asserted axiom instances go back to the live
/// graph's: the clone's ids are reused, and an instance asserted inside the
/// scope was popped with it.
pub(crate) fn leave_scratch(ctxt: &mut VerifyContext, scope: ScratchScope) {
    let tr = &mut ctxt.smt;
    tr.solver.pop(1);
    tr.failed = FailedQueries::default();
    if tr.max_node_id != scope.max_node_id || tr.max_merges_is != scope.max_merges_is {
        stats::bump(|s| s.z3_timing.0.scratch_scopes += 1);
    }
    tr.max_node_id = scope.max_node_id;
    tr.max_merges_is = scope.max_merges_is;
    tr.class_types = scope.class_types;
    tr.program_foralls = scope.program_foralls;
    tr.coll_axiom_nodes = scope.coll_axiom_nodes;
    tr.coll_axiom_instances = scope.coll_axiom_instances;
    tr.unique_sorts_asserted = scope.unique_sorts_asserted;
    // A live id that got its constant inside the scope keeps it: the
    // constant still names that id, and a link equation it later causes (see
    // `sync_facts`) is merely redundant.
    tr.consts.truncate(scope.live_ids);
}
