//! The rules of the verifier, as egglog rules over the tables of
//! [`crate::verify::egraph`].
//!
//! - [`structural`]: folding, conditionals, arithmetic, equality, algebraic data
//!   types. Stated once per program, and, where a rule joins over applications,
//!   once per number of arguments.
//! - [`function`]: unfolding function definitions and stating postconditions.
//!   Three rules per number of arguments, joined with *facts*: which functions
//!   to unfold is a table, so a new definition is a new row.
//! - [`quantifier`]: every quantifier that reaches a graph is compiled into one
//!   rule per trigger group.
//! - [`recipe`]: building the instance of a body or an axiom, for the last two.

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use crate::verify::egraph::symbols::Symbols;

pub(crate) mod function;
pub(crate) mod quantifier;
pub(crate) mod recipe;
pub(crate) mod structural;

pub(crate) use function::{CompiledDef, PublishedDef, install_post, install_unfold};
pub(crate) use quantifier::{
    CompiledRecipe, PreparedTerm, PreparedTrigger, TermHead, Waiting, install_quantifier,
    retry_waiting,
};
pub(crate) use recipe::{AxiomInst, AxiomPure, build_instance_releasing_tokens};
pub(crate) use structural::{install_arity, install_structural, static_rule_names};

/// The deepest instance generation built. A termination bound: a matching loop
/// (an instance that builds a new term its own trigger matches) has no fixpoint,
/// and there are finitely many instances of each generation: their matches go
/// through terms of lower generations only, which are built by the instances up
/// to there and by the other rules from those (which terminate on their own).
///
/// Sized above the depth proofs need: the deepest measured was 11 (a crate's
/// type-level arithmetic; a bound of 8 lost proofs there), when a match counted
/// as deep as its classes. By its terms it is at least as deep. Z3's defaults
/// instantiate eagerly up to cost 10 and at a final check up to 20. It is the
/// only bound there is: a saturation runs until nothing changes
/// ([`EGraph::saturate`](crate::verify::egraph::EGraph::saturate)).
pub(crate) const MAX_GENERATION: u32 = 16;

/// The depth a saturation starts with, however large the graph. It goes deeper only
/// while the graph is small enough ([`Level::Within`]). Most programs have no
/// deeper instances, and for them this is the fixpoint.
///
/// [`Level::Within`]: crate::verify::egraph::Level::Within
pub(crate) const FIRST_DEPTH: u32 = 4;

/// How many terms instances may build at the first attempt at a question about a
/// graph with `others` terms besides: as many again, and some for small graphs.
pub(crate) fn instance_allowance(others: usize) -> usize {
    1000 + others
}

/// How many terms instances may build at each attempt at a question, the first
/// given. Each attempt goes on from the graph the last one left.
///
/// Most proofs are shallow, while a graph can grow exponentially with the depth: an
/// exhaustiveness axiom over three constructors names two new terms per instance
/// that it matches again. So a graph is deepened further only for a question that
/// needs it. The steps are in the size and not in the depth, because an attempt
/// costs what its graph does: with sizes that multiply, all attempts together cost
/// little more than the last, and a matching loop that adds a few terms per
/// generation is run to its end in the first.
pub(crate) fn allowances(first: usize) -> impl Iterator<Item = usize> {
    std::iter::successors(Some(first), |&n| Some(n.saturating_mul(4)))
}

/// The primitives and actions the rules call, registered once per database and
/// shared by its clones.
pub(crate) struct Prims {
    /// The merge function of the value table.
    pub(crate) merge_values: ExternalFunctionId,
    /// The merge function of the generations.
    pub(crate) min: ExternalFunctionId,
    pub(crate) structural: structural::Prims,
    pub(crate) function: function::Actions,
    pub(crate) quantifier: quantifier::Prims,
}

impl Prims {
    pub(crate) fn register(db: &mut Db, symbols: &Arc<Symbols>) -> Self {
        let values = Arc::clone(symbols);
        Self {
            merge_values: crate::verify::egraph::primitive(db, move |args| {
                use crate::verify::egraph::symbols::ValueId;
                let [a, b] = crate::verify::egraph::words(args);
                Some(values.merge(ValueId(a), ValueId(b)).0)
            }),
            min: crate::verify::egraph::primitive(db, |args| {
                let [a, b] = crate::verify::egraph::words(args);
                Some(a.min(b))
            }),
            structural: structural::Prims::register(db, symbols),
            function: function::Actions::register(db),
            quantifier: quantifier::Prims::register(db, symbols),
        }
    }
}
