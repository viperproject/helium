//! The rules of the verifier, as egglog rules over the tables of
//! [`crate::verify::egraph`].
//!
//! - [`structural`]: conditionals, arithmetic, equality, algebraic data types.
//!   Stated once per program, and, where a rule joins over applications,
//!   once per number of arguments.
//! - [`function`]: instantiating what is stated about a function at its calls.
//!   Two rules per number of arguments, joined with *facts*: which quantifiers
//!   state something about which function is a table, so a new one is a new row.
//! - [`quantifier`]: every quantifier that reaches a graph is compiled into one
//!   rule per trigger group.
//! - [`recipe`]: building a body's terms at given arguments: of a quantifier, or of a
//!   resource at a call.

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use crate::verify::egraph::generation::GenerationId;
use crate::verify::egraph::symbols::Symbols;
use crate::verify::egraph::{Builder, Rows, Rule, Table, Term};

pub(crate) mod function;
pub(crate) mod quantifier;
pub(crate) mod recipe;
pub(crate) mod structural;

pub(crate) use function::{install_definition, install_function_axiom};
pub(crate) use quantifier::{
    CompiledRecipe, PreparedTerm, PreparedTrigger, TermHead, Waiting, install_quantifier,
    retry_waiting,
};
pub(crate) use recipe::{AxiomInst, AxiomPure, Call, Calls, Gate, build_instance_releasing_tokens};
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
/// instantiate eagerly up to cost 10 and at a final check up to 20. It is what
/// termination rests on: a saturation runs until nothing changes
/// ([`EGraph::saturate`](crate::verify::egraph::EGraph::saturate)).
///
/// A quantifier whose instances build several terms that match it again makes
/// that many times more instances at each generation, far too many long
/// before this depth. The limit of each trigger set
/// ([`RecipeTable::limits`](crate::verify::quant::RecipeTable::limits)) is
/// what keeps those few; it only ever defers an instance this bound allows.
pub(crate) const MAX_GENERATION: u32 = 16;

/// The numbers under which egglog knows the primitives and actions that the rules call.
/// A clone of a database keeps them.
#[derive(Clone, Copy)]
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
            min: {
                let symbols = Arc::clone(symbols);
                crate::verify::egraph::primitive(db, move |args| {
                    let [a, b] = crate::verify::egraph::words(args);
                    Some(symbols.generation_min(GenerationId(a), GenerationId(b)).0)
                })
            },
            structural: structural::Prims::register(db, symbols),
            function: function::Actions::register(db),
            quantifier: quantifier::Prims::register(db, symbols),
        }
    }
}

/// The atoms that match an application by its key `row` (head, types,
/// arguments), in class `class` if it matters which. Its own generation
/// ([`Table::Depth`]): a rule that reads it is found again when the
/// application becomes shallower.
pub(super) fn applied(r: &mut Rule<'_>, mut row: Vec<Term>, class: Option<&Term>) -> Term {
    let n = row.len() - 2;
    let generation = r.symbol();
    if let Some(class) = class {
        row.push(class.clone());
        r.row(Table::App(n), &row);
        row.pop();
    }
    row.push(generation.clone());
    r.row(Table::Depth(n), &row);
    generation
}

/// Run `build` with what it builds as deep as a term of generation
/// `generation`, which it is built from, such as a construction (`accessor`).
///
/// The fields of a construction can be shallower than it, and a quantifier that
/// builds a construction and matches its fields would go on for ever.
///
/// As deep as the term itself (its `Table::Depth` row), and not as its class:
/// a construction that equals a value of the program is in a class of the input
/// however deep it was built.
pub(super) fn as_deep_as<R: Rows>(
    b: &mut Builder<'_, R>,
    generation: GenerationId,
    build: impl FnOnce(&mut Builder<'_, R>),
) {
    let deep = (b.host.symbols()).generation_max(b.host.building, generation);
    let outer = std::mem::replace(&mut b.host.building, deep);
    build(b);
    b.host.building = outer;
}
