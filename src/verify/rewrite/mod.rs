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

use std::cell::RefCell;
use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use crate::dhash::HashMap;
use crate::verify::egraph::symbols::Symbols;

pub(crate) mod function;
pub(crate) mod quantifier;
pub(crate) mod recipe;
pub(crate) mod structural;

pub(crate) use function::{CompiledDef, install_post, install_unfold};
pub(crate) use quantifier::{
    CompiledRecipe, PreparedTerm, PreparedTrigger, TermHead, Waiting, install_quantifier,
    retry_waiting,
};
pub(crate) use recipe::{AxiomInst, AxiomPure, build_instance_releasing_tokens};
pub(crate) use structural::{install_arity, install_structural, static_rule_names};

/// The deepest instance generation built. A termination bound: a matching loop
/// (an instance that builds a new term its own trigger matches) has no fixpoint,
/// and there are finitely many instances of each generation, since every class
/// of generation `g` holds a term built by an instance of generation at most `g`
/// or by the other rules from such classes (which terminate on their own).
///
/// Sized above the depth proofs need: the deepest measured is 11 (a crate's
/// type-level arithmetic; a bound of 8 loses proofs there). Z3's defaults
/// instantiate eagerly up to cost 10 and at a final check up to 20. Below the
/// round limit of a saturation, so a matching loop ends its run at a fixpoint.
pub(crate) const MAX_GENERATION: u32 = 16;

/// The primitives and actions the rules call, registered once per database and
/// shared by its clones.
pub(crate) struct Prims {
    /// The merge function of the value table.
    pub(crate) merge_values: ExternalFunctionId,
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
            structural: structural::Prims::register(db, symbols),
            function: function::Actions::register(db),
            quantifier: quantifier::Prims::register(db, symbols),
        }
    }
}

/// What the rules did since the last [`take_rule_log`]: time and matches.
#[derive(Default, Clone, Copy)]
pub(crate) struct RuleLog {
    /// Seconds.
    pub(crate) time: f64,
    pub(crate) matches: u64,
}

thread_local! {
    /// Accumulated by [`note_rules`], drained into `VerifyStats` at the end of a
    /// verification. One verification runs on one thread, and so do the rules.
    static RULE_LOG: RefCell<HashMap<Arc<str>, RuleLog>> = RefCell::default();
}

/// Record what one run of a rule set did.
pub(crate) fn note_rules(report: &egglog_reports::IterationReport) {
    RULE_LOG.with(|log| {
        let mut log = log.borrow_mut();
        for (name, runs) in report.rule_reports() {
            let entry = match log.get_mut(name) {
                Some(entry) => entry,
                None => log.entry(Arc::clone(name)).or_default(),
            };
            for run in runs {
                entry.time += run.search_and_apply_time.as_secs_f64();
                entry.matches += run.num_matches as u64;
            }
        }
    });
}

/// Drain what [`note_rules`] recorded, by rule name.
pub(crate) fn take_rule_log() -> std::collections::BTreeMap<String, RuleLog> {
    RULE_LOG.with(|log| {
        std::mem::take(&mut *log.borrow_mut())
            .into_iter()
            .map(|(name, entry)| (name.to_string(), entry))
            .collect()
    })
}
