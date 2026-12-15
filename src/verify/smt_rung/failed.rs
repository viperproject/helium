//! Which queries the solver already failed, so none is sent twice on the same
//! facts.

use super::SmtTranslation;
use crate::vmir::Polarity;
use egg::Id;

/// A query the solver failed: its goal's class and its path condition (cube included),
/// each by canonical class.
pub(crate) type QueryKey = (Id, Box<[(Id, Polarity)]>);

/// The queries the solver failed on the facts it has now, so the same query is not
/// sent again until the facts change.
///
/// Only unions, quantifiers and axiom instances change what the facts say: a
/// new node only defines a fresh class constant (`c == f(..)`), which any model
/// extends to, so it cannot turn a satisfiable query unsatisfiable. The
/// generation counts those; the set is dropped whenever it moves. A new node
/// can still give the solver's instantiation a term to match where none was, so a
/// skipped query could in principle have been proven: a completeness loss,
/// never a soundness one, since a skip answers "not proven".
///
/// Class ids name other terms once a throwaway graph's scope is left (see
/// [`enter_scratch`](super::enter_scratch)), so the set does not survive a scope change either way.
#[derive(Default)]
pub(super) struct FailedQueries {
    generation: (usize, usize, usize),
    queries: crate::dhash::HashSet<QueryKey>,
}

impl SmtTranslation {
    /// What the facts say, up to new term definitions (see [`FailedQueries`]).
    fn fact_generation(&self) -> (usize, usize, usize) {
        (
            self.max_merges_is,
            self.program_foralls.len(),
            self.coll_axiom_instances.len(),
        )
    }

    /// Whether the solver already failed `key` on the current facts. Call after
    /// [`sync_facts`](super::sync_facts).
    pub(crate) fn failed_before(&mut self, key: &QueryKey) -> bool {
        let generation = self.fact_generation();
        if self.failed.generation != generation {
            self.failed = FailedQueries {
                generation,
                queries: Default::default(),
            };
            return false;
        }
        self.failed.queries.contains(key)
    }

    /// Record that the solver failed `key` on the current facts.
    pub(crate) fn record_failed(&mut self, key: QueryKey) {
        let generation = self.fact_generation();
        if self.failed.generation != generation {
            self.failed = FailedQueries {
                generation,
                queries: Default::default(),
            };
        }
        self.failed.queries.insert(key);
    }
}
