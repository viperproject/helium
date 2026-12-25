//! Which queries the solver already failed, so none is sent twice on the same
//! facts.

use super::SmtTranslation;
use super::query::Foralls;
use crate::verify::egraph::Id;
use crate::vmir::Polarity;

/// A query the solver failed: its goal's class and its whole path condition,
/// each by canonical class.
pub(super) type QueryKey = (Id, Box<[(Id, Polarity)]>);

/// The queries the solver failed on the facts it has now, so the same query is not
/// sent again until the facts change.
///
/// Only unions, quantifiers and axiom instances change what the facts say: a
/// new node only defines a fresh class constant (`c == f(..)`), which any model
/// extends to, so it cannot turn a satisfiable query unsatisfiable. The
/// generation counts those; the set is dropped whenever it moves. A new node
/// can still give the solver's instantiation a term to match where none was, so a
/// skipped query could in principle have been proven: a completeness loss,
/// never a soundness one, since a skip answers "not proven". An axiom counts from when it
/// starts to wait ([`super::waiting`]): until a term can match it, it says nothing.
///
/// Class ids name other terms once a throwaway graph's scope is left (see
/// [`enter_scratch`](super::enter_scratch)), so the set does not survive a scope change either way.
#[derive(Default)]
pub(super) struct FailedQueries {
    generation: (usize, usize, usize),
    /// What each query that failed was allowed. With more it may still be
    /// proven.
    queries: crate::dhash::HashMap<QueryKey, Foralls>,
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

    /// What the solver was allowed when it failed `key` on the current facts, if
    /// it did. Call after [`sync_facts`](super::sync::sync_facts).
    pub(super) fn failed_before(&mut self, key: &QueryKey) -> Option<Foralls> {
        let generation = self.fact_generation();
        if self.failed.generation != generation {
            self.failed = FailedQueries {
                generation,
                queries: Default::default(),
            };
            return None;
        }
        self.failed.queries.get(key).copied()
    }

    /// Record that the solver failed `key` on the current facts, allowed
    /// `foralls`.
    pub(super) fn record_failed(&mut self, key: QueryKey, foralls: Foralls) {
        let generation = self.fact_generation();
        if self.failed.generation != generation {
            self.failed = FailedQueries {
                generation,
                queries: Default::default(),
            };
        }
        self.failed.queries.insert(key, foralls);
    }
}
