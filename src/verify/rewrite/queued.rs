//! Queue-driven rules: a rule that reads only a node's neighborhood runs on the
//! nodes whose neighborhood changed since it last ran, not on its whole op
//! bucket. See [`node_queue`](crate::verify::node_queue) for what is queued and
//! why that reaches the same fixpoint.

use std::sync::Arc;

use egg::{
    Applier, EGraph, Id, Language, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var,
};

use crate::dhash::HashSet;
use crate::verify::analysis::ConstFold;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::verify::node_queue::{Item, NodeQueues};

use super::*;

/// What a queue-driven rule does with one node: derive from the node, its
/// children's roots and data and its class's data, and make the unions.
/// `class` and the node's children are canonical when called.
pub(super) trait NodeRule: Send + Sync + 'static {
    fn apply_node(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        node: &Symbolic,
        changed: &mut Vec<Id>,
    );
}

impl<F> NodeRule for F
where
    F: Fn(&mut EGraph<Symbolic, ConstFold>, Id, &Symbolic, &mut Vec<Id>) + Send + Sync + 'static,
{
    fn apply_node(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        class: Id,
        node: &Symbolic,
        changed: &mut Vec<Id>,
    ) {
        self(egraph, class, node, changed)
    }
}

/// A rule run from its own [`NodeQueues`] queue over the nodes of `ops`.
/// `created_only`: the rule's conclusions survive every later union by
/// congruence, so it needs each node once, when it is created.
pub(super) fn queue_rule(
    name: &str,
    ops: Vec<Discriminant>,
    created_only: bool,
    rule: impl NodeRule,
) -> Rule {
    let searcher = QueueSearcher {
        name: Symbol::from(name),
        ops: ops.into(),
        created_only,
    };
    let applier = QueueApplier {
        searcher: searcher.clone(),
        rule: Arc::new(rule),
    };
    Rewrite::new(name, searcher, applier).expect("queue rule")
}

/// One placeholder match while the rule's queue holds work, none otherwise: the
/// applier drains the queue and ignores the match. Subscribes the rule to the
/// graph on first use.
#[derive(Clone)]
pub(super) struct QueueSearcher {
    name: Symbol,
    ops: Arc<[Discriminant]>,
    created_only: bool,
}

impl QueueSearcher {
    fn queue(&self, egraph: &EGraph<Symbolic, ConstFold>) -> usize {
        NodeQueues::subscribe(egraph, self.name, &self.ops, self.created_only)
    }

    fn reads(&self, node: &Symbolic) -> bool {
        self.ops.contains(&node.discriminant())
    }
}

impl Searcher<Symbolic, ConstFold> for QueueSearcher {
    fn search_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        limit: usize,
    ) -> Vec<SearchMatches<'_, Symbolic>> {
        let queue = self.queue(egraph);
        if limit == 0 || NodeQueues::is_empty(egraph, queue) {
            return vec![];
        }
        // Any class: the applier does not read it.
        let eclass = egraph
            .classes()
            .next()
            .expect("queued work in an empty graph")
            .id;
        vec![SearchMatches {
            eclass,
            substs: vec![Subst::default()],
            ast: None,
        }]
    }

    /// Every class holding a node of the rule's operators: what
    /// [`QueueApplier::apply_one`] walks.
    fn search_eclass_with_limit(
        &self,
        egraph: &EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        egraph[eclass]
            .nodes
            .iter()
            .any(|n| self.reads(n))
            .then(|| SearchMatches {
                eclass,
                substs: vec![Subst::default()],
                ast: None,
            })
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}

/// Drains the rule's queue to a fixpoint. The rule's own unions queue the nodes
/// they affect, so derivations chain within the iteration at a cost
/// proportional to what changed. Only for derivations that terminate on their
/// own: unions plus a bounded set of new terms.
pub(super) struct QueueApplier {
    searcher: QueueSearcher,
    rule: Arc<dyn NodeRule>,
}

impl Applier<Symbolic, ConstFold> for QueueApplier {
    fn apply_matches(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        _matches: &[SearchMatches<Symbolic>],
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let queue = self.searcher.queue(egraph);
        let mut changed = Vec::new();
        let mut seen = HashSet::default();
        loop {
            let batch = NodeQueues::take(egraph, queue);
            if batch.is_empty() {
                break;
            }
            // A node queued twice in one batch is looked at once; one whose
            // neighborhood changes after that is queued again by the change.
            seen.clear();
            for item in batch {
                let (class, node) = match item {
                    Item::Enode(id) => (id, egraph.id_to_node(id).clone()),
                    Item::Node(class, node) => (class, node),
                };
                let class = egraph.find(class);
                let node = node.map_children(|c| egraph.find(c));
                if seen.insert((class, node.clone())) {
                    self.rule.apply_node(egraph, class, &node, &mut changed);
                }
            }
        }
        changed
    }

    /// Applies the rule to every node of `eclass` it reads, regardless of the
    /// queue.
    fn apply_one(
        &self,
        egraph: &mut EGraph<Symbolic, ConstFold>,
        eclass: Id,
        _subst: &Subst,
        _searcher_ast: Option<&PatternAst<Symbolic>>,
        _rule_name: Symbol,
    ) -> Vec<Id> {
        let nodes: Vec<Symbolic> = egraph[egraph.find(eclass)]
            .nodes
            .iter()
            .filter(|n| self.searcher.reads(n))
            .cloned()
            .collect();
        let mut changed = Vec::new();
        for node in nodes {
            let class = egraph.find(eclass);
            let node = node.map_children(|c| egraph.find(c));
            self.rule.apply_node(egraph, class, &node, &mut changed);
        }
        changed
    }

    fn vars(&self) -> Vec<Var> {
        vec![]
    }
}
