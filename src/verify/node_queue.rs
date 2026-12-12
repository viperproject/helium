//! Per-rule work queues: semi-naive evaluation for the rules whose derivations
//! from one e-node depend only on that node's **neighborhood**, i.e. the roots of
//! its children, the [`ClassData`](crate::verify::analysis::ClassData) value and
//! unique constant of its children and of its own class.
//!
//! Such a rule derives nothing new from a node whose neighborhood did not change
//! since it last looked: its unions are idempotent, so the old derivations are
//! already in the graph. Instead of re-matching its whole op bucket every
//! iteration (where 99%+ of the matches re-derive old unions), a rule
//! [subscribes](NodeQueues::subscribe) to the operators it reads and receives
//! exactly the nodes whose neighborhood changed:
//!
//! * a node is **created** (`Analysis::make`);
//! * a child stops being a root: the node is a parent of a class absorbed by a
//!   union (`Analysis::pre_union`);
//! * a child's data changes: during a union (`pre_union`), during a rebuild (the
//!   class whose data `Analysis::remake` changes), or by a direct
//!   `set_analysis_data` ([`on_data_changed`]);
//! * its own class's data changes, or it moves into a class whose data differs
//!   from its old one (the same hooks).
//!
//! A rule whose conclusion survives every later union by congruence alone (the
//! accessor rule: `Cᵢ(x) ≡ aᵢ` for a node `C(a..)` of class `x`) subscribes to
//! creations only.
//!
//! The queues are part of the analysis, so they are cloned with the graph: a
//! unit's graph cloned from a saturated axiom base inherits drained queues. A
//! rule subscribing to a graph for the first time is seeded with every node of
//! its operators already there, so when a rule starts makes no difference to
//! what it derives.

use crate::dhash::HashMap;

use egg::{EGraph, Id, Language, Symbol};

use crate::verify::analysis::ConstFold;
use crate::verify::lang::{Discriminant, Symbolic};

/// One queued node, both forms possibly stale (the consumer canonicalizes).
#[derive(Debug, Clone)]
pub(crate) enum Item {
    /// The node `id` was created as: its class is `find(id)`, the node
    /// `id_to_node(id)`.
    Enode(Id),
    /// A node of `class`, by value: what a class's node list gives, which
    /// carries no enode ids.
    Node(Id, Symbolic),
}

/// One rule's subscription to one operator.
#[derive(Debug, Clone, Copy)]
struct Sub {
    queue: usize,
    created_only: bool,
}

/// The per-rule queues of one e-graph. See the module doc.
#[derive(Debug, Clone, Default)]
pub(crate) struct NodeQueues {
    subs: HashMap<Discriminant, Vec<Sub>>,
    by_rule: HashMap<Symbol, usize>,
    queues: Vec<Vec<Item>>,
}

impl NodeQueues {
    /// The queue of `rule`, subscribing it to `ops` (and seeding it with every
    /// node of `ops` already in the graph) on its first call for this graph.
    pub(crate) fn subscribe(
        egraph: &EGraph<Symbolic, ConstFold>,
        rule: Symbol,
        ops: &[Discriminant],
        created_only: bool,
    ) -> usize {
        let mut queues = egraph.analysis.node_queues.borrow_mut();
        if let Some(&queue) = queues.by_rule.get(&rule) {
            return queue;
        }
        let queue = queues.queues.len();
        let mut seed = Vec::new();
        for op in ops {
            queues.subs.entry(op.clone()).or_default().push(Sub {
                queue,
                created_only,
            });
            for class in egraph.classes_for_op(op).into_iter().flatten() {
                seed.extend(
                    egraph[class]
                        .nodes
                        .iter()
                        .filter(|n| n.discriminant() == *op)
                        .map(|n| Item::Node(class, n.clone())),
                );
            }
        }
        queues.queues.push(seed);
        queues.by_rule.insert(rule, queue);
        queue
    }

    /// Takes everything queued for `queue`.
    pub(crate) fn take(egraph: &EGraph<Symbolic, ConstFold>, queue: usize) -> Vec<Item> {
        std::mem::take(&mut egraph.analysis.node_queues.borrow_mut().queues[queue])
    }

    /// Whether `queue` holds work.
    pub(crate) fn is_empty(egraph: &EGraph<Symbolic, ConstFold>, queue: usize) -> bool {
        egraph.analysis.node_queues.borrow().queues[queue].is_empty()
    }

    /// Queue `item`, a node of operator `op`, for every subscriber (only the
    /// ones that want more than creations unless `created`).
    fn push(&mut self, op: &Discriminant, created: bool, item: impl Fn() -> Item) {
        let Some(subs) = self.subs.get(op) else {
            return;
        };
        for sub in subs {
            if created || !sub.created_only {
                self.queues[sub.queue].push(item());
            }
        }
    }
}

/// `enode` was just created as `id`.
pub(crate) fn on_created(egraph: &EGraph<Symbolic, ConstFold>, id: Id, enode: &Symbolic) {
    let mut queues = egraph.analysis.node_queues.borrow_mut();
    if queues.subs.is_empty() {
        return;
    }
    queues.push(&enode.discriminant(), true, || Item::Enode(id));
}

/// A child of every parent of `class` changes: its root (`class` is absorbed)
/// or its data.
pub(crate) fn on_child_changed(egraph: &EGraph<Symbolic, ConstFold>, class: Id) {
    let mut queues = egraph.analysis.node_queues.borrow_mut();
    if queues.subs.is_empty() {
        return;
    }
    for p in egraph[class].parents() {
        queues.push(&egraph.id_to_node(p).discriminant(), false, || {
            Item::Enode(p)
        });
    }
}

/// The data the nodes of `class` see changes: the class's own, or theirs by
/// moving into a class with different data.
pub(crate) fn on_class_changed(egraph: &EGraph<Symbolic, ConstFold>, class: Id) {
    let mut queues = egraph.analysis.node_queues.borrow_mut();
    if queues.subs.is_empty() {
        return;
    }
    for n in &egraph[class].nodes {
        queues.push(&n.discriminant(), false, || Item::Node(class, n.clone()));
    }
}

/// `class`'s data is about to change outside a union or a rebuild (a direct
/// `set_analysis_data`): its own nodes see it, and egg re-makes its parents,
/// which does not reach the queues, so queue those too.
pub(crate) fn on_data_changed(egraph: &EGraph<Symbolic, ConstFold>, class: Id) {
    let class = egraph.find(class);
    on_class_changed(egraph, class);
    on_child_changed(egraph, class);
}
