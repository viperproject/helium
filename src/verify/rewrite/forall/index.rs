//! The scheduler records changed applications and invalidated trigger groups.
//! Matching always queries a rebuilt graph. Only the current batch owns deltas.
use super::Graph;
use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::Data;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::verify::quant::RecipeTable;
use crate::vmir::Literal;
use egg::{Id, Language};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Group {
    pub(super) quant: Id,
    pub(super) group: usize,
}

pub(super) type Ordered<K, V> = indexmap::IndexMap<K, V, rustc_hash::FxBuildHasher>;
pub(super) type Delta = Ordered<Symbolic, Id>;

#[derive(Default)]
pub(super) struct Batch {
    // None searches the whole group. Some(slot) restricts that root result slot to the delta.
    pub(super) groups: Vec<(Group, Option<usize>)>,
    pub(super) deltas: Ordered<Discriminant, Delta>,
}

#[derive(Debug, Clone, Default)]
struct Bucket {
    triggers: Vec<(Group, usize)>,
    truth: bool,
    depth: usize,
    // Union across triggers. The join checks the full path for each group.
    nested_args: HashSet<usize>,
}

#[derive(Debug, Clone, Default)]
pub(in crate::verify) struct ForallIndex {
    next: usize,
    buckets: HashMap<Discriminant, Bucket>,
    waiting: HashMap<Id, HashSet<Group>>,
    missing: HashMap<Option<Id>, HashMap<Discriminant, HashSet<Group>>>,
}

/// Before a union, record the affected IDs and the applications entering
/// the true class while the two classes are still distinguishable.
#[derive(Debug, Clone, Default)]
pub(in crate::verify) struct TriggerChanges {
    dirty: Vec<Id>,
    became_true: Vec<Symbolic>,
    ancestors: Vec<(Id, usize)>,
    roots: Vec<Id>,
}

/// The only graph reads available to guard evaluation. Every observation
/// that could change a failed guard must have a corresponding wakeup.
pub(super) struct GuardReads<'a> {
    graph: &'a Graph,
    classes: Vec<Id>,
    missing: Vec<Symbolic>,
}

impl GuardReads<'_> {
    pub(super) fn value(&mut self, c: Id) -> &Data {
        let data = &self.graph[c].data;
        if data.known().is_none() {
            self.classes.push(c);
        }
        &data.value
    }

    pub(super) fn lookup(&mut self, mut node: Symbolic) -> Option<Id> {
        let found = self.graph.lookup(&mut node);
        if found.is_none() {
            // Any operand can gain an alias, even a literal whose value is
            // fixed. A merge can then satisfy this lookup without a new node.
            self.classes.extend_from_slice(node.children());
            self.missing.push(node);
        }
        found
    }

    pub(super) fn fold<'a>(&self, node: &Symbolic, operand: impl Fn(&Id) -> &'a Data) -> Data {
        self.graph.analysis.fold_value(node, operand)
    }
}

impl ForallIndex {
    pub(super) fn has_work(&self, g: &Graph) -> bool {
        let changes = &g.analysis.pending.borrow().triggers;
        (g.analysis.first_forall.is_some() && self.next < g.nodes().len())
            || !changes.dirty.is_empty()
            || !changes.became_true.is_empty()
            || !changes.ancestors.is_empty()
            || !changes.roots.is_empty()
    }

    /// One immutable, rebuilt graph for matching and probing. Earlier rules
    /// may have merged operands since search, leaving lookup keys stale.
    /// Restore the index before building instances so their unions notify it.
    pub(super) fn with_batch<T>(
        g: &mut Graph,
        table: &RecipeTable,
        run: impl FnOnce(&Graph, &mut Self, &Batch) -> Vec<T>,
    ) -> Vec<T> {
        if !g.analysis.forall_index.has_work(g) {
            return Vec::new();
        }
        if !g.clean {
            g.rebuild();
        }
        let changes = std::mem::take(&mut g.analysis.pending.get_mut().triggers);
        let mut index = std::mem::take(&mut g.analysis.forall_index);
        let batch = index.drain(g, table, changes);
        let result = run(g, &mut index, &batch);
        g.analysis.forall_index = index;
        result
    }

    fn drain(&mut self, g: &Graph, table: &RecipeTable, mut changes: TriggerChanges) -> Batch {
        let mut retries = Vec::new();
        for root in changes.roots {
            if let Some(jobs) = self.waiting.remove(&root) {
                retries.extend(jobs);
            }
            if let Some(jobs) = self.missing.remove(&Some(root)) {
                retries.extend(jobs.into_values().flatten());
            }
        }
        // Process a layer at a time. A parent reached from many children
        // only needs to check its nested arguments once in this layer.
        let mut seen = HashMap::default();
        let mut parents = Vec::new();
        while !changes.ancestors.is_empty() {
            for (c, h) in changes.ancestors.drain(..) {
                let c = g.find(c);
                let depth = seen.entry(c).or_insert(0);
                if h > *depth {
                    *depth = h;
                    parents.extend(g[c].parents());
                }
            }
            parents.sort_unstable();
            parents.dedup();
            for p in parents.drain(..) {
                let node = g.id_to_node(p);
                let Some(b) = self.buckets.get(&node.discriminant()) else {
                    continue;
                };
                let inputs = b.nested_args.iter().filter_map(|&i| node.children().get(i));
                if let Some(&h) = inputs.filter_map(|&x| seen.get(&g.find(x))).max() {
                    changes.dirty.push(p);
                    if h > 1 && b.depth > 0 {
                        changes.ancestors.push((p, (h - 1).min(b.depth)))
                    }
                }
            }
        }
        let mut batch = Batch::default();
        let mut record = |op, node, class| {
            batch.deltas.entry(op).or_default().insert(node, class);
        };
        // A new group searches the whole graph, including every older node.
        let first = self
            .next
            .max(g.analysis.first_forall.map_or(0, usize::from));
        self.next = g.nodes().len();
        changes.dirty.extend((first..self.next).map(Id::from));
        changes.dirty.sort_unstable();
        changes.dirty.dedup();
        for id in changes.dirty {
            let node = g.id_to_node(id);
            let new = usize::from(id) >= first;
            if new {
                self.created(g, node, &mut retries);
            }
            if let Symbolic::Forall(rid, ..) = node {
                for (group, plan) in table.plans(*rid).iter().enumerate() {
                    let key = Group { quant: id, group };
                    retries.push(key);
                    if new {
                        for (op, depth, parent, i) in &plan.nested {
                            let parent = self.buckets.entry(parent.clone()).or_default();
                            parent.nested_args.insert(*i);
                            let b = self.buckets.entry(op.clone()).or_default();
                            b.depth = b.depth.max(*depth);
                        }
                        for (op, slot, truth) in &plan.roots {
                            let b = self.buckets.entry(op.clone()).or_default();
                            b.triggers.push((key, *slot));
                            b.truth |= *truth;
                        }
                    }
                }
            } else {
                let op = node.discriminant();
                if self
                    .buckets
                    .get(&op)
                    .is_some_and(|b| !b.triggers.is_empty())
                {
                    record(op, node.clone().map_children(|c| g.find(c)), g.find(id));
                }
            }
        }
        for mut node in changes.became_true {
            let class = g.lookup(&mut node).expect("merged application");
            record(node.discriminant(), node, class);
        }

        // A registration or a retry covers every delta for the group.
        // Key by the quantifier node, since captures can now be aliases.
        retries.sort_unstable();
        retries.dedup();
        let mut seen = HashMap::default();
        for (key, slot) in retries.into_iter().map(|k| (k, None)).chain(
            batch
                .deltas
                .keys()
                .flat_map(|op| self.buckets[op].triggers.iter().map(|&(k, p)| (k, Some(p)))),
        ) {
            let q = g.id_to_node(key.quant).clone().map_children(|c| g.find(c));
            let entry = seen.entry((q, key.group)).or_insert_with(HashSet::default);
            if !entry.contains(&None) && entry.insert(slot) {
                batch.groups.push((key, slot));
            }
        }
        batch
    }

    pub(super) fn wait(&mut self, c: Id, job: Group) {
        self.waiting.entry(c).or_default().insert(job);
    }

    pub(super) fn check_guard(
        &mut self,
        g: &Graph,
        job: Group,
        check: impl FnOnce(&mut GuardReads) -> bool,
    ) -> bool {
        debug_assert!(g.clean);
        let mut reads = GuardReads {
            graph: g,
            classes: Vec::new(),
            missing: Vec::new(),
        };
        if check(&mut reads) {
            return true;
        }
        for c in reads.classes {
            self.wait(c, job);
        }
        for node in reads.missing {
            // Creation visits every child, so just one index key suffices.
            let child = node
                .children()
                .iter()
                .copied()
                .find(|&c| g[c].data.known().is_none())
                .or_else(|| node.children().first().copied());
            self.missing
                .entry(child)
                .or_default()
                .entry(node.discriminant())
                .or_default()
                .insert(job);
        }
        false
    }

    fn created(&mut self, g: &Graph, n: &Symbolic, retries: &mut Vec<Group>) {
        if self.missing.is_empty() {
            return;
        }
        for child in std::iter::once(None).chain(n.children().iter().map(|&c| Some(g.find(c)))) {
            if let Some(entries) = self.missing.get_mut(&child) {
                if let Some(jobs) = entries.remove(&n.discriminant()) {
                    retries.extend(jobs);
                }
                if entries.is_empty() {
                    self.missing.remove(&child);
                }
            }
        }
    }
}

impl TriggerChanges {
    pub(in crate::verify) fn changed(&mut self, g: &Graph, root: Id) {
        let index = &g.analysis.forall_index;
        if index.waiting.contains_key(&root) || index.missing.contains_key(&Some(root)) {
            self.roots.push(root);
        }
    }

    pub(in crate::verify) fn merging(&mut self, g: &Graph, a: Id, b: Id) {
        self.changed(g, a);
        self.changed(g, b);
        let buckets = &g.analysis.forall_index.buckets;
        if buckets.is_empty() {
            return;
        }
        // Equality with the true literal is the event, even if its class
        // loses the union. Record applications before the classes coalesce.
        if let Some(t) = g.lookup(Symbolic::Lit(Literal::Bool(true)))
            && (a == t || b == t)
        {
            let other = if a == t { b } else { a };
            for node in &g[other].nodes {
                if buckets.get(&node.discriminant()).is_some_and(|b| b.truth) {
                    self.became_true.push(node.clone());
                }
            }
        }
        // Every new match crosses this equality. On either side we can
        // follow its parents (including captures) and climb from its nested
        // terms after rebuild. Choose less work independently of egg's root.
        let cost = |id: Id| g[id].nodes.len() + g[id].parents().len();
        let side = if cost(a) < cost(b) { a } else { b };
        for p in g[side].parents() {
            let node = g.id_to_node(p);
            if let Symbolic::Forall(..) = node {
                self.dirty.push(p)
            } else if let Some(b) = buckets.get(&node.discriminant()) {
                self.dirty.push(p);
                if b.depth > 0 {
                    self.ancestors.push((p, b.depth))
                }
            }
        }
        for n in &g[side].nodes {
            if let Some(b) = buckets.get(&n.discriminant())
                && b.depth > 0
            {
                self.ancestors.push((side, b.depth))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vmir::{BinOp, Literal};

    /// A failed lookup must wake whichever operand acquired an alias and
    /// whichever class survived. No new comparison is added after the miss.
    #[test]
    fn guard_lookup_tracks_both_operands_in_either_merge_direction() {
        let table = RecipeTable::default();
        for literal_first in [false, true] {
            for keep_literal in [false, true] {
                let mut g = Graph::default();
                let zero = g.add(Symbolic::Lit(Literal::Int(0.into())));
                let x = g.add(Symbolic::Fresh(0));
                let k = g.add(Symbolic::Fresh(1));
                let cmp =
                    |y| Symbolic::Binary(BinOp::LtI, if literal_first { [y, x] } else { [x, y] });
                let existing = g.add(cmp(k));
                // Give zero and k equal parent counts so the first union argument wins.
                g.add(Symbolic::Binary(BinOp::Eq, [zero, x]));
                let job = Group { quant: x, group: 0 };
                g.rebuild();
                let mut index = ForallIndex::default();
                assert!(!index.check_guard(&g, job, |reads| reads.lookup(cmp(zero)).is_some()));
                g.analysis.forall_index = index;
                let (keep, gone) = if keep_literal { (zero, k) } else { (k, zero) };
                g.union(keep, gone);
                assert_eq!(g.find(gone), keep);
                let retries = ForallIndex::with_batch(&mut g, &table, |g, _, batch| {
                    assert_eq!(g.lookup(cmp(zero)), Some(g.find(existing)));
                    batch.groups.clone()
                });
                assert_eq!(retries, [(job, None)]);
            }
        }
    }
}
