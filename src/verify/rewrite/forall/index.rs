//! Incremental matching joins trigger positions to application IDs by operator.
//! New applications visit existing triggers. A new or changed quantifier
//! visits candidates for one anchor per group and subscribes to truth changes.
use super::{Graph, PreparedTerm, TermHead};
use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::Data;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::verify::quant::RecipeTable;
use egg::{Id, Language};
use itertools::Either;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Trigger {
    pub(super) quant: Id,
    pub(super) group: usize,
    pub(super) term: usize,
}
pub(super) type Job = (Trigger, Id);
pub(super) struct Batch {
    applications: Vec<Id>,
    deltas: HashMap<Discriminant, Vec<Id>>,
    retries: Vec<Job>,
    triggers: Vec<Trigger>,
    first: usize,
}

#[derive(Debug, Clone, Default)]
struct Bucket {
    nodes: Vec<Id>,
    triggers: Vec<Trigger>,
    captured: Vec<Trigger>,
    // Number of enclosing applications when this head occurs inside a trigger.
    depth: usize,
}

#[derive(Debug, Clone, Default)]
pub(in crate::verify) struct ForallIndex {
    next: usize,
    buckets: HashMap<Discriminant, Bucket>,
    waiting: HashMap<Id, HashSet<Job>>,
    missing: HashMap<Option<Id>, HashMap<Discriminant, HashSet<Job>>>,
}

/// Parent lists and class membership disappear during a union. Record just
/// the affected IDs while both classes are still available.
#[derive(Debug, Clone, Default)]
pub(in crate::verify) struct TriggerChanges {
    dirty: Vec<Id>,
    ancestors: Vec<(Id, usize)>,
    roots: Vec<Id>,
}

fn application(n: &Symbolic) -> bool {
    matches!(
        n,
        Symbolic::FuncApp(..) | Symbolic::Coll(..) | Symbolic::CollLit(..)
    )
}

/// Rebuilding coalesces congruent applications but their original IDs
/// remain in the operator and parent lists. Join each canonical node once.
/// Distinct applications can share a result class, so the class alone is
/// not a key.
fn distinct<'a>(g: &'a Graph, ids: impl Iterator<Item = Id> + 'a) -> impl Iterator<Item = Id> + 'a {
    let mut seen = HashSet::default();
    let single = ids.size_hint().1 == Some(1);
    ids.filter(move |&id| {
        single || seen.insert(g.id_to_node(id).clone().map_children(|c| g.find(c)))
    })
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
    fn nodes(&self, op: &Discriminant) -> &[Id] {
        self.buckets.get(op).map_or(&[], |b| &b.nodes)
    }

    /// Both a nested term and a true-trigger have a fixed result class.
    /// Search the smallest of its nodes, the operator bucket and the parents
    /// of a fixed argument. Only the rebuilt class is already canonical.
    pub(super) fn in_class<'a>(
        &'a self,
        g: &'a Graph,
        class: Id,
        term: &PreparedTerm,
        caps: &[Id],
        bound: &[Option<Id>],
    ) -> impl Iterator<Item = &'a Symbolic> + use<'a> {
        let PreparedTerm::App { head, .. } = term else {
            unreachable!()
        };
        let nodes = &g[class].nodes;
        let bucket = self.nodes(&head.discriminant());
        let fixed = parents(g, term, caps, bound, nodes.len().min(bucket.len()));
        let ids = match (fixed, head) {
            (Some(ids), _) => Either::Left(ids.into_iter()),
            (None, _) if nodes.len() <= bucket.len() => return Either::Left(nodes.iter()),
            (None, TermHead::Func { func, .. }) if g.clean => {
                // All instantiations of a function are contiguous after rebuild.
                let first = Symbolic::FuncApp(*func, Box::new([]), Box::new([]));
                let start = nodes.partition_point(|n| n < &first);
                let rest = &nodes[start..];
                let end = rest.partition_point(|n| head.children_of(n).is_some());
                return Either::Left(rest[..end].iter());
            }
            _ => Either::Right(bucket.iter().copied()),
        };
        let ids = ids.filter(move |&id| g.find(id) == class);
        Either::Right(distinct(g, ids).map(|id| g.id_to_node(id)))
    }

    /// Use the same search for new quantifiers and the remaining terms of a
    /// multi-pattern. At registration only captures and literals are fixed.
    pub(super) fn candidates<'a>(
        &'a self,
        g: &Graph,
        term: &PreparedTerm,
        caps: &[Id],
        bound: &[Option<Id>],
        delta: Option<&'a [Id]>,
    ) -> impl Iterator<Item = Id> + use<'a> {
        let PreparedTerm::App { head, .. } = term else {
            unreachable!("trigger roots are applications")
        };
        let bucket = delta.unwrap_or_else(|| self.nodes(&head.discriminant()));
        match parents(g, term, caps, bound, bucket.len()) {
            Some(mut ids) => {
                if delta.is_some() {
                    ids.retain(|id| bucket.binary_search(id).is_ok());
                }
                Either::Left(ids.into_iter())
            }
            None => Either::Right(bucket.iter().copied()),
        }
    }

    pub(super) fn has_work(&self, g: &Graph) -> bool {
        let changes = &g.analysis.pending.borrow().triggers;
        self.next < g.nodes().len()
            || !changes.dirty.is_empty()
            || !changes.ancestors.is_empty()
            || !changes.roots.is_empty()
    }

    fn nested(&mut self, term: &PreparedTerm, depth: usize) {
        let op = match term {
            PreparedTerm::App { head, args } => {
                for a in args {
                    self.nested(a, depth + 1)
                }
                head.discriminant()
            }
            PreparedTerm::Lit(l) => Discriminant::Lit(l.clone()),
            _ => return,
        };
        let b = self.buckets.entry(op).or_default();
        b.depth = b.depth.max(depth);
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

    #[cfg(test)]
    pub(super) fn for_terms(g: &Graph) -> Self {
        let mut index = Self::default();
        index.drain(g, &RecipeTable::default(), TriggerChanges::default());
        index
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
        // Expand only as far as a nested pattern can reach. Keep the largest
        // remaining distance when paths through the graph meet.
        let mut seen = HashMap::default();
        while let Some((c, h)) = changes.ancestors.pop() {
            let c = g.find(c);
            let depth = seen.entry(c).or_insert(0);
            if *depth >= h {
                continue;
            }
            *depth = h;
            for p in g[c].parents() {
                if application(g.id_to_node(p)) {
                    changes.dirty.push(p);
                    if h > 1 {
                        changes.ancestors.push((p, h - 1))
                    }
                }
            }
        }
        let mut applications = Vec::new();
        let mut triggers = Vec::new();
        let first = self.next;
        self.next = g.nodes().len();
        changes.dirty.extend((first..self.next).map(Id::from));
        changes.dirty.sort_unstable();
        changes.dirty.dedup();
        for id in changes.dirty {
            let node = g.id_to_node(id);
            let new = usize::from(id) >= first;
            if new {
                self.created(g, node, &mut retries)
            }
            if let Symbolic::Forall(rid, _, caps) = node {
                for (group, ts) in table.get(*rid).groups.iter().enumerate() {
                    let anchor = ts.iter().position(|t| t.must_be_true).unwrap_or(0);
                    for (term, t) in ts.iter().enumerate() {
                        let PreparedTerm::App { head, args } = &t.term else {
                            continue;
                        };
                        let trigger = Trigger {
                            quant: id,
                            group,
                            term,
                        };
                        if new {
                            for a in args {
                                self.nested(a, 1)
                            }
                            let bucket = self.buckets.entry(head.discriminant()).or_default();
                            if caps.is_empty() {
                                bucket.triggers.push(trigger);
                            } else {
                                bucket.captured.push(trigger);
                            }
                        }
                        // Every true-trigger must observe future transitions to true.
                        if term == anchor || t.must_be_true {
                            triggers.push(trigger);
                        }
                    }
                }
            } else if application(node) {
                let bucket = self.buckets.entry(node.discriminant()).or_default();
                if new {
                    bucket.nodes.push(id)
                }
                if !bucket.triggers.is_empty() || !bucket.captured.is_empty() {
                    applications.push(id);
                }
            }
        }
        // Only captured triggers need a reverse join from fixed leaves.
        let canonical = |id| g.id_to_node(id).clone().map_children(|c| g.find(c));
        let mut dirty = HashSet::default();
        applications.retain(|&id| dirty.insert(canonical(id)));
        let mut deltas: HashMap<_, Vec<_>> = HashMap::default();
        for &id in &applications {
            let op = g.id_to_node(id).discriminant();
            if !self.buckets[&op].captured.is_empty() {
                deltas.entry(op).or_default().push(id);
            }
        }
        // A changed application already visits all its triggers. Other
        // retries can now be congruent on either side of the join.
        retries.sort_unstable();
        retries.dedup();
        let mut seen = HashSet::default();
        retries.retain(|&(t, id)| {
            let app = canonical(id);
            !dirty.contains(&app) && seen.insert((canonical(t.quant), t.group, t.term, app))
        });
        Batch {
            applications,
            deltas,
            triggers,
            retries,
            first,
        }
    }

    pub(super) fn pairs<'a>(
        &'a self,
        g: &'a Graph,
        table: &'a RecipeTable,
        batch: &'a Batch,
    ) -> impl Iterator<Item = Job> + 'a {
        let plain = batch.applications.iter().flat_map(move |&id| {
            self.buckets[&g.id_to_node(id).discriminant()]
                .triggers
                .iter()
                .take_while(|t| usize::from(t.quant) < batch.first)
                .map(move |&t| (t, id))
        });
        let old = batch.deltas.iter().flat_map(move |(op, ids)| {
            self.buckets[op]
                .captured
                .iter()
                .take_while(|t| usize::from(t.quant) < batch.first)
                .map(move |&t| (t, Some(ids.as_slice())))
        });
        let new = batch.triggers.iter().map(|&t| (t, None));
        let mut seen = HashSet::default();
        let anchored = new
            .chain(old)
            .filter(move |(t, _)| {
                let q = g.id_to_node(t.quant);
                q.children().is_empty()
                    || seen.insert((q.clone().map_children(|c| g.find(c)), t.group, t.term))
            })
            .flat_map(move |(t, delta)| {
                let Symbolic::Forall(rid, _, caps) = g.id_to_node(t.quant) else {
                    unreachable!()
                };
                let term = &table.get(*rid).groups[t.group][t.term].term;
                let candidates = self.candidates(g, term, caps, &[], delta);
                let unique = if delta.is_some() {
                    Either::Left(candidates)
                } else {
                    Either::Right(distinct(g, candidates))
                };
                unique.map(move |id| (t, id))
            });
        plain.chain(batch.retries.iter().copied()).chain(anchored)
    }

    pub(super) fn wait(&mut self, c: Id, job: Job) {
        self.waiting.entry(c).or_default().insert(job);
    }

    pub(super) fn check_guard(
        &mut self,
        g: &Graph,
        job: Job,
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

    pub(in crate::verify) fn changed(&self, root: Id, changes: &mut TriggerChanges) {
        if self.waiting.contains_key(&root) || self.missing.contains_key(&Some(root)) {
            changes.roots.push(root);
        }
    }

    fn created(&mut self, g: &Graph, n: &Symbolic, retries: &mut Vec<Job>) {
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

    pub(in crate::verify) fn merging(
        &self,
        g: &Graph,
        keep: Id,
        gone: Id,
        changes: &mut TriggerChanges,
    ) {
        self.changed(keep, changes);
        self.changed(gone, changes);
        if self.buckets.is_empty() {
            return;
        }
        // Captures are already children of Forall. Its parent edge is the
        // subscription, just as for ordinary applications.
        for p in g[gone].parents() {
            let node = g.id_to_node(p);
            if let Symbolic::Forall(..) = node {
                changes.dirty.push(p)
            } else if application(node)
                && let Some(b) = self.buckets.get(&node.discriminant())
            {
                changes.dirty.push(p);
                if b.depth > 0 {
                    changes.ancestors.push((p, b.depth))
                }
            }
        }
        for n in &g[gone].nodes {
            if (application(n) || matches!(n, Symbolic::Lit(_)))
                && let Some(b) = self.buckets.get(&n.discriminant())
                && b.depth > 0
            {
                changes.ancestors.push((keep, b.depth))
            }
        }
    }
}

/// Walk from fixed leaves towards the trigger root, e.g. x → h(x) → f(h(x)).
/// The result is a superset of matching enode IDs. Use the operator bucket
/// instead if following the cheapest argument would read as many entries.
fn parents(
    g: &Graph,
    term: &PreparedTerm,
    caps: &[Id],
    bound: &[Option<Id>],
    mut limit: usize,
) -> Option<Vec<Id>> {
    use PreparedTerm::*;
    let (head, args) = match term {
        Bound(i) => return Some(vec![bound.get(*i).copied().flatten()?]),
        Capture(i) => return Some(vec![g.find(caps[*i])]),
        Lit(l) => return Some(g.lookup(Symbolic::Lit(l.clone())).into_iter().collect()),
        Wild => return None,
        App { head, args } => (head, args),
    };
    let mut best = None;
    for (pos, arg) in args.iter().enumerate() {
        if limit == 0 {
            return Some(Vec::new());
        }
        let Some(mut ids) = parents(g, arg, caps, bound, limit) else {
            continue;
        };
        for id in &mut ids {
            *id = g.find(*id);
        }
        let cost: usize = ids.iter().map(|&id| g[id].parents().len()).sum();
        if cost < limit {
            best = Some((pos, ids));
            limit = cost;
        }
    }
    let (pos, ids) = best?;
    let mut result = Vec::new();
    for id in ids {
        for p in g[id].parents() {
            if let Some((_, _, children)) = head.children_of(g.id_to_node(p))
                && children.len() == args.len()
                && g.find(children[pos]) == id
            {
                result.push(p);
            }
        }
    }
    result.sort_unstable();
    result.dedup();
    Some(result)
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
                let job = (
                    Trigger {
                        quant: x,
                        group: 0,
                        term: 0,
                    },
                    existing,
                );
                ForallIndex::with_batch(&mut g, &table, |g, index, _| {
                    assert!(!index.check_guard(g, job, |reads| reads.lookup(cmp(zero)).is_some()));
                    Vec::<()>::new()
                });
                let (keep, gone) = if keep_literal { (zero, k) } else { (k, zero) };
                g.union(keep, gone);
                assert_eq!(g.find(gone), keep);
                let retries = ForallIndex::with_batch(&mut g, &table, |g, _, batch| {
                    assert_eq!(g.lookup(cmp(zero)), Some(g.find(existing)));
                    batch.retries.clone()
                });
                assert_eq!(retries, [job]);
            }
        }
    }
}
