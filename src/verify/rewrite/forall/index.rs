//! Incremental matching joins trigger positions to application IDs by operator.
//! New applications visit existing triggers. A new or changed quantifier
//! visits candidates for one anchor per group and subscribes to truth changes.
use super::{Graph, PreparedTerm};
use crate::dhash::{HashMap, HashSet};
use crate::verify::lang::{Discriminant, Symbolic};
use crate::verify::quant::RecipeTable;
use egg::{Id, Language};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Trigger {
    pub(super) quant: Id,
    pub(super) group: usize,
    pub(super) term: usize,
}
pub(super) type Job = (Trigger, Id);
pub(super) struct Batch<'a> {
    applications: Vec<Id>,
    retries: Vec<Job>,
    triggers: Vec<(Trigger, &'a PreparedTerm, &'a [Id])>,
    first: usize,
}

#[derive(Debug, Clone, Default)]
struct Bucket {
    nodes: Vec<Id>,
    triggers: Vec<Trigger>,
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

impl ForallIndex {
    pub(super) fn nodes(&self, op: &Discriminant) -> &[Id] {
        self.buckets.get(op).map_or(&[], |b| &b.nodes)
    }

    /// Use the same search for new quantifiers and the remaining terms of a
    /// multi-pattern. At registration only captures and literals are fixed.
    pub(super) fn candidates<'a>(
        &'a self,
        g: &Graph,
        term: &PreparedTerm,
        caps: &[Id],
        bound: &[Option<Id>],
    ) -> impl Iterator<Item = Id> + use<'a> {
        let PreparedTerm::App { head, .. } = term else {
            unreachable!("trigger roots are applications")
        };
        let bucket = self.nodes(&head.discriminant());
        match parents(g, term, caps, bound, bucket.len()) {
            Some(ids) => itertools::Either::Left(ids.into_iter()),
            None => itertools::Either::Right(bucket.iter().copied()),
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

    pub(super) fn drain<'a>(
        &mut self,
        g: &'a Graph,
        table: &'a RecipeTable,
        mut changes: TriggerChanges,
    ) -> Batch<'a> {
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
                            self.buckets
                                .entry(head.discriminant())
                                .or_default()
                                .triggers
                                .push(trigger)
                        }
                        // Every true-trigger must observe future transitions to true.
                        if term == anchor || t.must_be_true {
                            triggers.push((trigger, &t.term, caps.as_ref()));
                        }
                    }
                }
            } else if application(node) {
                let bucket = self.buckets.entry(node.discriminant()).or_default();
                if new {
                    bucket.nodes.push(id)
                }
                applications.push(id);
            }
        }
        // Multiple blocked classes may wake the same pair.
        retries.sort_unstable();
        retries.dedup();
        Batch {
            applications,
            triggers,
            retries,
            first,
        }
    }

    pub(super) fn pairs<'a>(
        &'a self,
        g: &'a Graph,
        batch: Batch<'a>,
    ) -> impl Iterator<Item = Job> + 'a {
        let Batch {
            applications,
            retries,
            triggers,
            first,
        } = batch;
        let buckets = &self.buckets;
        // Pair new terms with old triggers and new triggers with all terms.
        // Stream the product so its size never determines the queue size.
        distinct(g, applications.into_iter())
            .flat_map(move |id| {
                let b = &buckets[&g.id_to_node(id).discriminant()];
                b.triggers
                    .iter()
                    .take_while(move |t| usize::from(t.quant) < first)
                    .map(move |&t| (t, id))
            })
            .chain(retries)
            .chain(triggers.into_iter().flat_map(move |(t, term, caps)| {
                distinct(g, self.candidates(g, term, caps, &[])).map(move |n| (t, n))
            }))
    }

    pub(super) fn wait(&mut self, c: Id, job: Job) {
        self.waiting.entry(c).or_default().insert(job);
    }

    pub(super) fn missing(&mut self, child: Option<Id>, op: Discriminant, job: Job) {
        self.missing
            .entry(child)
            .or_default()
            .entry(op)
            .or_default()
            .insert(job);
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
