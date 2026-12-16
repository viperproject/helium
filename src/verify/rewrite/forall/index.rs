//! The scheduler records changed applications and invalidated trigger groups.
//! Matching always queries a rebuilt graph. Only the current batch owns deltas.
use super::{Graph, Matcher, PreparedTerm, PreparedTrigger, Sigma, TermHead};
use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::Data;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::verify::quant::RecipeTable;
use crate::vmir::{Literal, Type};
use egg::{Id, Language};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Group {
    pub(super) quant: Id,
    pub(super) group: usize,
}

type Ordered<K, V> = indexmap::IndexMap<K, V, rustc_hash::FxBuildHasher>;
type Delta = Ordered<Symbolic, Id>;

#[derive(Default)]
pub(super) struct Batch {
    // None searches the whole group. Some(i) restricts term i to its delta.
    pub(super) groups: Vec<(Group, Option<usize>)>,
    deltas: Ordered<Discriminant, Delta>,
}

#[derive(Debug, Clone, Default)]
struct Bucket {
    triggers: Vec<(Group, usize)>,
    truth: bool,
    depth: usize,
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

fn application(n: &Symbolic) -> bool {
    matches!(
        n,
        Symbolic::FuncApp(..) | Symbolic::Coll(..) | Symbolic::CollLit(..)
    )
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
        self.next < g.nodes().len()
            || !changes.dirty.is_empty()
            || !changes.became_true.is_empty()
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
        let mut batch = Batch::default();
        let first = self.next;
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
                for (group, ts) in table.get(*rid).groups.iter().enumerate() {
                    let key = Group { quant: id, group };
                    retries.push(key);
                    if new {
                        for (pos, t) in ts.iter().enumerate() {
                            self.nested(&t.term, 0);
                            if let PreparedTerm::App { head, .. } = &t.term {
                                let b = self.buckets.get_mut(&head.discriminant()).unwrap();
                                b.triggers.push((key, pos));
                                b.truth |= t.must_be_true;
                            }
                        }
                    }
                }
            } else if application(node)
                && self
                    .buckets
                    .get(&node.discriminant())
                    .is_some_and(|b| !b.triggers.is_empty())
            {
                let node = node.clone().map_children(|c| g.find(c));
                batch
                    .deltas
                    .entry(node.discriminant())
                    .or_default()
                    .insert(node, g.find(id));
            }
        }
        for mut node in changes.became_true {
            let class = g.lookup(&mut node).expect("merged application");
            batch
                .deltas
                .entry(node.discriminant())
                .or_default()
                .insert(node, class);
        }

        // A registration or a retry covers every delta for the group.
        // Key by the quantifier node, since captures can now be aliases.
        retries.sort_unstable();
        retries.dedup();
        let mut seen = HashMap::default();
        for (key, pos) in retries.into_iter().map(|k| (k, None)).chain(
            batch
                .deltas
                .keys()
                .flat_map(|op| self.buckets[op].triggers.iter().map(|&(k, p)| (k, Some(p)))),
        ) {
            let q = g.id_to_node(key.quant).clone().map_children(|c| g.find(c));
            let entry = seen.entry((q, key.group)).or_insert_with(HashSet::default);
            if !entry.contains(&None) && entry.insert(pos) {
                batch.groups.push((key, pos));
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
            } else if application(node)
                && let Some(b) = buckets.get(&node.discriminant())
            {
                self.dirty.push(p);
                if b.depth > 0 {
                    self.ancestors.push((p, b.depth))
                }
            }
        }
        for n in &g[side].nodes {
            if (application(n) || matches!(n, Symbolic::Lit(_)))
                && let Some(b) = buckets.get(&n.discriminant())
                && b.depth > 0
            {
                self.ancestors.push((side, b.depth))
            }
        }
    }
}

/// One join input for one group on a rebuilt graph. Each application belongs
/// to exactly one key (the arguments bound by earlier terms). The initial
/// types cover every substitution, including later choices of generic types.
pub(super) struct JoinIndex<'a> {
    types: &'a [Type],
    work: usize,
    threshold: usize,
    rows: Option<HashMap<Vec<Id>, Vec<(Id, &'a Symbolic)>>>,
}

impl<'a> JoinIndex<'a> {
    pub(super) fn new(types: &'a [Type]) -> Self {
        Self {
            types,
            work: 0,
            threshold: 0,
            rows: None,
        }
    }

    /// Index only direct arguments bound before this term. Their positions
    /// are identical for every probe, even when their values and types vary.
    fn lookup(
        &mut self,
        m: &Matcher<'a, '_>,
        head: &TermHead,
        args: &[PreparedTerm],
        s: &Sigma,
        class: Option<Id>,
        delta: Option<&'a Delta>,
    ) -> Option<&[(Id, &'a Symbolic)]> {
        let g = m.graph;
        let fixed = || {
            args.iter().enumerate().filter_map(|(pos, arg)| match arg {
                PreparedTerm::Bound(i) => s.vals[*i].map(|id| (pos, id)),
                _ => None,
            })
        };
        if self.rows.is_none() && self.work >= self.threshold && fixed().next().is_some() {
            let all = m.source(head, class, delta, self.types);
            // First price an operator by class count. Once we reach
            // that lower bound, compute and retain the full cost.
            let lower = all.cost(g, self.types, 0);
            if self.threshold <= lower {
                self.threshold = if self.work < lower {
                    lower
                } else {
                    all.cost(g, self.types, usize::MAX)
                };
            }
            if self.work >= self.threshold {
                let rows = self.rows.insert(HashMap::default());
                let mut initial = Sigma {
                    tys: self.types.to_vec(),
                    vals: vec![None; s.vals.len()],
                    ..Default::default()
                };
                all.visit(g, &mut initial, |c, n, empty| {
                    if let Some((_, _, children)) = head.children_of(n)
                        && children.len() == args.len()
                        && args
                            .iter()
                            .zip(children)
                            .all(|(a, &v)| m.accepts(a, v, empty))
                    {
                        let key = fixed().map(|(pos, _)| children[pos]).collect::<Vec<_>>();
                        rows.entry(key).or_default().push((c, n));
                    }
                });
            }
        }

        let rows = self.rows.as_ref()?;
        let key: Vec<_> = fixed().map(|(_, id)| id).collect();
        Some(rows.get(&key).map_or(&[], Vec::as_slice))
    }
}

/// The scan and its cost must agree even when the intersection is empty.
/// In particular, a changed true trigger examines the smaller input.
#[derive(Clone, Copy)]
enum Scan<'a, 'p> {
    Class(Id, &'a [Symbolic], Option<&'a Delta>),
    Changed(&'a Delta, Option<Id>),
    Operator(&'p TermHead),
    Key(&'p [(Id, &'a Symbolic)]),
}

impl<'a> Scan<'a, '_> {
    fn cost(self, g: &Graph, tys: &[Type], limit: usize) -> usize {
        match self {
            Self::Class(_, nodes, _) => nodes.len(),
            Self::Changed(d, _) => d.len(),
            Self::Operator(head) => head.scan_cost(g, tys, limit),
            Self::Key(rows) => rows.len(),
        }
    }

    fn visit(
        self,
        g: &'a Graph,
        s: &mut Sigma,
        mut visit: impl FnMut(Id, &'a Symbolic, &mut Sigma),
    ) -> usize {
        match self {
            Self::Class(c, nodes, delta) => {
                for n in nodes {
                    if delta.is_none_or(|d| d.contains_key(n)) {
                        visit(c, n, s);
                    }
                }
                nodes.len()
            }
            Self::Changed(delta, class) => {
                for (node, &c) in delta {
                    if class.is_none_or(|x| x == c) {
                        visit(c, node, s);
                    }
                }
                delta.len()
            }
            Self::Operator(head) => {
                let mut cost = 0;
                if let Some(classes) = g.classes_for_op(&head.discriminant()) {
                    for c in classes {
                        let nodes = head.in_class(g, c, &s.tys);
                        cost += nodes.len().max(1);
                        for n in nodes {
                            visit(c, n, s);
                        }
                    }
                }
                cost
            }
            Self::Key(rows) => {
                for &(c, n) in rows {
                    visit(c, n, s);
                }
                rows.len()
            }
        }
    }
}

impl<'a> Matcher<'a, '_> {
    fn source<'p>(
        &self,
        head: &'p TermHead,
        class: Option<Id>,
        delta: Option<&'a Delta>,
        tys: &[Type],
    ) -> Scan<'a, 'p> {
        if let Some(c) = class {
            let nodes = head.in_class(self.graph, c, tys);
            if delta.is_none_or(|d| nodes.len() < d.len()) {
                return Scan::Class(c, nodes, delta);
            }
        }
        match delta {
            Some(d) => Scan::Changed(d, class),
            None => Scan::Operator(head),
        }
    }

    pub(super) fn scan_size(
        &self,
        t: &PreparedTrigger,
        changed: bool,
        s: &mut Sigma,
        limit: usize,
    ) -> usize {
        let PreparedTerm::App { head, args } = &t.term else {
            unreachable!()
        };
        let tys = &s.tys;
        let class = if t.must_be_true {
            let Some(c) = self.truth else { return 0 };
            Some(c)
        } else {
            None
        };
        let delta = changed.then(|| &self.batch.deltas[&head.discriminant()]);
        let scan = self.source(head, class, delta, tys);
        if limit == usize::MAX && scan.cost(self.graph, tys, 0) == 0 {
            return 0;
        }
        // The first pass sets a budget using only constant-time bounds.
        // On the second, walk nested arguments only within that budget.
        let mut work = 0;
        let parents = self
            .parent_input(args, s, usize::MAX, &mut |cost| {
                if limit == usize::MAX || cost >= limit - work {
                    return false;
                }
                work += cost;
                true
            })
            .map_or(usize::MAX, |(_, _, cost)| cost.saturating_add(work));
        if limit == usize::MAX && matches!(scan, Scan::Operator(_)) {
            return parents;
        }
        let size = parents.min(scan.cost(self.graph, tys, limit.saturating_add(1).min(parents)));
        // A small root can expand a large class for each row. For a
        // competitive nested input, count those slices without enumerating
        // their product. A larger input is never scanned just to price it.
        if limit == usize::MAX
            || size > limit
            || !args.iter().any(|a| matches!(a, PreparedTerm::App { .. }))
        {
            return size;
        }
        let mut expanded = 0usize;
        self.query(&t.term, s, class, changed, None, |_, node, s| {
            let mut rows = 1usize;
            for (arg, &c) in args.iter().zip(node.children()) {
                if let PreparedTerm::App { head, .. } = arg {
                    rows = rows.saturating_mul(head.in_class(self.graph, c, &s.tys).len().max(1));
                }
            }
            expanded = expanded.saturating_add(rows);
        });
        size.max(expanded)
    }

    /// Visit each canonical application once, whether the source is a
    /// changed term, a result class, or all applications of the operator.
    pub(super) fn query(
        &self,
        term: &PreparedTerm,
        s: &mut Sigma,
        class: Option<Id>,
        changed: bool,
        mut index: Option<&mut JoinIndex<'a>>,
        mut visit: impl FnMut(Id, &Symbolic, &mut Sigma),
    ) {
        let PreparedTerm::App { head, args } = term else {
            unreachable!()
        };
        let g = self.graph;
        let delta = changed.then(|| &self.batch.deltas[&head.discriminant()]);
        let mut scan = self.source(head, class, delta, &s.tys);
        // A class with a single candidate already gives an exact probe.
        // For a wider class a ground argument can use the congruence table.
        if class.is_some() && scan.cost(g, &s.tys, 0) > 1 {
            match self.ground(head, args, s) {
                Ok(mut node) => {
                    if let Some(c) = g.lookup(&mut node)
                        && class.is_none_or(|id| c == id)
                        && delta.is_none_or(|d| d.contains_key(&node))
                    {
                        visit(c, &node, s);
                    }
                    return;
                }
                Err(Unresolved::Missing) => return,
                Err(Unresolved::Open) => {}
            }
        }
        if let Some(idx) = index.as_deref_mut()
            && idx.work > 0
            && let Some(rows) = idx.lookup(self, head, args, s, class, delta)
        {
            if rows.is_empty() {
                return;
            }
            scan = Scan::Key(rows);
        }
        let cheaper = |cost: usize| cost < scan.cost(g, &s.tys, cost + 1);
        let mut work = 0;
        if cheaper(1)
            && let Some(ids) = self.parents(term, s, usize::MAX, &mut |cost| {
                let take = cheaper(cost);
                if take {
                    work += cost;
                }
                take
            })
        {
            // Parent lists still contain original IDs after rebuild.
            let mut seen = HashSet::default();
            for id in ids {
                let c = g.find(id);
                if class.is_some_and(|x| x != c) {
                    continue;
                }
                let node = g.id_to_node(id).clone().map_children(|x| g.find(x));
                if delta.is_none_or(|d| d.contains_key(&node)) && !seen.contains(&node) {
                    visit(c, &node, s);
                    seen.insert(node);
                }
            }
        } else {
            work += scan.visit(g, s, visit);
        }
        if let Some(idx) = index {
            idx.work += work;
        }
    }
}

impl TermHead {
    /// Visiting each result class costs at least one probe. Only count
    /// additional matching applications until the alternative is cheaper.
    fn scan_cost(&self, g: &Graph, tys: &[Type], limit: usize) -> usize {
        let Some(classes) = g.classes_for_op(&self.discriminant()) else {
            return 0;
        };
        let mut cost = classes.len();
        for c in classes {
            if cost >= limit {
                break;
            }
            cost += self.in_class(g, c, tys).len().saturating_sub(1);
        }
        cost
    }

    /// Symbolic orders applications by operator before type arguments.
    /// Even with open types we can exclude all other operators.
    fn in_class<'a>(&self, g: &'a Graph, c: Id, tys: &[Type]) -> &'a [Symbolic] {
        let nodes = g[c].nodes.as_slice();
        if !g.clean {
            return nodes;
        }
        if let [n] = nodes {
            return &nodes[..usize::from(n.discriminant() == self.discriminant())];
        }
        let op = self.discriminant();
        let types = if let Self::Coll(types, _) = self {
            let types: Vec<_> = types.iter().map(|t| t.subst_generics(tys)).collect();
            types.iter().all(super::is_ground).then_some(types)
        } else {
            None
        };
        let compare = |n: &Symbolic| match (n, self) {
            (Symbolic::FuncApp(id, ..), Self::Func { func, .. }) => id.cmp(func),
            (Symbolic::CollLit(k, ..), Self::CollLit(kind, _)) => k.cmp(kind),
            (Symbolic::Coll(actual, a, _), Self::Coll(_, b)) => a.cmp(b).then_with(|| {
                types
                    .as_ref()
                    .map_or(std::cmp::Ordering::Equal, |ts| actual.as_ref().cmp(ts))
            }),
            _ => n.discriminant().cmp(&op),
        };
        let rest = &nodes[nodes.partition_point(|n| compare(n).is_lt())..];
        &rest[..rest.partition_point(|n| compare(n).is_eq())]
    }
}

enum Unresolved {
    Open,
    Missing,
}

impl Matcher<'_, '_> {
    /// A ground argument has exactly one class on a rebuilt graph. Looking
    /// up domain(m) directly avoids walking every other use of m per update.
    fn resolve(&self, term: &PreparedTerm, s: &Sigma) -> Result<Id, Unresolved> {
        use PreparedTerm::*;
        use Unresolved::*;
        match term {
            Bound(i) => s.vals[*i].ok_or(Open),
            Capture(_) | Lit(_) => self.fixed_class(term).ok_or(Missing),
            Wild => Err(Open),
            App { head, args } => self
                .graph
                .lookup(self.ground(head, args, s)?)
                .ok_or(Missing),
        }
    }

    fn ground(
        &self,
        head: &TermHead,
        args: &[PreparedTerm],
        s: &Sigma,
    ) -> Result<Symbolic, Unresolved> {
        let children = args
            .iter()
            .map(|arg| self.resolve(arg, s))
            .collect::<Result<Box<[_]>, _>>()?;
        let ground = |ty: &Type| {
            let ty = ty.subst_generics(&s.tys);
            super::is_ground(&ty).then_some(ty).ok_or(Unresolved::Open)
        };
        let types = |ts: &[Type]| ts.iter().map(ground).collect::<Result<_, _>>();
        Ok(match head {
            TermHead::Func { func, type_args } => {
                Symbolic::FuncApp(*func, types(type_args)?, children)
            }
            TermHead::Coll(ts, op) => Symbolic::Coll(types(ts)?, *op, children),
            TermHead::CollLit(k, ty) => Symbolic::CollLit(*k, Box::new(ground(ty)?), children[0]),
        })
    }

    /// Pick the shortest parent list before walking it. Planning can
    /// stop here, including for a fixed leaf beneath several applications.
    fn parent_input(
        &self,
        args: &[PreparedTerm],
        s: &Sigma,
        mut limit: usize,
        cheaper: &mut impl FnMut(usize) -> bool,
    ) -> Option<(usize, Vec<Id>, usize)> {
        let g = self.graph;
        let mut best = None;
        for (pos, arg) in args.iter().enumerate() {
            if limit == 0 {
                break;
            }
            let mut ids = match self.resolve(arg, s) {
                Ok(id) => vec![id],
                Err(Unresolved::Missing) => return Some((pos, Vec::new(), 0)),
                Err(Unresolved::Open) => {
                    let Some(ids) = self.parents(arg, s, limit, cheaper) else {
                        continue;
                    };
                    ids
                }
            };
            for id in &mut ids {
                *id = g.find(*id);
            }
            // Distinct nested applications can now denote the same class.
            ids.sort_unstable();
            ids.dedup();
            let cost: usize = ids.iter().map(|&id| g[id].parents().len()).sum();
            if cost < limit {
                best = Some((pos, ids, cost));
                limit = cost;
            }
        }
        best
    }

    /// Walk from fixed leaves towards the trigger root, e.g. x → h(x) → f(h(x)).
    /// The result is a superset of matching enode IDs. Use the operator bucket
    /// instead if following the cheapest argument would read as many entries.
    fn parents(
        &self,
        term: &PreparedTerm,
        s: &Sigma,
        limit: usize,
        cheaper: &mut impl FnMut(usize) -> bool,
    ) -> Option<Vec<Id>> {
        let g = self.graph;
        let PreparedTerm::App { head, args } = term else {
            return None;
        };
        let (pos, ids, cost) = self.parent_input(args, s, limit, cheaper)?;
        if !cheaper(cost) {
            return None;
        }
        let mut result = Vec::new();
        for id in ids {
            for p in g[id].parents() {
                if let Some((_, _, children)) = head.children_of(g.id_to_node(p))
                    && children.len() == args.len()
                    && g.find(children[pos]) == id
                    && args
                        .iter()
                        .zip(children)
                        .all(|(a, &c)| self.accepts(a, g.find(c), s))
                {
                    result.push(p);
                }
            }
        }
        Some(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vmir::{BinOp, Literal};

    #[test]
    fn repeated_probes_share_a_scan_across_different_type_bindings() {
        use crate::vmir::SetOp;
        let mut g = Graph::default();
        let [absent, ints, bools, x, y] = [0, 1, 2, 3, 4].map(|i| g.add(Symbolic::Fresh(i)));
        let truth = g.add(Symbolic::Lit(Literal::Bool(true)));
        for (ty, set, elem) in [(Type::Int, ints, x), (Type::Bool, bools, y)] {
            let n = g.add(Symbolic::Coll(
                Box::new([ty]),
                SetOp::Contains.into(),
                Box::new([set, elem]),
            ));
            g.union(truth, n);
        }
        g.rebuild();
        let m = Matcher {
            graph: &g,
            batch: &Batch::default(),
            caps: &[],
            truth: Some(g.find(truth)),
        };
        let types = [Type::Generic(0)];
        let term = PreparedTerm::App {
            head: TermHead::Coll(Box::new(types.clone()), SetOp::Contains.into()),
            args: vec![PreparedTerm::Bound(0), PreparedTerm::Bound(1)],
        };
        let mut index = JoinIndex::new(&types);
        // Repeated misses at Int must not narrow the index to Int.
        for (set, ty, expected) in std::iter::repeat_n(
            (absent, Type::Int, None),
            g[truth].nodes.len() + 1,
        )
        .chain([(bools, Type::Bool, Some(y))])
        {
            let mut s = Sigma {
                vals: vec![Some(set), None],
                tys: vec![ty],
                ..Default::default()
            };
            let mut hits = Vec::new();
            m.query(
                &term,
                &mut s,
                m.truth,
                false,
                Some(&mut index),
                |_, n, s| m.app(&term, n, s, &mut |s| hits.push(s.vals[1].unwrap())),
            );
            assert_eq!(hits, expected.as_slice());
        }
        assert!(index.rows.is_some());
    }

    #[test]
    fn empty_intersection_charges_the_smaller_input() {
        let mut g = Graph::default();
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
        let x = g.add(Symbolic::Fresh(0));
        g.rebuild();
        let mut delta = Delta::default();
        delta.insert(Symbolic::Fresh(0), x);
        for scan in [
            Scan::Changed(&delta, Some(t)),
            Scan::Class(t, &g[t].nodes, Some(&delta)),
        ] {
            let cost = scan.visit(&g, &mut Sigma::default(), |_, _, _| {
                panic!("empty intersection")
            });
            assert_eq!(cost, 1);
        }
    }

    #[test]
    fn open_map_domain_skips_other_operators_but_keeps_both_value_types() {
        use crate::vmir::MapOp;
        let mut g = Graph::default();
        let set = g.add(Symbolic::Fresh(0));
        for (i, op, v) in [
            (1, MapOp::Domain, Type::Int),
            (1, MapOp::Range, Type::Int),
            (2, MapOp::Domain, Type::Bool),
        ] {
            let map = g.add(Symbolic::Fresh(i));
            let n = g.add(Symbolic::Coll(
                Box::new([Type::Int, v]),
                op.into(),
                Box::new([map]),
            ));
            g.union(set, n);
        }
        g.rebuild();
        let head = TermHead::Coll(
            Box::new([Type::Int, Type::Generic(0)]),
            MapOp::Domain.into(),
        );
        let domains = head.in_class(&g, set, &[Type::Generic(0)]);
        assert_eq!(domains.len(), 2);
        assert!(domains.iter().all(|node| head.children_of(node).is_some()));
        assert_eq!(head.in_class(&g, set, &[Type::Bool]).len(), 1);
    }

    #[test]
    fn singleton_search_skips_other_heads_in_a_mixed_class() {
        use crate::vmir::CollKind;
        let mut g = Graph::default();
        let s = g.add(Symbolic::Fresh(0));
        let x = g.add(Symbolic::Fresh(1));
        let seq = g.add(Symbolic::CollLit(CollKind::Seq, Box::new(Type::Int), x));
        g.union(s, seq);
        g.rebuild();
        let set = TermHead::CollLit(CollKind::Set, Type::Generic(0));
        assert!(set.in_class(&g, s, &[Type::Generic(0)]).is_empty());
        let unit = g.add(Symbolic::CollLit(CollKind::Set, Box::new(Type::Int), x));
        g.union(s, unit);
        g.rebuild();
        assert_eq!(set.in_class(&g, s, &[Type::Int]).len(), 1);
    }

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
                ForallIndex::with_batch(&mut g, &table, |g, index, _| {
                    assert!(!index.check_guard(g, job, |reads| reads.lookup(cmp(zero)).is_some()));
                    Vec::<()>::new()
                });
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
