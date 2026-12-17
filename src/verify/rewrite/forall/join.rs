//! Each application contributes a relation (arguments, result). Lowering
//! f(h(x), y) gives h(x, d) and f(d, y, r). Either can supply d.
use super::index::{Batch, Delta, Ordered};
use super::{Graph, PreparedTerm, PreparedTrigger, TermHead, match_types};
use crate::dhash::HashSet;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::vmir::{self, Type, Val};
use egg::{Id, Language};

type Slots = Vec<Option<Id>>;
type Key = (Vec<(usize, Slots)>, Vec<Type>);
type Rows = Vec<(Vec<Id>, Vec<Type>)>;
type Emit<'a> = dyn FnMut(&Slots, &[Type]) + 'a;

struct Relation<'a> {
    head: &'a TermHead,
    args: &'a [usize],
    result: usize,
    delta: Option<&'a Delta>,
    cache: Ordered<Key, Rows>,
}

/// The scheduler and the matcher use the same result slots. Only the
/// shape is shared across searches. Bindings, join order and caches are local.
#[derive(Default)]
pub(in crate::verify) struct TriggerPlan {
    slots: usize,
    inputs: Vec<(usize, Val)>,
    apps: Vec<(TermHead, Vec<usize>, usize)>,
    // Root operator, result slot, and whether the result must be true.
    pub(super) roots: Vec<(Discriminant, usize, bool)>,
    // Nested operator, distance to its root, parent operator and argument.
    pub(super) nested: Vec<(Discriminant, usize, Discriminant, usize)>,
}

impl TriggerPlan {
    pub(in crate::verify) fn new(group: &[PreparedTrigger], bound: usize) -> Self {
        let mut plan = Self {
            slots: bound,
            ..Self::default()
        };
        for t in group {
            let root = plan.lower(&t.term, 0);
            if let PreparedTerm::App { head, .. } = &t.term {
                plan.roots.push((head.discriminant(), root, t.must_be_true));
            }
            if t.must_be_true {
                plan.inputs.push((root, vmir::TRUE));
            }
        }
        plan
    }

    fn lower(&mut self, term: &PreparedTerm, depth: usize) -> usize {
        use PreparedTerm::*;
        let slot = self.slots;
        match term {
            Bound(i) => return *i,
            Capture(i) => self.inputs.push((slot, Val::Temp(*i))),
            Lit(l) => self.inputs.push((slot, Val::Literal(l.clone()))),
            Wild | App { .. } => {}
        }
        self.slots += 1;
        if let App { head, args } = term {
            let mut inputs = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                inputs.push(self.lower(arg, depth + 1));
                let child = match arg {
                    App { head, .. } => head.discriminant(),
                    Lit(l) => Discriminant::Lit(l.clone()),
                    _ => continue,
                };
                self.nested.push((child, depth + 1, head.discriminant(), i));
            }
            self.apps.push((head.clone(), inputs, slot));
        }
        slot
    }
}

pub(super) fn search(
    g: &Graph,
    group: &TriggerPlan,
    caps: &[Id],
    (batch, changed): (&Batch, Option<usize>),
    mut slots: Slots,
    types: &[Type],
    mut emit: impl FnMut(&Slots, &[Type]),
) {
    slots.resize(group.slots, None);
    for (slot, input) in &group.inputs {
        slots[*slot] = match input {
            Val::Temp(i) => Some(caps[*i]),
            Val::Literal(lit) => g.lookup(Symbolic::Lit(lit.clone())),
        };
        if slots[*slot].is_none() {
            return;
        }
    }
    let mut plan: Vec<_> = group
        .apps
        .iter()
        .map(|(head, args, result)| Relation {
            head,
            args,
            result: *result,
            cache: Ordered::default(),
            delta: (Some(*result) == changed).then(|| &batch.deltas[&head.discriminant()]),
        })
        .collect();
    join(g, &mut plan, &slots, types, false, &mut emit)
}

enum Source<'a> {
    Cached(usize),
    Exact(Symbolic),
    Class(Id, &'a [Symbolic]),
    Parents(Id),
    Delta(&'a Delta),
    Operator,
}

impl<'a> Relation<'a> {
    fn columns(&self) -> impl Iterator<Item = usize> + '_ {
        self.args.iter().copied().chain([self.result])
    }

    // Each result slot identifies one application. The remaining join only
    // observes its own columns, regardless of how earlier rows bound them.
    fn key(plan: &[Self], slots: &Slots, types: &[Type]) -> Key {
        let mut inputs: Vec<_> = plan
            .iter()
            .map(|r| (r.result, r.columns().map(|i| slots[i]).collect()))
            .collect();
        inputs.sort_unstable_by_key(|x| x.0);
        (inputs, types.to_vec())
    }

    fn ground(&self, slots: &Slots, tys: &[Type]) -> Option<Symbolic> {
        let children: Box<[Id]> = self.args.iter().map(|&i| slots[i]).collect::<Option<_>>()?;
        let types = self.head.ground_types(tys)?;
        Some(match self.head {
            TermHead::Func { func, .. } => Symbolic::FuncApp(*func, types, children),
            TermHead::Coll(_, op) => Symbolic::Coll(types, *op, children),
            TermHead::CollLit(k, _) => {
                Symbolic::CollLit(*k, Box::new(types.into_vec().pop()?), children[0])
            }
        })
    }

    /// Choose a candidate set under the current bindings. A result class
    /// and each argument independently give an upper bound on the scan.
    fn cursor(&self, g: &'a Graph, slots: &Slots, types: &[Type]) -> Option<(usize, Source<'a>)> {
        use Source::*;
        let mut best = self
            .delta
            .map_or((usize::MAX, Operator), |d| (d.len(), Delta(d)));
        if let Some(c) = slots[self.result] {
            let nodes = self.head.class_filter(g, types)(c);
            if nodes.len() < best.0 {
                best = (nodes.len(), Class(c, nodes));
            }
        }
        if best.0 <= 1 {
            return (best.0 > 0).then_some(best);
        }
        if let Some(n) = self.ground(slots, types) {
            return Some((1, Exact(n)));
        }
        for id in self.args.iter().filter_map(|&i| slots[i]) {
            let len = g[id].parents().len();
            if len < best.0 {
                best = (len, Parents(id));
            }
        }
        (best.0 > 0).then_some(best)
    }

    /// Check bound inputs first. Count operator rows only while that
    /// bucket could beat the cheapest known probe.
    fn select(
        plan: &[Self],
        g: &'a Graph,
        slots: &Slots,
        types: &[Type],
        repeated: bool,
    ) -> Option<(usize, usize, Source<'a>, Option<Key>)> {
        let mut best = (0, usize::MAX, Source::Operator);
        for (i, r) in plan.iter().enumerate() {
            let (cost, source) = r.cursor(g, slots, types)?;
            if cost < best.1 {
                best = (i, cost, source)
            }
        }
        if best.1 <= 1 {
            return Some((best.0, best.1, best.2, None));
        }
        let key = repeated.then(|| Self::key(plan, slots, types));
        if let Some(k) = &key {
            for (i, r) in plan.iter().enumerate() {
                if let Some((j, _, rows)) = r.cache.get_full(k) {
                    let cached = Source::Cached(j);
                    return (!rows.is_empty()).then_some((i, rows.len(), cached, None));
                }
            }
        }
        for (i, r) in plan.iter().enumerate() {
            if slots[r.result].is_some() || r.delta.is_some() {
                continue;
            }
            let classes = g.classes_for_op(&r.head.discriminant())?;
            let mut cost = classes.len();
            if cost == 0 {
                return None;
            }
            let mut filter = r.head.class_filter(g, types);
            for c in classes {
                if cost >= best.1 {
                    break;
                }
                cost += filter(c).len().saturating_sub(1);
            }
            if cost < best.1 {
                best = (i, cost, Source::Operator);
            }
        }
        Some((best.0, best.1, best.2, key.filter(|_| best.1 > 1)))
    }

    fn scan(
        &self,
        source: Source<'_>,
        g: &Graph,
        slots: &Slots,
        types: &[Type],
        emit: &mut Emit<'_>,
    ) {
        let delta = self.delta.filter(|_| !matches!(source, Source::Delta(_)));
        let mut row = Vec::with_capacity(slots.len());
        let mut visit = |c: Id, n: &Symbolic| {
            if slots[self.result].is_some_and(|id| id != c)
                || delta.is_some_and(|d| !d.contains_key(n))
            {
                return;
            }
            let ids = n.children();
            if self.args.len() != ids.len() {
                return;
            }
            row.clone_from(slots);
            for (&i, &id) in self.args.iter().zip(ids) {
                if *row[i].get_or_insert(id) != id {
                    return;
                }
            }
            row[self.result] = Some(c);
            if let Some(tys) = match_types(self.head.types(), n.type_args(), types) {
                emit(&row, &tys);
            }
        };
        match source {
            Source::Cached(k) => {
                row.clone_from(slots);
                for (ids, ts) in &self.cache[k] {
                    for (i, &id) in self.columns().zip(ids) {
                        row[i] = Some(id)
                    }
                    emit(&row, ts)
                }
            }
            Source::Exact(mut n) => {
                if let Some(c) = g.lookup(&mut n) {
                    visit(c, &n)
                }
            }
            Source::Delta(d) => d.iter().for_each(|(n, &c)| visit(c, n)),
            Source::Class(c, ns) => ns.iter().for_each(|n| visit(c, n)),
            Source::Operator => {
                if let Some(classes) = g.classes_for_op(&self.head.discriminant()) {
                    let mut filter = self.head.class_filter(g, types);
                    for c in classes {
                        for n in filter(c) {
                            visit(c, n)
                        }
                    }
                }
            }
            Source::Parents(id) => {
                // Parent lists retain raw enode IDs after congruence merges.
                let mut seen = HashSet::default();
                for p in g[id].parents() {
                    let n = g.id_to_node(p);
                    if n.discriminant() != self.head.discriminant() {
                        continue;
                    }
                    let n = n.clone().map_children(|x| g.find(x));
                    if !seen.contains(&n) {
                        visit(g.find(p), &n);
                        seen.insert(n);
                    }
                }
            }
        }
    }
}

fn join(
    g: &Graph,
    plan: &mut [Relation],
    slots: &Slots,
    types: &[Type],
    repeated: bool,
    emit: &mut Emit<'_>,
) {
    if plan.is_empty() {
        return emit(slots, types);
    }
    let Some((next, cost, source, key)) = Relation::select(plan, g, slots, types, repeated) else {
        return;
    };
    plan.swap(0, next);
    let (r, rest) = plan.split_first_mut().unwrap();
    if let Some(key) = key {
        // Retain only rows that extend to a match. A failed join then costs
        // one lookup on replay, and successful products stay factored.
        let mut rows = Rows::new();
        r.scan(source, g, slots, types, &mut |s, ts| {
            let mut matched = false;
            join(g, rest, s, ts, true, &mut |out, t| {
                matched = true;
                emit(out, t)
            });
            if matched {
                rows.push((r.columns().map(|i| s[i].unwrap()).collect(), ts.to_vec()));
            }
        });
        r.cache.insert(key, rows);
    } else {
        r.scan(source, g, slots, types, &mut |s, ts| {
            join(g, rest, s, ts, repeated || cost > 1, emit)
        })
    }
}

impl TermHead {
    fn ground_types(&self, tys: &[Type]) -> Option<Box<[Type]>> {
        let mut ground = true;
        for t in self.types() {
            t.for_each_generic(&mut |i| ground &= tys[i].is_ground());
        }
        ground.then(|| self.types().iter().map(|t| t.subst_generics(tys)).collect())
    }

    /// Nodes in each rebuilt class are sorted by operator, then type arguments.
    /// Reuse the bounds across the scan. Open heads filter by operator alone.
    pub(super) fn class_filter<'g>(
        &self,
        g: &'g Graph,
        tys: &[Type],
    ) -> impl FnMut(Id) -> &'g [Symbolic] {
        debug_assert!(g.clean);
        let op = self.discriminant();
        let mut subst = None;
        let mut compare = move |n: &Symbolic| {
            n.discriminant().cmp(&op).then_with(|| {
                let pat = if tys.is_empty() {
                    Some(self.types())
                } else {
                    subst
                        .get_or_insert_with(|| self.ground_types(tys))
                        .as_deref()
                };
                pat.map_or(std::cmp::Ordering::Equal, |ts| n.type_args().cmp(ts))
            })
        };
        move |id| {
            let nodes = &g[id].nodes;
            let rest = &nodes[nodes.partition_point(|n| compare(n).is_lt())..];
            &rest[..rest.partition_point(|n| compare(n).is_eq())]
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::lang::FuncId;
    use PreparedTerm::{App, Bound};

    fn func(i: usize) -> TermHead {
        TermHead::Func {
            func: FuncId(i),
            type_args: Box::new([]),
        }
    }

    fn relation<'a>(head: &'a TermHead, args: &'a [usize], result: usize) -> Relation<'a> {
        Relation {
            head,
            args,
            result,
            delta: None,
            cache: Ordered::default(),
        }
    }

    #[test]
    fn shared_domains_reuse_failed_membership_lookups() {
        // domain(m) = d for several maps. All membership facts concern other sets.
        let mut g = Graph::default();
        let d = g.add(Symbolic::Fresh(0));
        for i in 1..=4 {
            let m = g.add(Symbolic::Fresh(i));
            let domain = g.add(Symbolic::FuncApp(FuncId(0), Box::new([]), Box::new([m])));
            g.union(d, domain);
            g.add(Symbolic::FuncApp(FuncId(1), Box::new([]), Box::new([m, m])));
            g.add(Symbolic::FuncApp(FuncId(2), Box::new([]), Box::new([d, m])));
        }
        g.rebuild();
        let [domain, contains] = [0, 1].map(func);
        let mut plan = [relation(&domain, &[0], 1), relation(&contains, &[1, 2], 3)];
        let mut slots = vec![None; 4];
        join(&g, &mut plan, &slots, &[], false, &mut |_, _| {
            panic!("unrelated set")
        });
        slots[1] = Some(g.find(d));
        let lookup = plan.iter().find(|r| r.result == 3).unwrap();
        assert_eq!(lookup.cache.len(), 1);
        assert!(lookup.cache[&Relation::key(std::slice::from_ref(lookup), &slots, &[])].is_empty());
    }

    #[test]
    fn converging_siblings_replay_only_rows_that_complete_the_join() {
        // f(g(x), h(y)) with all g(x) equal to d. Only the last h(y) matches.
        let mut g = Graph::default();
        let d = g.add(Symbolic::Fresh(0));
        let app = |i, args: Vec<Id>| Symbolic::FuncApp(FuncId(i), Box::new([]), args.into());
        let mut last = d;
        for i in 1..=4 {
            let x = g.add(Symbolic::Fresh(i));
            let gx = g.add(app(0, vec![x]));
            g.union(d, gx);
            last = g.add(app(1, vec![x]));
            g.add(app(2, vec![x, d]));
        }
        g.add(app(2, vec![d, last]));
        g.rebuild();
        let [left, right, outer] = [0, 1, 2].map(func);
        let mut plan = [
            relation(&left, &[0], 2),
            relation(&right, &[1], 3),
            relation(&outer, &[2, 3], 4),
        ];
        let mut found = Vec::new();
        join(&g, &mut plan, &vec![None; 5], &[], false, &mut |s, _| {
            assert_eq!(s[3], Some(last));
            found.push(s[0].unwrap());
        });
        found.sort();
        found.dedup();
        assert_eq!(found.len(), 4);
        let right = plan.iter().find(|r| r.result == 3).unwrap();
        assert_eq!(right.cache.values().map(Vec::len).sum::<usize>(), 1);
    }

    #[test]
    fn private_columns_expand_only_with_their_own_type_binding() {
        let mut g = Graph::default();
        let [x, a, b] = [0, 1, 2].map(|i| g.add(Symbolic::Fresh(i)));
        for (ty, y) in [(Type::Int, a), (Type::Bool, b)] {
            g.add(Symbolic::FuncApp(
                FuncId(0),
                Box::new([ty.clone()]),
                Box::new([x, y]),
            ));
            g.add(Symbolic::FuncApp(FuncId(1), Box::new([ty]), Box::new([x])));
        }
        g.rebuild();
        let term = |i, args| {
            PreparedTrigger::any(App {
                head: TermHead::Func {
                    func: FuncId(i),
                    type_args: Box::new([Type::Generic(0)]),
                },
                args,
            })
        };
        let group = [term(0, vec![Bound(0), Bound(1)]), term(1, vec![Bound(0)])];
        let mut hits = Vec::new();
        search(
            &g,
            &TriggerPlan::new(&group, 2),
            &[],
            (&Batch::default(), None),
            vec![None; 2],
            &[Type::Generic(0)],
            |s, t| hits.push((s[1].unwrap(), t[0].clone())),
        );
        hits.sort();
        assert_eq!(hits, [(a, Type::Int), (b, Type::Bool)]);
    }

    #[test]
    fn empty_intersection_uses_the_smaller_input() {
        let mut g = Graph::default();
        let t = g.add(Symbolic::Lit(vmir::Literal::Bool(true)));
        let mut delta = Delta::default();
        let mut facts = Vec::new();
        for i in 0..4 {
            let x = g.add(Symbolic::Fresh(i));
            let n = Symbolic::FuncApp(FuncId(0), Box::new([]), Box::new([x]));
            let c = g.add(n.clone());
            if i < 2 {
                delta.insert(n, c);
            } else {
                facts.push(c);
            }
        }
        let head = func(0);
        for c in facts {
            g.union(t, c);
            g.rebuild();
            let slots = vec![None, Some(g.find(t))];
            let rel = Relation {
                delta: Some(&delta),
                ..relation(&head, &[0], 1)
            };
            let (cost, source) = rel.cursor(&g, &slots, &[]).unwrap();
            assert_eq!(cost, 1);
            rel.scan(source, &g, &slots, &[], &mut |_, _| panic!("disjoint"));
            delta.pop();
        }
    }

    #[test]
    fn bound_inputs_use_congruence_before_expanding_a_join() {
        let mut g = Graph::default();
        let x = g.add(Symbolic::Fresh(0));
        let mut y = None;
        for i in 1..100 {
            let z = g.add(Symbolic::Fresh(i));
            y = Some(g.add(Symbolic::FuncApp(FuncId(0), Box::new([]), Box::new([x, z]))));
            g.add(Symbolic::FuncApp(FuncId(1), Box::new([]), Box::new([x, z])));
        }
        g.rebuild();
        let last = g.lookup(Symbolic::Fresh(99)).unwrap();
        let slots = vec![Some(x), Some(last), None, None, None];
        let [f, g1] = [0, 1].map(func);
        let plan = [relation(&g1, &[0, 2], 3), relation(&f, &[0, 1], 4)];
        let (next, cost, source, _) = Relation::select(&plan, &g, &slots, &[], false).unwrap();
        assert_eq!((next, cost), (1, 1));
        let Source::Exact(node) = source else {
            panic!("expected exact lookup")
        };
        assert_eq!(g.lookup(node), y);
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
        let domains = head.class_filter(&g, &[Type::Generic(0)])(set);
        assert_eq!(domains.len(), 2);
        assert!(
            domains
                .iter()
                .all(|node| node.discriminant() == head.discriminant())
        );
        assert_eq!(head.class_filter(&g, &[Type::Bool])(set).len(), 1);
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
        assert!(set.class_filter(&g, &[Type::Generic(0)])(s).is_empty());
        let unit = g.add(Symbolic::CollLit(CollKind::Set, Box::new(Type::Int), x));
        g.union(s, unit);
        g.rebuild();
        assert_eq!(set.class_filter(&g, &[Type::Int])(s).len(), 1);
    }
}
