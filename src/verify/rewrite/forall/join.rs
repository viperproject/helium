//! Each application contributes a relation (arguments, result). Lowering
//! f(h(x), y) gives h(x, d) and f(d, y, r). Either can supply d.
use super::index::{Batch, Delta, Ordered};
use super::{Graph, PreparedTerm, PreparedTrigger, TermHead, is_ground, match_types};
use crate::dhash::HashSet;
use crate::verify::lang::Symbolic;
use crate::vmir::{Literal, Type};
use egg::{Id, Language};

type Slots = Vec<Option<Id>>;
type Key = (Vec<(usize, Slots)>, Vec<Type>);
type Rows = Vec<(Vec<Id>, Vec<Type>)>;
type Emit<'a> = dyn FnMut(&mut Slots, &[Type]) + 'a;

struct Relation<'a> {
    head: &'a TermHead,
    args: Vec<usize>,
    result: usize,
    delta: Option<&'a Delta>,
    cache: Ordered<Key, Rows>,
}

pub(super) fn search(
    g: &Graph,
    group: &[PreparedTrigger],
    caps: &[Id],
    (batch, changed): (&Batch, Option<usize>),
    mut slots: Slots,
    types: &[Type],
    mut emit: impl FnMut(&mut Slots, &[Type]),
) {
    fn lower<'a>(
        g: &Graph,
        term: &'a PreparedTerm,
        caps: &[Id],
        slots: &mut Slots,
        plan: &mut Vec<Relation<'a>>,
    ) -> Option<usize> {
        use PreparedTerm::*;
        let slot = slots.len();
        slots.push(match term {
            Bound(i) => return Some(*i),
            Capture(i) => Some(caps[*i]),
            Lit(l) => Some(g.lookup(Symbolic::Lit(l.clone()))?),
            Wild | App { .. } => None,
        });
        if let App { head, args } = term {
            let args = args
                .iter()
                .map(|a| lower(g, a, caps, slots, plan))
                .collect::<Option<_>>()?;
            plan.push(Relation {
                head,
                args,
                result: slot,
                delta: None,
                cache: Ordered::default(),
            });
        }
        Some(slot)
    }
    let mut plan = Vec::with_capacity(group.len());
    let lowered = group.iter().enumerate().try_for_each(|(i, t)| {
        let root = lower(g, &t.term, caps, &mut slots, &mut plan)?;
        if t.must_be_true {
            slots[root] = Some(g.lookup(Symbolic::Lit(Literal::Bool(true)))?);
        }
        if changed == Some(i) {
            let r = plan.last_mut().unwrap();
            r.delta = Some(&batch.deltas[&r.head.discriminant()]);
        }
        Some(())
    });
    if lowered.is_some() {
        join(g, &mut plan, &mut slots, types, false, &mut emit)
    }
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
            let nodes = self.head.in_class(g, c, types);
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

    /// Start with constant-time bounds. Only count additional rows in
    /// an operator bucket while it could beat the cheapest known probe.
    fn select(
        plan: &[Self],
        g: &'a Graph,
        slots: &Slots,
        types: &[Type],
    ) -> Option<(usize, usize, Source<'a>)> {
        let mut best = (0, usize::MAX, Source::Operator);
        for (i, r) in plan.iter().enumerate() {
            let (cost, source) = r.cursor(g, slots, types)?;
            if cost < best.1 {
                best = (i, cost, source)
            }
        }
        if best.1 > 1 {
            if plan.iter().any(|r| !r.cache.is_empty()) {
                let key = Self::key(plan, slots, types);
                for (i, r) in plan.iter().enumerate() {
                    if let Some((j, _, rows)) = r.cache.get_full(&key) {
                        return (!rows.is_empty()).then_some((i, rows.len(), Source::Cached(j)));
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
                for c in classes {
                    if cost >= best.1 {
                        break;
                    }
                    cost += r.head.in_class(g, c, types).len().saturating_sub(1);
                }
                if cost < best.1 {
                    best = (i, cost, Source::Operator)
                }
            }
        }
        Some(best)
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
                emit(&mut row, &tys);
            }
        };
        match source {
            Source::Cached(k) => {
                row.clone_from(slots);
                for (ids, ts) in &self.cache[k] {
                    for (i, &id) in self.columns().zip(ids) {
                        row[i] = Some(id)
                    }
                    emit(&mut row, ts)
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
                    for c in classes {
                        for n in self.head.in_class(g, c, types) {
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
    slots: &mut Slots,
    types: &[Type],
    repeated: bool,
    emit: &mut Emit<'_>,
) {
    if plan.is_empty() {
        return emit(slots, types);
    }
    let Some((next, cost, source)) = Relation::select(plan, g, slots, types) else {
        return;
    };
    let key = (repeated && cost > 1 && !matches!(source, Source::Cached(_)))
        .then(|| Relation::key(plan, slots, types));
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
        self.types()
            .iter()
            .map(|t| {
                let ty = t.subst_generics(tys);
                is_ground(&ty).then_some(ty)
            })
            .collect()
    }

    /// Symbolic orders applications by operator before type arguments.
    /// Even with open types we can exclude all other operators.
    pub(super) fn in_class<'a>(&self, g: &'a Graph, c: Id, tys: &[Type]) -> &'a [Symbolic] {
        let nodes = g[c].nodes.as_slice();
        debug_assert!(g.clean);
        if let [n] = nodes {
            return &nodes[..usize::from(n.discriminant() == self.discriminant())];
        }

        let op = self.discriminant();
        let substituted;
        let pat = if tys.is_empty() {
            Some(self.types())
        } else {
            substituted = self.ground_types(tys);
            substituted.as_deref()
        };
        let compare = |n: &Symbolic| {
            n.discriminant()
                .cmp(&op)
                .then_with(|| pat.map_or(std::cmp::Ordering::Equal, |ts| n.type_args().cmp(ts)))
        };
        let rest = &nodes[nodes.partition_point(|n| compare(n).is_lt())..];
        &rest[..rest.partition_point(|n| compare(n).is_eq())]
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
        let relation = |head, args, result| Relation {
            head,
            args,
            result,
            delta: None,
            cache: Ordered::default(),
        };
        let mut plan = [
            relation(&domain, vec![0], 1),
            relation(&contains, vec![1, 2], 3),
        ];
        let mut slots = vec![None; 4];
        join(&g, &mut plan, &mut slots, &[], false, &mut |_, _| {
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
        let relation = |head, args, result| Relation {
            head,
            args,
            result,
            delta: None,
            cache: Ordered::default(),
        };
        let mut plan = [
            relation(&left, vec![0], 2),
            relation(&right, vec![1], 3),
            relation(&outer, vec![2, 3], 4),
        ];
        let mut found = Vec::new();
        join(
            &g,
            &mut plan,
            &mut vec![None; 5],
            &[],
            false,
            &mut |s, _| {
                assert_eq!(s[3], Some(last));
                found.push(s[0].unwrap());
            },
        );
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
            &group,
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
        let t = g.add(Symbolic::Lit(Literal::Bool(true)));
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
                head: &head,
                args: vec![0],
                result: 1,
                delta: Some(&delta),
                cache: Ordered::default(),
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
        let plan = [
            Relation {
                head: &func(1),
                args: vec![0, 2],
                result: 3,
                delta: None,
                cache: Ordered::default(),
            },
            Relation {
                head: &func(0),
                args: vec![0, 1],
                result: 4,
                delta: None,
                cache: Ordered::default(),
            },
        ];
        let (next, cost, source) = Relation::select(&plan, &g, &slots, &[]).unwrap();
        assert_eq!((next, cost), (1, 1));
        assert!(matches!(source,Source::Exact(ref node) if g.lookup(node.clone())==y));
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
        assert!(
            domains
                .iter()
                .all(|node| node.discriminant() == head.discriminant())
        );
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
}
