//! The Horn engine: unit propagation over ground binary facts, by semi-naive
//! joins on bit matrices.
//!
//! Knows nothing of e-graphs. Its universe is a set of **nodes** per sort
//! (`0..sizes[sort]`); its facts are, per **table** (a binary predicate over a
//! row sort and a column sort), the pairs known true and the pairs known
//! false. A [`Rule`] is one direction of a clause: when its premises hold, its
//! conclusion does. The engine runs every rule to fixpoint:
//!
//! - each new fact is pushed on a queue; popping it evaluates exactly the
//!   rules with a premise it matches, joining the other premises against the
//!   facts so far (semi-naive: a derivation is found when its last premise is
//!   popped, and only then);
//! - a join extends the binding by its cheapest generator: a variable, from
//!   the intersection of the bit rows its bound neighbours give (a `Fact`
//!   premise with one argument bound yields a row of the table or of its
//!   transpose), or a function premise, from its tuples agreeing with the
//!   bound arguments or result (indexed by each); only a variable nothing
//!   constrains ranges over its whole sort;
//! - when the last free variable's rows are all that is left of a rule, the
//!   conclusion is derived for the whole row at once, minus what is already
//!   known, a word at a time;
//! - a fact derived with both polarities is a **conflict**: the facts the
//!   engine started from are inconsistent with the rules.
//!
//! Every inserted fact is recorded on a trail, so a caller can assume a fact,
//! propagate, read the consequences and [roll back](Engine::rollback): the
//! probing the closure uses for implications and case splits.

use std::cell::RefCell;
use std::collections::VecDeque;

use crate::dhash::{HashMap, HashSet};

pub(crate) type SortId = usize;
pub(crate) type TableId = usize;
pub(crate) type FnId = usize;

/// A premise of a [`Rule`], over the rule's variables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Prem {
    /// `table(args)` is known `pos`.
    Fact {
        table: TableId,
        pos: bool,
        args: [usize; 2],
    },
    /// The two nodes are provably different values.
    Neq { sort: SortId, args: [usize; 2] },
    /// The two variables are the same node.
    Same { args: [usize; 2] },
    /// `res = f(args)` is one of the function's tuples.
    Fn {
        f: FnId,
        args: Box<[usize]>,
        res: usize,
    },
}

/// The conclusion of a [`Rule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Concl {
    /// `table(args)` is `pos`.
    Fact {
        table: TableId,
        pos: bool,
        args: [usize; 2],
    },
    /// The two nodes are equal.
    Merge { sort: SortId, args: [usize; 2] },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Rule {
    pub var_sorts: Box<[SortId]>,
    pub prems: Box<[Prem]>,
    pub concl: Concl,
}

/// A set of rules over a fixed schema of tables.
#[derive(Debug, Default)]
pub(crate) struct Rules {
    /// `(row sort, column sort)` of each table.
    pub tables: Vec<(SortId, SortId)>,
    pub rules: Vec<Rule>,
    /// `(table, polarity)` → `(rule, premise)` it can match.
    watchers: HashMap<(TableId, bool), Vec<(usize, usize)>>,
    /// The rules with no `Fact` premise: evaluated once, up front.
    seeds: Vec<usize>,
}

impl Rules {
    pub(crate) fn new(tables: Vec<(SortId, SortId)>, rules: Vec<Rule>) -> Self {
        let mut watchers: HashMap<(TableId, bool), Vec<(usize, usize)>> = HashMap::default();
        let mut seeds = Vec::new();
        for (ri, r) in rules.iter().enumerate() {
            assert!(
                r.var_sorts.len() <= MAX_RULE_VARS && r.prems.len() <= MAX_RULE_PREMS,
                "a relation rule exceeds the join's fixed capacity"
            );
            let mut any = false;
            for (pi, p) in r.prems.iter().enumerate() {
                if let Prem::Fact { table, pos, .. } = p {
                    watchers.entry((*table, *pos)).or_default().push((ri, pi));
                    any = true;
                }
            }
            if !any {
                seeds.push(ri);
            }
        }
        Rules {
            tables,
            rules,
            watchers,
            seeds,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }
}

/// The tuples of one function: `res = f(args)`, indexed by result and by
/// each argument.
#[derive(Debug, Default)]
pub(crate) struct FnTable {
    tuples: Vec<(Box<[u32]>, u32)>,
    set: HashSet<(Box<[u32]>, u32)>,
    by_res: HashMap<u32, Vec<usize>>,
    /// `by_arg[i][x]`: the tuples whose `i`-th argument is `x`.
    by_arg: Vec<HashMap<u32, Vec<usize>>>,
}

impl FnTable {
    /// The tuples, in insertion order.
    pub(crate) fn tuples(&self) -> &[(Box<[u32]>, u32)] {
        &self.tuples
    }

    pub(crate) fn push(&mut self, args: Box<[u32]>, res: u32) {
        if self.set.insert((args.clone(), res)) {
            let k = self.tuples.len();
            self.by_res.entry(res).or_default().push(k);
            if self.by_arg.len() < args.len() {
                self.by_arg.resize_with(args.len(), HashMap::default);
            }
            for (i, &a) in args.iter().enumerate() {
                self.by_arg[i].entry(a).or_default().push(k);
            }
            self.tuples.push((args, res));
        }
    }

    /// The tuples that can agree with the bound arguments and result: the
    /// smallest index list among them, or every tuple if none is bound.
    fn candidates(&self, args: &[usize], res: usize, bind: &[u32]) -> Candidates<'_> {
        let mut best: Option<&[usize]> = None;
        let lists = (bind[res] != UNBOUND)
            .then(|| self.by_res.get(&bind[res]))
            .into_iter()
            .chain(
                args.iter()
                    .enumerate()
                    .filter(|&(_, &v)| bind[v] != UNBOUND)
                    .map(|(i, &v)| self.by_arg.get(i).and_then(|m| m.get(&bind[v]))),
            );
        for l in lists {
            let l: &[usize] = l.map_or(&[], Vec::as_slice);
            if best.is_none_or(|b| l.len() < b.len()) {
                best = Some(l);
            }
        }
        match best {
            Some(l) => Candidates::Some(l),
            None => Candidates::All(self.tuples.len()),
        }
    }
}

enum Candidates<'a> {
    Some(&'a [usize]),
    All(usize),
}

impl Candidates<'_> {
    fn len(&self) -> usize {
        match self {
            Candidates::Some(l) => l.len(),
            Candidates::All(n) => *n,
        }
    }
}

/// The universe one run works over: the nodes of each sort, the function
/// tuples, and the distinctness oracle (asked lazily, memoized).
pub(crate) struct Ground<'a> {
    pub sizes: Vec<usize>,
    pub fns: &'a [FnTable],
    neq: Box<dyn Fn(SortId, u32, u32) -> bool + 'a>,
    neq_memo: RefCell<HashMap<(SortId, u32, u32), bool>>,
}

impl<'a> Ground<'a> {
    pub(crate) fn new(
        sizes: Vec<usize>,
        fns: &'a [FnTable],
        neq: impl Fn(SortId, u32, u32) -> bool + 'a,
    ) -> Self {
        Ground {
            sizes,
            fns,
            neq: Box::new(neq),
            neq_memo: RefCell::new(HashMap::default()),
        }
    }

    fn distinct(&self, sort: SortId, a: u32, b: u32) -> bool {
        if a == b {
            return false;
        }
        let key = (sort, a.min(b), a.max(b));
        if let Some(&d) = self.neq_memo.borrow().get(&key) {
            return d;
        }
        let d = (self.neq)(sort, a, b);
        self.neq_memo.borrow_mut().insert(key, d);
        d
    }

    /// Every distinctness question asked so far, with its answer.
    pub(crate) fn distinct_queries(&self) -> Vec<(SortId, u32, u32, bool)> {
        let mut q: Vec<_> = self
            .neq_memo
            .borrow()
            .iter()
            .map(|(&(s, a, b), &d)| (s, a, b, d))
            .collect();
        q.sort_unstable();
        q
    }
}

/// A rectangular bit matrix.
#[derive(Clone, Debug)]
pub(crate) struct Bits {
    words: usize,
    rows: Vec<u64>,
}

impl Bits {
    pub(crate) fn new(rows: usize, cols: usize) -> Self {
        let words = cols.div_ceil(64).max(1);
        Bits {
            words,
            rows: vec![0; rows * words],
        }
    }
    pub(crate) fn row(&self, i: usize) -> &[u64] {
        &self.rows[i * self.words..(i + 1) * self.words]
    }
    pub(crate) fn get(&self, i: usize, j: usize) -> bool {
        self.rows[i * self.words + j / 64] >> (j % 64) & 1 == 1
    }
    /// Set the bit; whether it was clear.
    fn set(&mut self, i: usize, j: usize) -> bool {
        let w = &mut self.rows[i * self.words + j / 64];
        let bit = 1u64 << (j % 64);
        let new = *w & bit == 0;
        *w |= bit;
        new
    }
    fn clear(&mut self, i: usize, j: usize) {
        self.rows[i * self.words + j / 64] &= !(1u64 << (j % 64));
    }
}

type Fact = (TableId, bool, u32, u32);

/// A trail position to [roll back](Engine::rollback) to.
#[derive(Clone, Copy)]
pub(crate) struct Mark {
    trail: usize,
    merges: usize,
}

pub(crate) struct Engine<'r, 'g> {
    rules: &'r Rules,
    ground: &'g Ground<'g>,
    pos: Vec<Bits>,
    neg: Vec<Bits>,
    pos_t: Vec<Bits>,
    neg_t: Vec<Bits>,
    trail: Vec<Fact>,
    queue: VecDeque<Fact>,
    conflict: bool,
    merges: Vec<(SortId, u32, u32)>,
    /// Facts inserted so far (the budget of [`Engine::run`] counts these).
    work: usize,
    /// The derivations of the rule being evaluated (reused across calls).
    scratch: Vec<Derived>,
}

const UNBOUND: u32 = u32::MAX;
/// The most variables and premises one rule may have (the join keeps its
/// binding and the matched premises on the stack, the latter as a bit set).
pub(crate) const MAX_RULE_VARS: usize = 32;
pub(crate) const MAX_RULE_PREMS: usize = 32;

enum Derived {
    Fact(Fact),
    Merge(SortId, u32, u32),
}

impl<'r, 'g> Engine<'r, 'g> {
    pub(crate) fn new(rules: &'r Rules, ground: &'g Ground<'g>) -> Self {
        let mk = |t: bool| -> Vec<Bits> {
            rules
                .tables
                .iter()
                .map(|&(r, c)| {
                    let (r, c) = (ground.sizes[r], ground.sizes[c]);
                    if t { Bits::new(c, r) } else { Bits::new(r, c) }
                })
                .collect()
        };
        Engine {
            rules,
            ground,
            pos: mk(false),
            neg: mk(false),
            pos_t: mk(true),
            neg_t: mk(true),
            trail: Vec::new(),
            queue: VecDeque::new(),
            conflict: false,
            merges: Vec::new(),
            work: 0,
            scratch: Vec::new(),
        }
    }

    /// Whether the facts are inconsistent with the rules.
    pub(crate) fn conflict(&self) -> bool {
        self.conflict
    }

    /// Whether `table(a, b)` is known `pos`.
    pub(crate) fn holds(&self, table: TableId, pos: bool, a: u32, b: u32) -> bool {
        let m = if pos {
            &self.pos[table]
        } else {
            &self.neg[table]
        };
        m.get(a as usize, b as usize)
    }

    /// The node pairs derived equal, `(sort, a, b)`, `a ≠ b`.
    pub(crate) fn merges(&self) -> &[(SortId, u32, u32)] {
        &self.merges
    }

    /// Record `table(a, b)` as `pos`, to be propagated by [`Engine::run`].
    pub(crate) fn insert(&mut self, table: TableId, pos: bool, a: u32, b: u32) {
        if self.conflict {
            return;
        }
        let (m, mt, other) = if pos {
            (
                &mut self.pos[table],
                &mut self.pos_t[table],
                &self.neg[table],
            )
        } else {
            (
                &mut self.neg[table],
                &mut self.neg_t[table],
                &self.pos[table],
            )
        };
        if !m.set(a as usize, b as usize) {
            return;
        }
        mt.set(b as usize, a as usize);
        let clash = other.get(a as usize, b as usize);
        self.trail.push((table, pos, a, b));
        self.work += 1;
        if clash {
            self.conflict = true;
            self.queue.clear();
            return;
        }
        self.queue.push_back((table, pos, a, b));
    }

    fn merge(&mut self, sort: SortId, a: u32, b: u32) {
        if a == b || self.conflict {
            return;
        }
        if self.ground.distinct(sort, a, b) {
            self.conflict = true;
            self.queue.clear();
            return;
        }
        let key = (sort, a.min(b), a.max(b));
        if !self.merges.contains(&key) {
            self.merges.push(key);
        }
    }

    /// Evaluate the rules without `Fact` premises. Call once, after the
    /// initial facts are inserted and before the first [`Engine::run`].
    pub(crate) fn seed(&mut self) {
        for &ri in &self.rules.seeds {
            self.eval(ri, None);
        }
    }

    /// Propagate to fixpoint, or until `budget` more facts were inserted.
    /// Whether the fixpoint was reached (a conflict counts as reached).
    pub(crate) fn run(&mut self, budget: usize) -> bool {
        let start = self.work;
        while let Some((t, pos, a, b)) = self.queue.pop_front() {
            if self.conflict {
                break;
            }
            if self.work - start > budget {
                return false;
            }
            let Some(ws) = self.rules.watchers.get(&(t, pos)) else {
                continue;
            };
            for &(ri, pi) in ws {
                self.eval(ri, Some((pi, a, b)));
                if self.conflict {
                    break;
                }
            }
        }
        self.queue.clear();
        true
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark {
            trail: self.trail.len(),
            merges: self.merges.len(),
        }
    }

    /// Undo every fact and merge since `mark`, and any conflict.
    pub(crate) fn rollback(&mut self, mark: Mark) {
        for (t, pos, a, b) in self.trail.drain(mark.trail..) {
            let (m, mt) = if pos {
                (&mut self.pos[t], &mut self.pos_t[t])
            } else {
                (&mut self.neg[t], &mut self.neg_t[t])
            };
            m.clear(a as usize, b as usize);
            mt.clear(b as usize, a as usize);
        }
        self.merges.truncate(mark.merges);
        self.queue.clear();
        self.conflict = false;
    }

    /// The facts inserted since `mark`.
    pub(crate) fn since(&self, mark: Mark) -> &[(TableId, bool, u32, u32)] {
        &self.trail[mark.trail..]
    }

    fn eval(&mut self, ri: usize, seed: Option<(usize, u32, u32)>) {
        let rule = &self.rules.rules[ri];
        let mut bind = [UNBOUND; MAX_RULE_VARS];
        let bind = &mut bind[..rule.var_sorts.len()];
        let mut done = 0u64;
        if let Some((pi, a, b)) = seed {
            let Prem::Fact { args, .. } = &rule.prems[pi] else {
                unreachable!("a watcher names a Fact premise")
            };
            if args[0] == args[1] && a != b {
                return;
            }
            bind[args[0]] = a;
            bind[args[1]] = b;
            done |= 1 << pi;
        }
        let mut out = std::mem::take(&mut self.scratch);
        self.search(rule, bind, done, &mut out);
        for d in out.drain(..) {
            if self.conflict {
                continue;
            }
            match d {
                Derived::Fact((t, pos, a, b)) => self.insert(t, pos, a, b),
                Derived::Merge(s, a, b) => self.merge(s, a, b),
            }
        }
        self.scratch = out;
    }

    fn bound(p: &Prem, bind: &[u32]) -> bool {
        match p {
            Prem::Fact { args, .. } | Prem::Neq { args, .. } | Prem::Same { args } => {
                args.iter().all(|&v| bind[v] != UNBOUND)
            }
            Prem::Fn { args, res, .. } => {
                bind[*res] != UNBOUND && args.iter().all(|&v| bind[v] != UNBOUND)
            }
        }
    }

    fn check(&self, p: &Prem, bind: &[u32]) -> bool {
        match p {
            Prem::Fact { table, pos, args } => {
                self.holds(*table, *pos, bind[args[0]], bind[args[1]])
            }
            Prem::Neq { sort, args } => self.ground.distinct(*sort, bind[args[0]], bind[args[1]]),
            Prem::Same { args } => bind[args[0]] == bind[args[1]],
            Prem::Fn { f, args, res } => {
                let table = &self.ground.fns[*f];
                table.by_res.get(&bind[*res]).is_some_and(|ks| {
                    ks.iter().any(|&k| {
                        let (targs, _) = &table.tuples[k];
                        args.iter().zip(targs.iter()).all(|(&v, &x)| bind[v] == x)
                    })
                })
            }
        }
    }

    /// Check the premises that just became fully bound, then extend the
    /// binding. `done`: the premises already matched, as a bit set.
    fn search(&self, rule: &Rule, bind: &mut [u32], mut done: u64, out: &mut Vec<Derived>) {
        for (i, p) in rule.prems.iter().enumerate() {
            if done >> i & 1 == 1 || !Self::bound(p, bind) {
                continue;
            }
            if !self.check(p, bind) {
                return;
            }
            done |= 1 << i;
        }
        self.step(rule, bind, done, out);
    }

    /// The rows constraining an unbound `v`: from the pending `Fact` premises
    /// with their other argument bound, and the value `Same` premises pin it
    /// to (`Some(None)`: two different ones). How many rows were written.
    fn var_rows<'s>(
        &'s self,
        rule: &Rule,
        v: usize,
        bind: &[u32],
        done: u64,
        rows: &mut [&'s [u64]; MAX_RULE_PREMS],
    ) -> (usize, Option<Option<u32>>) {
        let mut n = 0;
        let mut single: Option<Option<u32>> = None;
        for (i, p) in rule.prems.iter().enumerate() {
            if done >> i & 1 == 1 {
                continue;
            }
            match p {
                Prem::Fact { table, pos, args } => {
                    let (m, mt) = if *pos {
                        (&self.pos[*table], &self.pos_t[*table])
                    } else {
                        (&self.neg[*table], &self.neg_t[*table])
                    };
                    if args[1] == v && args[0] != v && bind[args[0]] != UNBOUND {
                        rows[n] = m.row(bind[args[0]] as usize);
                        n += 1;
                    } else if args[0] == v && args[1] != v && bind[args[1]] != UNBOUND {
                        rows[n] = mt.row(bind[args[1]] as usize);
                        n += 1;
                    }
                }
                Prem::Same { args } => {
                    let other = if args[0] == v {
                        args[1]
                    } else if args[1] == v {
                        args[0]
                    } else {
                        continue;
                    };
                    if other != v && bind[other] != UNBOUND {
                        let o = bind[other];
                        single = Some(match single {
                            None => Some(o),
                            Some(Some(s)) if s == o => Some(o),
                            Some(_) => None,
                        });
                    }
                }
                _ => {}
            }
        }
        (n, single)
    }

    /// Whether binding `v` from its `n` rows completes the rule: `v` is the
    /// only free variable, every pending premise contributed one of the rows,
    /// and the conclusion is a fact over `v` and a bound variable. Then the
    /// conclusion's table and polarity, the bound node, and whether `v` is
    /// the conclusion's first argument.
    fn row_conclusion(
        &self,
        rule: &Rule,
        v: usize,
        n: usize,
        bind: &[u32],
        done: u64,
    ) -> Option<(TableId, bool, u32, bool)> {
        let pending = (0..rule.prems.len())
            .filter(|&i| done >> i & 1 == 0)
            .count();
        if pending != n || (0..bind.len()).any(|u| u != v && bind[u] == UNBOUND) {
            return None;
        }
        let Concl::Fact { table, pos, args } = &rule.concl else {
            return None;
        };
        match (args[0] == v, args[1] == v) {
            (true, false) => Some((*table, *pos, bind[args[1]], true)),
            (false, true) => Some((*table, *pos, bind[args[0]], false)),
            _ => None,
        }
    }

    fn step(&self, rule: &Rule, bind: &mut [u32], done: u64, out: &mut Vec<Derived>) {
        // Expand the cheapest generator: a variable constrained by `Fact` or
        // `Same` premises whose other argument is bound (its candidates are
        // the intersection of those rows, or the pinned value), or a function
        // premise (its tuples agreeing with what is bound).
        let nvars = rule.var_sorts.len();
        let word = |rows: &[&[u64]], w: usize| rows.iter().fold(!0u64, |acc, r| acc & r[w]);
        let mut rows: [&[u64]; MAX_RULE_PREMS] = [&[]; MAX_RULE_PREMS];
        // (cost, var)
        let mut best_var: Option<(usize, usize)> = None;
        for v in 0..nvars {
            if bind[v] != UNBOUND {
                continue;
            }
            let (n, single) = self.var_rows(rule, v, bind, done, &mut rows);
            let size = self.ground.sizes[rule.var_sorts[v]];
            let cost = match single {
                Some(None) => 0,
                Some(Some(s)) => {
                    let s = s as usize;
                    (word(&rows[..n], s / 64) >> (s % 64) & 1) as usize
                }
                None if n == 0 => continue,
                None => {
                    let words = rows[0].len();
                    let mut c = 0;
                    for w in 0..words {
                        let mut x = word(&rows[..n], w);
                        if w == words - 1 && !size.is_multiple_of(64) {
                            x &= (1u64 << (size % 64)) - 1;
                        }
                        c += x.count_ones() as usize;
                    }
                    c
                }
            };
            if cost == 0 {
                return;
            }
            if best_var.is_none_or(|(c, _)| cost < c) {
                best_var = Some((cost, v));
            }
        }
        let mut best_fn: Option<(usize, usize, Candidates<'_>)> = None;
        for (i, p) in rule.prems.iter().enumerate() {
            if done >> i & 1 == 1 {
                continue;
            }
            if let Prem::Fn { f, args, res } = p {
                let c = self.ground.fns[*f].candidates(args, *res, bind);
                if c.len() == 0 {
                    return;
                }
                if best_fn.as_ref().is_none_or(|(_, _, b)| c.len() < b.len()) {
                    best_fn = Some((i, *f, c));
                }
            }
        }
        let use_fn = match (&best_var, &best_fn) {
            (Some((vc, _)), Some((_, _, c))) => c.len() < *vc,
            (None, Some(_)) => true,
            _ => false,
        };
        if use_fn {
            let (i, f, cands) = best_fn.expect("chosen");
            let Prem::Fn { args, res, .. } = &rule.prems[i] else {
                unreachable!("a function premise")
            };
            let table = &self.ground.fns[f];
            let visit = |k: usize, bind: &mut [u32], out: &mut Vec<Derived>| {
                let (targs, tres) = &table.tuples[k];
                let mut set = 0u64;
                let mut ok = true;
                for (&v, &x) in args.iter().chain([res]).zip(targs.iter().chain([tres])) {
                    if bind[v] == UNBOUND {
                        bind[v] = x;
                        set |= 1 << v;
                    } else if bind[v] != x {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    self.search(rule, bind, done | 1 << i, out);
                }
                for (v, b) in bind.iter_mut().enumerate() {
                    if set >> v & 1 == 1 {
                        *b = UNBOUND;
                    }
                }
            };
            match cands {
                Candidates::Some(l) => l.iter().for_each(|&k| visit(k, bind, out)),
                Candidates::All(n) => (0..n).for_each(|k| visit(k, bind, out)),
            }
            return;
        }
        if let Some((_, v)) = best_var {
            let (n, single) = self.var_rows(rule, v, bind, done, &mut rows);
            if let Some(Some(s)) = single {
                bind[v] = s;
                self.search(rule, bind, done, out);
            } else if let Some((table, pos, other, v_first)) =
                self.row_conclusion(rule, v, n, bind, done)
            {
                // `v` is the last free variable and every pending premise is
                // one of its rows: the rule concludes `table(other, v)` (or
                // `table(v, other)`) for each candidate at once. Skip the
                // ones already known, word by word.
                let size = self.ground.sizes[rule.var_sorts[v]];
                let (m, mt) = if pos {
                    (&self.pos[table], &self.pos_t[table])
                } else {
                    (&self.neg[table], &self.neg_t[table])
                };
                let known = if v_first {
                    mt.row(other as usize)
                } else {
                    m.row(other as usize)
                };
                for (w, &kw) in known.iter().enumerate().take(rows[0].len()) {
                    let mut x = word(&rows[..n], w) & !kw;
                    while x != 0 {
                        let j = w * 64 + x.trailing_zeros() as usize;
                        x &= x - 1;
                        if j >= size {
                            break;
                        }
                        let j = j as u32;
                        out.push(Derived::Fact(if v_first {
                            (table, pos, j, other)
                        } else {
                            (table, pos, other, j)
                        }));
                    }
                }
            } else {
                let size = self.ground.sizes[rule.var_sorts[v]];
                for w in 0..rows[0].len() {
                    let mut x = word(&rows[..n], w);
                    while x != 0 {
                        let j = w * 64 + x.trailing_zeros() as usize;
                        x &= x - 1;
                        if j >= size {
                            break;
                        }
                        bind[v] = j as u32;
                        self.search(rule, bind, done, out);
                    }
                }
            }
            bind[v] = UNBOUND;
            return;
        }

        // Any variable still free ranges over its whole sort.
        if let Some(v) = (0..nvars).find(|&v| bind[v] == UNBOUND) {
            let size = self.ground.sizes[rule.var_sorts[v]];
            for x in 0..size as u32 {
                bind[v] = x;
                self.search(rule, bind, done, out);
            }
            bind[v] = UNBOUND;
            return;
        }

        // Everything bound and every premise holds.
        debug_assert_eq!(done.count_ones() as usize, rule.prems.len());
        out.push(match &rule.concl {
            Concl::Fact { table, pos, args } => {
                Derived::Fact((*table, *pos, bind[args[0]], bind[args[1]]))
            }
            Concl::Merge { sort, args } => Derived::Merge(*sort, bind[args[0]], bind[args[1]]),
        });
    }
}
