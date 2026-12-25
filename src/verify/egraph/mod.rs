//! The e-graph: the terms, which of them are known to be equal, and the rules.
//!
//! - [`Host`] has the terms and says which class each is in. It builds terms, folds
//!   them (as they are built, and again when an operand changes), and reads a class's
//!   terms and value.
//! - [`Relations`] has the same terms as rows of tables ([`Table`]), and finds the matches
//!   of the rules, which are joins over them. What is known about a class is a row too
//!   ([`Table::Value`]).
//!
//! A rule's match is found once, when the last of its rows appears or changes.
//!
//! The rules are in [`crate::verify::rewrite`].

pub(crate) mod generation;
mod host;
mod relations;
pub(crate) mod symbols;
#[cfg(test)]
pub(crate) mod tests;

use std::borrow::Cow;
use std::sync::Arc;
use std::time::{Duration, Instant};

use smallvec::SmallVec;

use crate::verify::analysis::ClassValue;
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::rewrite;
use crate::vmir::{Literal, Polarity, Type};

pub(crate) use host::{Answer, FALSE, Host, Node, Rows, TRUE, op_code, op_of};
use relations::Effect;
pub(crate) use relations::{ActionId, Prim, Relations, Rule, Table, Term};
use symbols::{Head, Symbols};

/// An e-class, by any of the terms in it: the `n`-th term built has id `n`. Two
/// ids are equal when [`EGraph::find`] maps them to the same root.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Id(pub(crate) u32);

impl Id {
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

impl From<usize> for Id {
    fn from(n: usize) -> Id {
        Id(u32::try_from(n).expect("more than 2^32 terms"))
    }
}

impl From<Id> for usize {
    fn from(id: Id) -> usize {
        id.index()
    }
}

impl std::fmt::Display for Id {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// When a rule runs. A phase is run to a fixpoint before the next one starts,
/// and every change starts over from the first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Phase {
    /// The terminating reductions of `ite`s and algebraic data types, and the
    /// quantifiers that differ only in their trigger limits.
    Reduce,
    /// The other structural rules.
    Simplify,
    /// The rules that state new facts: function definitions and quantifiers.
    Instantiate,
}

/// How far a [`saturation`](EGraph::saturate) goes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Level {
    /// [`Phase::Reduce`] only.
    Reduced,
    /// Every phase.
    Full,
}

/// One phase run once.
#[derive(Clone, Debug)]
pub(crate) struct Iteration {
    pub(crate) search_and_apply: Duration,
    pub(crate) rebuild: Duration,
    pub(crate) nodes: usize,
    pub(crate) classes: usize,
}

/// What a [`saturation`](EGraph::saturate) did.
#[derive(Default, Debug)]
pub(crate) struct Saturation {
    pub(crate) first_rebuild: Duration,
    pub(crate) iterations: Vec<Iteration>,
    /// The facts contradicted each other before the fixpoint.
    pub(crate) stopped_early: bool,
}

/// A rule's action at one match.
///
/// It writes to the host directly, because later actions of the same run rely on what
/// earlier ones wrote: the [`Pending`](host::Pending) terms, so that two matches building
/// one term get one id; [`Host::first_time`], so that one instance is built once; and the
/// unions and values, which the constructors fold by. The rows are the other way
/// around: an action reads them as the run found them.
pub(crate) struct Action<'a> {
    pub(crate) host: &'a mut Host,
    rows: &'a Relations,
    /// The rows to add after the run.
    new: &'a mut Vec<(Table, SmallVec<[Id; 6]>)>,
}

impl Action<'_> {
    /// Build terms, reading the rows as the run found them.
    pub(crate) fn builder(&mut self) -> Builder<'_, &Relations> {
        Builder {
            host: self.host,
            rows: self.rows,
        }
    }

    /// Add a row to a table that holds no terms.
    pub(crate) fn insert(&mut self, table: Table, row: &[Id]) {
        self.new.push((table, row.into()));
    }
}

/// The [`Host`]'s constructors, with the tables they look terms up in.
pub(crate) struct Builder<'a, R> {
    pub(crate) host: &'a mut Host,
    pub(crate) rows: R,
}

impl<R: Rows> Builder<'_, R> {
    pub(crate) fn symbolic(&mut self, node: &Symbolic) -> Id {
        match node {
            Symbolic::Fresh(n) => self.host.fresh(*n),
            Symbolic::Lit(l) => {
                let lit = self.host.symbols().lit(l);
                self.host.lit(&self.rows, lit)
            }
            Symbolic::Binary(op, [l, r]) => self.host.bin(&self.rows, *op, *l, *r),
            Symbolic::Ite([c, t, e]) => self.host.ite(&self.rows, *c, *t, *e),
            Symbolic::RealCast(x) => self.host.cast(&self.rows, *x),
            Symbolic::FuncApp(..)
            | Symbolic::Forall(..)
            | Symbolic::Coll(..)
            | Symbolic::CollLit(..) => {
                let (head, tys, args) = application(node);
                let symbols = self.host.symbols();
                let (head, tys) = (symbols.head(head), symbols.tys(tys));
                self.host.app(&self.rows, head, tys, args)
            }
        }
    }
}

/// The parts of an application node.
fn application(node: &Symbolic) -> (Head, &[Type], &[Id]) {
    match node {
        Symbolic::FuncApp(f, tys, args) => (Head::Func(*f), tys, args),
        Symbolic::Forall(r, tys, caps) => (Head::Forall(*r), tys, caps),
        Symbolic::Coll(tys, op, args) => (Head::Coll(*op), tys, args),
        Symbolic::CollLit(kind, ty, x) => (
            Head::CollLit(*kind),
            std::slice::from_ref(&**ty),
            std::slice::from_ref(x),
        ),
        _ => unreachable!("not an application: {node:?}"),
    }
}

/// See the module docs. `'b` is how long its rows are lent to it ([`EGraph::lend`]). A
/// graph with rows of its own can be `'static`.
#[derive(Clone)]
pub(crate) struct EGraph<'b> {
    /// Lent until the first change makes a copy of them.
    rows: Cow<'b, Relations>,
    host: Host,
    prims: Arc<rewrite::Prims>,
    /// How far the rules have been run on exactly this graph. `None` once
    /// anything was added since.
    settled: Option<Level>,
    /// The structural rules left out (`rewrite.drop_rules`).
    dropped: Arc<[String]>,
}

/// The arguments of a primitive, as many as it takes.
pub(crate) fn words<const N: usize>(args: &[u32]) -> [u32; N] {
    args.try_into().expect("a primitive's arguments")
}

impl<'b> EGraph<'b> {
    /// A graph of nothing but the builtin literals, under the structural rules
    /// except those in `dropped`.
    pub(crate) fn new(symbols: Arc<Symbols>, dropped: &[String]) -> Self {
        let mut rows = Relations::new();
        let prims = Arc::new(rewrite::Prims::register(&mut rows, &symbols));
        let mut graph = Self {
            rows: Cow::Owned(rows),
            host: Host::new(symbols),
            prims,
            settled: None,
            dropped: dropped.into(),
        };
        rewrite::install_structural(&mut graph);
        graph.rebuild();
        graph
    }

    pub(crate) fn symbols(&self) -> &Arc<Symbols> {
        self.host.symbols()
    }

    pub(crate) fn prims(&self) -> Arc<rewrite::Prims> {
        Arc::clone(&self.prims)
    }

    /// Install a rule, unless it is dropped. `body` states its atoms and effects.
    pub(crate) fn rule(&mut self, phase: Phase, name: &str, body: impl FnOnce(&mut Rule)) {
        if self.dropped.iter().any(|d| d == name) {
            return;
        }
        let mut rule = Rule::default();
        body(&mut rule);
        self.rows.to_mut().add_rule(phase, name, rule);
        self.settled = None;
    }

    /// [`Host::state_as`].
    pub(crate) fn state_as(&mut self, quantifier: RecipeId, recipe: RecipeId) -> Option<RecipeId> {
        self.host.state_as(quantifier, recipe)
    }

    /// Make sure applications to `n` arguments have their tables, and with them
    /// the rules that are stated per number of arguments.
    pub(crate) fn ensure_arity(&mut self, n: usize) {
        if !self.rows.has(Table::App(n)) {
            self.rows.to_mut().create(Table::App(n));
            rewrite::install_arity(self, n);
        }
    }

    /// Add a row to a table that holds no terms.
    pub(crate) fn insert(&mut self, table: Table, row: &[Id]) {
        self.rows.to_mut().insert(&mut self.host, table, row);
        self.settled = None;
    }

    /// State that the address functions `funcs` are injective.
    pub(crate) fn mark_injective(&mut self, funcs: impl IntoIterator<Item = FuncId>) {
        for f in funcs {
            let head = self.symbols().head(Head::Func(f));
            self.insert(Table::Address, &[Id(head.0), Id(0)]);
        }
    }

    /// State that the functions `funcs` read value maps.
    pub(crate) fn mark_map_reads(&mut self, funcs: impl IntoIterator<Item = FuncId>) {
        for f in funcs {
            let head = self.symbols().head(Head::Func(f));
            self.insert(Table::MapRead, &[Id(head.0), Id(0)]);
        }
    }

    // ---- Reading ------------------------------------------------------------

    pub(crate) fn find(&self, id: Id) -> Id {
        self.host.find(id)
    }

    pub(crate) fn is_inconsistent(&self) -> bool {
        self.host.is_inconsistent()
    }

    /// The literal `id` is known to equal.
    pub(crate) fn known(&self, id: Id) -> Option<Literal> {
        self.symbols().known(self.host.value(id))
    }

    /// [`Self::known`] for a boolean.
    pub(crate) fn truth(&self, id: Id) -> Option<bool> {
        if self.is_inconsistent() {
            return None;
        }
        match self.find(id) {
            TRUE => Some(true),
            FALSE => Some(false),
            _ => None,
        }
    }

    /// Everything known about `id`'s value.
    pub(crate) fn value(&self, id: Id) -> ClassValue {
        self.symbols().value_of(self.host.value(id))
    }

    /// How many terms were ever built: their ids are `0..len()`.
    pub(crate) fn len(&self) -> usize {
        self.host.len()
    }

    pub(crate) fn number_of_classes(&self) -> usize {
        self.host.len() - self.host.absorbed().len()
    }

    /// Every id that stopped being the root of its class, in order.
    pub(crate) fn absorbed(&self) -> &[Id] {
        self.host.absorbed()
    }

    /// The root of every class.
    pub(crate) fn roots(&self) -> impl Iterator<Item = Id> + '_ {
        (0..self.len()).map(Id::from).filter(|&i| self.find(i) == i)
    }

    /// The term built as `id`, with the children it was built with.
    pub(crate) fn term(&self, id: Id) -> Symbolic {
        self.host.term(id)
    }

    /// The distinct terms of `id`'s class, children canonical.
    pub(crate) fn class_terms(&self, id: Id) -> Vec<Symbolic> {
        let mut seen = crate::dhash::HashSet::default();
        self.host
            .members(id)
            .map(|m| self.term(m).map_children(|c| self.find(c)))
            .filter(|t| seen.insert(t.clone()))
            .collect()
    }

    /// The terms of `id`'s class as they were built, not decoded: for scans that
    /// look for one shape. Congruent ones are all listed.
    pub(crate) fn members(&self, id: Id) -> impl Iterator<Item = Node<'_>> + '_ {
        self.host.members(id).map(|m| self.host.node(m))
    }

    /// A graph that holds what this one does. It reads this one's rows and copies them
    /// only when it changes them; the terms are copied at once.
    pub(crate) fn lend(&self) -> EGraph<'_> {
        EGraph {
            rows: Cow::Borrowed(&*self.rows),
            host: self.host.clone(),
            prims: Arc::clone(&self.prims),
            settled: self.settled,
            dropped: Arc::clone(&self.dropped),
        }
    }

    /// This graph, with rows of its own: they are copied if they are lent.
    pub(crate) fn into_owned(self) -> EGraph<'static> {
        EGraph {
            rows: Cow::Owned(self.rows.into_owned()),
            host: self.host,
            prims: self.prims,
            settled: self.settled,
            dropped: self.dropped,
        }
    }

    /// A copy for questions whose answers die with it. Its instances are marked
    /// as such in traces (`verify::qp_trace`).
    pub(crate) fn scratch_clone(&self) -> Self {
        let mut copy = self.clone();
        copy.mark_scratch();
        copy
    }

    /// Whether this is a copy made by [`Self::scratch_clone`].
    pub(crate) fn is_scratch(&self) -> bool {
        self.host.scratch
    }

    fn mark_scratch(&mut self) {
        self.host.scratch = true;
    }

    #[cfg(test)]
    pub(crate) fn is_lent(&self) -> bool {
        matches!(self.rows, Cow::Borrowed(_))
    }

    /// How many terms `id`'s class was built as.
    pub(crate) fn class_len(&self, id: Id) -> usize {
        self.host.members(id).count()
    }

    /// The distinct `ite`s that say something about `id`'s class, children canonical. Those
    /// that fold to it do not, as `c ? x : y` in the class of `x` once `c` is known.
    pub(crate) fn ites(&self, id: Id) -> Vec<[Id; 3]> {
        let id = self.find(id);
        let mut seen = crate::dhash::HashSet::default();
        self.members(id)
            .filter_map(|node| match node {
                Node::Ite(parts) => Some(parts.map(|c| self.find(c))),
                _ => None,
            })
            .filter(|&[c, t, e]| self.host.fold_ite(c, t, e) != Ok(id))
            .filter(|&parts| seen.insert(parts))
            .collect()
    }

    /// Whether nothing is known to equal `id` but `ite`s: no call, comparison or variable.
    pub(crate) fn is_connective(&self, id: Id) -> bool {
        self.members(id).all(|node| matches!(node, Node::Ite(_)))
    }

    /// Whether nothing is known to equal `id` but contracts of functions and `ite`s.
    pub(crate) fn is_contract(&self, id: Id) -> bool {
        let symbols = self.symbols();
        self.members(id).all(|node| match node {
            Node::Ite(_) => true,
            Node::App(head, ..) => symbols.is_contract(head),
            _ => false,
        })
    }

    /// Whether a quantifier may still decide `id`'s value: one occurs among the
    /// terms it is built from, not looking below a class whose value is known.
    pub(crate) fn reaches_forall(&self, id: Id) -> bool {
        let symbols = self.symbols();
        let mut seen = crate::dhash::HashSet::default();
        let mut open = vec![self.find(id)];
        while let Some(class) = open.pop() {
            if !seen.insert(class) || self.known(class).is_some() {
                continue;
            }
            for node in self.members(class) {
                match node {
                    Node::Fresh(_) | Node::Lit(_) => {}
                    Node::Bin(_, args) => open.extend(args.map(|c| self.find(c))),
                    Node::Ite(args) => open.extend(args.map(|c| self.find(c))),
                    Node::Cast(x) => open.push(self.find(x)),
                    Node::App(head, _, args) => {
                        if matches!(symbols.head_of(head), Head::Forall(_)) {
                            return true;
                        }
                        open.extend(args.iter().map(|&c| self.find(c)));
                    }
                }
            }
        }
        false
    }

    /// The class of `node`, if the graph holds it or can tell without it.
    pub(crate) fn lookup(&self, node: &Symbolic) -> Option<Id> {
        let symbols = self.symbols();
        let node = match node {
            Symbolic::Fresh(n) => Node::Fresh(*n),
            Symbolic::Lit(l) => Node::Lit(symbols.lit(l)),
            Symbolic::Binary(op, args) => Node::Bin(*op, *args),
            Symbolic::Ite(args) => Node::Ite(*args),
            Symbolic::RealCast(x) => Node::Cast(*x),
            _ => {
                let (head, tys, args) = application(node);
                Node::App(symbols.head(head), symbols.tys(tys), args)
            }
        };
        self.host.peek(&&*self.rows, node)
    }

    // ---- Writing --------------------------------------------------------------

    /// Build terms directly with the [`Host`]'s constructors.
    pub(crate) fn builder(&mut self) -> Builder<'_, &Relations> {
        Builder {
            host: &mut self.host,
            rows: &self.rows,
        }
    }

    pub(crate) fn add(&mut self, node: Symbolic) -> Id {
        self.builder().symbolic(&node)
    }

    /// Merge two classes. `false` if they were one already.
    pub(crate) fn union(&mut self, a: Id, b: Id) -> bool {
        self.host.union(a, b)
    }

    /// What folding says about `goal` where every literal of `path` holds
    /// ([`Host::decide`]). Nothing stays in the graph.
    pub(crate) fn decide(&mut self, path: &[(Id, Polarity)], goal: Id) -> Option<Answer> {
        self.rebuild();
        let positive = |&(id, p)| (id, p == Polarity::Positive);
        let path: Vec<_> = path.iter().map(positive).collect();
        let Builder { host, rows } = self.builder();
        host.decide(&rows, &path, goal)
    }

    /// Bring everything up to date with the terms and unions added since the last call:
    /// folding, by the host, and congruence, by the rows. Each hands its changes to the
    /// other until neither has any the other has not seen.
    pub(crate) fn rebuild(&mut self) {
        let before = self.rows.now();
        loop {
            let Builder { host, rows } = self.builder();
            host.fold(&rows);
            self.flush();
            if self.host.pending().is_empty() && self.rows.is_in_step(&self.host) {
                break;
            }
        }
        if self.rows.now() != before {
            self.settled = None;
        }
        for recipe in self.host.take_new_recipes() {
            rewrite::install_quantifier(self, recipe);
        }
    }

    /// Write what the host has done since the last call to the rows.
    fn flush(&mut self) {
        let pending = self.host.take_pending();
        if self.rows.is_in_step(&self.host) && pending.has_no_rows(&self.host) {
            // Only fresh values, which have no row: lent rows stay lent.
            return;
        }
        for n in pending.arities(&self.host) {
            self.ensure_arity(n);
        }
        let (host, rows) = (&mut self.host, self.rows.to_mut());
        rows.absorb(host);
        let mut row = Vec::new();
        for (id, generation) in pending.nodes {
            if let Some(table) = host.row(id, &mut row) {
                row.push(id);
                if let Table::App(_) = table {
                    row.push(Id(generation.0));
                }
                rows.insert(host, table, &row);
            }
        }
        rows.absorb(host);
        for (key, generation) in pending.shallower {
            let args = key.iter().skip(2).map(|&arg| host.find(arg));
            let key: SmallVec<[Id; 8]> = key[..2].iter().copied().chain(args).collect();
            rows.built_again(host, &key, generation);
        }
        for (id, value) in pending.values {
            rows.insert(host, Table::Value, &[id, Id(value.0)]);
        }
    }

    /// Run the rules of `phase` once, at every match new since their last run,
    /// and take the results in. Returns the time spent running.
    fn run_once(&mut self, phase: Phase) -> Duration {
        let start = Instant::now();
        let matches = self.rows.to_mut().search(phase);
        let mut new = Vec::new();
        let rows = &*self.rows;
        for (effects, words) in matches.iter() {
            for effect in effects {
                match effect {
                    Effect::Union(a, b) => {
                        self.host.union(a.of(words), b.of(words));
                    }
                    Effect::Insert(table, terms) => {
                        new.push((*table, terms.iter().map(|t| t.of(words)).collect()));
                    }
                    Effect::Run(action, terms) => {
                        let args: SmallVec<[Id; 16]> = terms.iter().map(|t| t.of(words)).collect();
                        let mut act = Action {
                            host: &mut self.host,
                            rows,
                            new: &mut new,
                        };
                        matches.action(*action)(&mut act, &args);
                    }
                }
            }
        }
        if !new.is_empty() {
            let rows = self.rows.to_mut();
            for (table, row) in new {
                rows.insert(&mut self.host, table, &row);
            }
            self.settled = None;
        }
        start.elapsed()
    }

    /// Run the rules up to `level` until nothing changes or the facts contradict each
    /// other, from which everything follows.
    ///
    /// There is no limit on iterations or terms: a finite propagation, however
    /// long, is run to its end, so a graph recorded as settled is at a fixpoint.
    /// Matching loops end at one too, by [`rewrite::MAX_GENERATION`].
    pub(crate) fn saturate(&mut self, level: Level) -> Saturation {
        let mut log = Saturation::default();
        if self.is_settled(level) {
            return log;
        }
        let start = Instant::now();
        self.rebuild();
        log.first_rebuild = start.elapsed();
        self.run_phases(level, &mut log);
        self.settled = Some(level);
        log
    }

    /// Whether [`Self::saturate`] at `level` would change nothing.
    pub(crate) fn is_settled(&self, level: Level) -> bool {
        self.host.pending().is_empty() && self.settled.is_some_and(|l| l >= level)
    }

    fn run_phases(&mut self, level: Level, log: &mut Saturation) {
        loop {
            if self.is_inconsistent() {
                log.stopped_early = true;
                return;
            }
            if self.step(Phase::Reduce, log) {
                continue;
            }
            if level == Level::Reduced {
                return;
            }
            if self.step(Phase::Simplify, log) {
                continue;
            }
            if !self.step(Phase::Instantiate, log) {
                return;
            }
        }
    }

    /// Run the rules of `phase` once. Whether anything changed. Costs nothing if no row
    /// has changed since it last ran and no instance is waiting.
    fn step(&mut self, phase: Phase, log: &mut Saturation) -> bool {
        let start = Instant::now();
        let before = (self.rows.now(), self.host.absorbed().len());
        let mut took = Duration::ZERO;
        let runs = !self.rows.is_up_to_date(phase);
        if runs {
            took = self.run_once(phase);
            self.rebuild();
        }
        if phase == Phase::Instantiate {
            let retry = Instant::now();
            rewrite::retry_waiting(&mut self.builder());
            took += retry.elapsed();
            self.rebuild();
        }
        let changed = before != (self.rows.now(), self.host.absorbed().len());
        if runs || changed {
            log.iterations.push(Iteration {
                search_and_apply: took,
                rebuild: start.elapsed().saturating_sub(took),
                nodes: self.len(),
                classes: self.number_of_classes(),
            });
        }
        changed
    }
}
