//! The e-graph: egglog's relational engine (`egglog-bridge`) holding the terms,
//! and a host-side index of the same terms.
//!
//! Terms are rows ([`Table`]), so the verifier's rules are egglog rules: joins
//! evaluated semi-naively, each match found once, when the last of its rows
//! appears or changes. What is known about a class is a row too
//! ([`Table::Value`]), whose merge function is the lattice of
//! [`ClassValue`](crate::verify::analysis::ClassValue).
//!
//! The half that is not relational is [`Host`]: building terms, folding them (as
//! they are built, and again when an operand changes), and reading a class's terms
//! and value. See its module docs for how the two are kept equal.
//!
//! The rules are in [`crate::verify::rewrite`].

pub(crate) mod generation;
mod host;
mod provenance;
pub(crate) mod symbols;
mod tables;
#[cfg(test)]
mod tests;

use std::any::Any;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use egglog_bridge::{EGraph as Db, RuleId, UnionAction};
use egglog_core_relations::{
    ExecutionState, ExternalFunctionId, Offset, TableId, TaggedRowBuffer, Value, make_external_func,
};
use egglog_numeric_id::NumericId as _;

use crate::verify::analysis::ClassValue;
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::{rewrite, stats};
use crate::vmir::{Literal, Type};

pub(crate) use host::{FALSE, Host, Node, Rows, TRUE, op_code, op_of};
use provenance::Provenance;
use symbols::{Head, Symbols};
pub(crate) use tables::{DbRows, Rule, StateRows, Table, Term};
use tables::{Tables, Trace};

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

/// What a rule's action can reach: the host, lent to the run.
///
/// egglog calls an action through a shared `Fn`, registered once per database
/// and shared by its clones, and hands it nothing of ours but a shared reference
/// to this. Hence the lock: it is how an action gets its `&mut Host`. A run has
/// one thread (`Db::new(1)`), so nobody ever waits for it.
///
/// Actions write to the host directly, not to a buffer applied after the run,
/// because later ones of the same run rely on what earlier ones wrote: the
/// [`Pending`](host::Pending) terms, so that two matches building one term get
/// one id; [`Host::first_time`], so that one instance is built once; and the
/// unions and values, which the constructors fold by. The tables are the other
/// way around: an action reads them as the run found them ([`StateRows`]).
///
/// [`EGraph::run_once`] takes the host back when the run is over. Nothing can
/// still hold it: `Lent` is a local of that call, lent by reference, and an
/// action's lock ends with the action.
struct Lent {
    host: Mutex<Host>,
    tables: Arc<Tables>,
}

/// A rule's action at one match.
pub(crate) struct Action<'a, 'b> {
    pub(crate) host: &'a mut Host,
    tables: &'a Tables,
    state: &'a mut ExecutionState<'b>,
}

impl<'b> Action<'_, 'b> {
    /// Build terms, reading the tables as the run found them.
    pub(crate) fn builder(&mut self) -> Builder<'_, StateRows<'_, 'b>> {
        Builder {
            host: self.host,
            rows: StateRows {
                state: self.state,
                tables: self.tables,
            },
        }
    }

    /// Add a row to a table that holds no terms.
    pub(crate) fn insert(&mut self, table: Table, row: &[Id]) {
        self.tables.insert(self.state, table, row);
        self.host.trace(|p| p.inserted(table, row));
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

/// See the module docs.
#[derive(Clone)]
pub(crate) struct EGraph {
    db: Db,
    host: Host,
    tables: Arc<Tables>,
    /// The installed rules, by [`Phase`].
    rules: [Vec<RuleId>; 3],
    prims: Arc<rewrite::Prims>,
    /// How much of egglog's union-find log the host has seen.
    unions_seen: usize,
    /// How far the rules have been run on exactly this graph. `None` once
    /// anything was added since.
    settled: Option<Level>,
    /// The structural rules left out (`rewrite.drop_rules`).
    dropped: Arc<[String]>,
}

/// egglog's union-find, the first table of its database. Its rows are an
/// append-only log: an id that stopped being a root, and a class it is in.
fn union_find() -> TableId {
    TableId::from_usize(0)
}

/// The arguments of a primitive, as many as it takes.
pub(crate) fn words<const N: usize>(args: &[Value]) -> [u32; N] {
    let args: &[Value; N] = args.try_into().expect("a primitive's arguments");
    args.map(|v| v.rep())
}

/// Register a pure function of symbols and classes for use in rules.
pub(crate) fn primitive(
    db: &mut Db,
    f: impl Fn(&[Value]) -> Option<u32> + Clone + Send + Sync + 'static,
) -> ExternalFunctionId {
    db.register_external_func(Box::new(make_external_func(
        move |_: &mut ExecutionState, args: &[Value]| f(args).map(Value::new),
    )))
}

/// Register an action for use in rules.
pub(crate) fn action(
    db: &mut Db,
    f: impl Fn(&mut Action<'_, '_>, &[Id]) + Clone + Send + Sync + 'static,
) -> ExternalFunctionId {
    db.register_external_func(Box::new(make_external_func(
        move |state: &mut ExecutionState, args: &[Value]| {
            let lent: &Lent = state
                .external_context()
                .and_then(|c| (c as &dyn Any).downcast_ref())
                .expect("rules with actions run through `EGraph::run_once`");
            let mut host = lent.host.lock().expect("an earlier action panicked");
            let mut args: smallvec::SmallVec<[Id; 16]> = args.iter().map(|&v| v.into()).collect();
            host.trace(|p| {
                let this_match = args.pop().expect("a traced action is given its match");
                p.because_matched(this_match.index());
            });
            let mut action = Action {
                host: &mut host,
                tables: &lent.tables,
                state,
            };
            f(&mut action, &args);
            host.trace(|p| p.because_stated());
            Some(Value::new(0))
        },
    )))
}

/// Register the action that tells the log of a match ([`Trace::matched`]).
pub(crate) fn trace_action(db: &mut Db) -> ExternalFunctionId {
    db.register_external_func(Box::new(make_external_func(
        |state: &mut ExecutionState, args: &[Value]| {
            let lent: &Lent = state
                .external_context()
                .and_then(|c| (c as &dyn Any).downcast_ref())
                .expect("rules with actions run through `EGraph::run_once`");
            let mut host = lent.host.lock().expect("an earlier action panicked");
            let args: Vec<Id> = args.iter().map(|&v| v.into()).collect();
            let provenance = host.provenance.as_mut().expect("the graph is traced");
            Some(Id::from(provenance.matched(&args)).into())
        },
    )))
}

impl EGraph {
    /// A graph of nothing but the builtin literals, under the structural rules
    /// except those in `dropped`.
    pub(crate) fn new(symbols: Arc<Symbols>, dropped: &[String]) -> Self {
        Self::with_provenance(symbols, dropped, provenance::enabled())
    }

    /// [`Self::new`], recording which rule triggered which if `traced`.
    fn with_provenance(symbols: Arc<Symbols>, dropped: &[String], traced: bool) -> Self {
        // One thread: the order of matches, and so every id, is a function of
        // the input.
        let mut db = Db::new(1);
        let prims = Arc::new(rewrite::Prims::register(&mut db, &symbols));
        let tables = Arc::new(Tables::new(&mut db, prims.merge_values, prims.min));
        let mut graph = Self {
            db,
            host: Host::new(symbols, traced.then(|| Box::new(Provenance::new()))),
            tables,
            rules: Default::default(),
            prims,
            unions_seen: 0,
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

    /// Install a rule, unless it is dropped. `body` states its atoms and actions.
    pub(crate) fn rule(&mut self, phase: Phase, name: &str, body: impl FnOnce(&mut Rule<'_>)) {
        if self.dropped.iter().any(|d| d == name) {
            return;
        }
        let trace = self.host.provenance.as_mut().map(|provenance| Trace {
            provenance,
            matched: self.prims.matched,
            name,
            atoms: Vec::new(),
        });
        let mut rule = Rule::new(&mut self.db, &self.tables, name, trace);
        body(&mut rule);
        let id = rule.build();
        self.rules[phase as usize].push(id);
        self.settled = None;
    }

    /// [`Host::state_as`].
    pub(crate) fn state_as(&mut self, quantifier: RecipeId, recipe: RecipeId) -> Option<RecipeId> {
        self.host.state_as(quantifier, recipe)
    }

    /// Make sure applications to `n` arguments have their tables, and with them
    /// the rules that are stated per number of arguments.
    pub(crate) fn ensure_arity(&mut self, n: usize) {
        if !self.tables.has(Table::App(n)) {
            let tables = Arc::make_mut(&mut self.tables);
            tables.create(&mut self.db, Table::App(n));
            tables.create(&mut self.db, Table::Depth(n));
            rewrite::install_arity(self, n);
        }
    }

    /// Add a row to a table that holds no terms.
    pub(crate) fn insert(&mut self, table: Table, row: &[Id]) {
        self.host.trace(|p| p.inserted(table, row));
        let tables = &self.tables;
        self.db
            .with_execution_state(None, |state| tables.insert(state, table, row));
        self.db.flush_updates_no_rebuild();
        self.settled = None;
    }

    /// State that the address functions `funcs` are injective.
    pub(crate) fn mark_injective(&mut self, funcs: impl IntoIterator<Item = FuncId>) {
        for f in funcs {
            let head = self.symbols().head(Head::Func(f));
            self.insert(Table::Address, &[Id(head.0), Id(0)]);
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

    /// How many terms `id`'s class was built as.
    pub(crate) fn class_len(&self, id: Id) -> usize {
        self.host.members(id).count()
    }

    /// The distinct `ite`s of `id`'s class, children canonical.
    pub(crate) fn ites(&self, id: Id) -> Vec<[Id; 3]> {
        let mut seen = crate::dhash::HashSet::default();
        self.members(id)
            .filter_map(|node| match node {
                Node::Ite(parts) => Some(parts.map(|c| self.find(c))),
                _ => None,
            })
            .filter(|&parts| seen.insert(parts))
            .collect()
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
        let rows = DbRows {
            db: &self.db,
            tables: &self.tables,
        };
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
        self.host.peek(&rows, node)
    }

    // ---- Writing --------------------------------------------------------------

    /// Build terms directly with the [`Host`]'s constructors.
    pub(crate) fn builder(&mut self) -> Builder<'_, DbRows<'_>> {
        Builder {
            host: &mut self.host,
            rows: DbRows {
                db: &self.db,
                tables: &self.tables,
            },
        }
    }

    pub(crate) fn add(&mut self, node: Symbolic) -> Id {
        self.builder().symbolic(&node)
    }

    /// Merge two classes. `false` if they were one already.
    pub(crate) fn union(&mut self, a: Id, b: Id) -> bool {
        self.host.union(a, b)
    }

    /// Bring everything up to date with the terms and unions added since the
    /// last call: folding, by the host, and congruence, by egglog. Each hands its
    /// changes to the other until neither has any the other has not seen.
    pub(crate) fn rebuild(&mut self) {
        loop {
            let Builder { host, rows } = self.builder();
            host.fold(&rows);
            self.stage_pending();
            let symbols = Arc::clone(self.symbols());
            self.host.trace(|p| p.apply(&symbols));
            let in_step = self.sync_unions();
            if in_step && self.host.pending().is_empty() {
                break;
            }
        }
        for recipe in self.host.take_new_recipes() {
            rewrite::install_quantifier(self, recipe);
        }
    }

    fn stage_pending(&mut self) {
        if self.host.pending().is_empty() {
            return;
        }
        self.settled = None;
        let mut rows = Vec::with_capacity(self.host.pending().nodes.len());
        let mut arities = Vec::new();
        for &(id, generation) in &self.host.pending().nodes {
            let mut row = Vec::with_capacity(6);
            if let Some(table) = self.host.row(id, &mut row) {
                if let Table::App(n) = table {
                    if !self.tables.has(table) && !arities.contains(&n) {
                        arities.push(n);
                    }
                    let mut depth = row.clone();
                    depth.push(Id(generation.0));
                    rows.push((Table::Depth(n), depth, Some(id)));
                }
                row.push(self.host.find(id));
                rows.push((table, row, Some(id)));
            }
        }
        for (key, &generation) in &self.host.pending().shallower {
            let mut row = key.to_vec();
            row.push(Id(generation.0));
            rows.push((Table::Depth(key.len() - 2), row, None));
        }
        for n in arities {
            self.ensure_arity(n);
        }
        self.trace_pending(&rows);
        let (host, tables) = (&self.host, &self.tables);
        let union = UnionAction::new(&self.db);
        self.db.with_execution_state(None, |state| {
            for (table, row, _) in &rows {
                tables.insert(state, *table, row);
            }
            for &[a, b] in &host.pending().unions {
                union.union(state, a.into(), b.into());
            }
            for &(id, value) in &host.pending().values {
                tables.insert(state, Table::Value, &[host.find(id), Id(value.0)]);
            }
        });
        self.host.clear_pending();
        self.db.flush_updates_no_rebuild();
    }

    /// Tell the log of the pending values and of `rows`, each with the new term it
    /// is of, or none if the term is only shallower.
    fn trace_pending(&mut self, rows: &[(Table, Vec<Id>, Option<Id>)]) {
        let Some(mut provenance) = self.host.provenance.take() else {
            return;
        };
        for (table, row, id) in rows {
            match id {
                Some(id) => provenance.term_row(*table, row, *id),
                None => provenance.shallower_row(*table, row),
            }
        }
        for &(id, value) in &self.host.pending().values {
            provenance.value_row(&[id, Id(value.0)]);
        }
        self.host.provenance = Some(provenance);
    }

    /// Rebuild egglog's tables if it has unions the host has not seen, and repeat
    /// them in the host. Whether there were none.
    fn sync_unions(&mut self) -> bool {
        if self.union_count() == self.unions_seen {
            return true;
        }
        self.db
            .rebuild_now()
            .unwrap_or_else(|e| panic!("egglog failed to rebuild: {e:?}"));
        let seen = self.unions_seen;
        let mut absorbed: Vec<[Id; 2]> = Vec::new();
        self.unions_seen = self.db.with_execution_state(None, |state| {
            let table = state.get_table(union_find());
            let new = table.updates_since(Offset::from_usize(seen));
            let mut rows = TaggedRowBuffer::new(table.spec().arity());
            let mut at = Offset::new(0);
            loop {
                let next = table.scan_bounded(new.as_ref(), at, 256, &mut rows);
                absorbed.extend(rows.iter().map(|(_, row)| [row[0].into(), row[1].into()]));
                rows.clear();
                match next {
                    Some(next) => at = next,
                    None => break table.len(),
                }
            }
        });
        for [a, b] in absorbed {
            self.host.trace(|p| p.because_absorbed(a));
            self.host.merge(a, b);
        }
        self.host.trace(|p| p.because_stated());
        self.settled = None;
        false
    }

    fn union_count(&self) -> usize {
        self.db
            .with_execution_state(None, |state| state.get_table(union_find()).len())
    }

    /// [`Self::run_rules`], logged if the graph is traced.
    fn run_once(&mut self, phase: Phase) -> (bool, Duration) {
        let (changed, took) = self.run_rules(phase);
        let scratch = self.is_scratch();
        self.host
            .trace(|p| provenance::log_pass(phase, scratch, changed, &p.end_pass()));
        (changed, took)
    }

    /// Run the rules of `phase` once, at every match new since their last run,
    /// and take the results in. Whether anything changed, and the time spent
    /// running.
    fn run_rules(&mut self, phase: Phase) -> (bool, Duration) {
        let start = Instant::now();
        self.host.trace(|p| p.begin_pass());
        let vacant = Host::vacant(Arc::clone(self.symbols()));
        let lent = Lent {
            host: Mutex::new(std::mem::replace(&mut self.host, vacant)),
            tables: Arc::clone(&self.tables),
        };
        let report = self
            .db
            .run_rules_no_rebuild(&self.rules[phase as usize], Some(&lent))
            .unwrap_or_else(|e| panic!("egglog failed to run the {phase:?} rules: {e:?}"));
        self.host = lent.host.into_inner().expect("an action panicked");
        stats::bump(|s| s.note_rules(&report));
        let changed = report.changed() || !self.host.pending().is_empty();
        let took = start.elapsed();
        self.rebuild();
        (changed, took)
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

    fn step(&mut self, phase: Phase, log: &mut Saturation) -> bool {
        let start = Instant::now();
        let (mut changed, mut took) = self.run_once(phase);
        if phase == Phase::Instantiate {
            let retry = Instant::now();
            self.host.trace(|p| p.because_retried());
            rewrite::retry_waiting(&mut self.builder());
            self.host.trace(|p| p.because_stated());
            changed |= !self.host.pending().is_empty();
            took += retry.elapsed();
            self.rebuild();
        }
        log.iterations.push(Iteration {
            search_and_apply: took,
            rebuild: start.elapsed().saturating_sub(took),
            nodes: self.len(),
            classes: self.number_of_classes(),
        });
        changed
    }
}
