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

mod cow_db;
pub(crate) mod generation;
mod host;
pub(crate) mod symbols;
mod tables;
#[cfg(test)]
pub(crate) mod tests;

use std::any::Any;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use egglog_bridge::{EGraph as Db, RuleId, UnionAction};
use egglog_core_relations::{ExecutionState, ExternalFunctionId, Value, make_external_func};
use egglog_numeric_id::NumericId as _;

use crate::verify::analysis::ClassValue;
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::{rewrite, stats};
use crate::vmir::{Literal, Polarity, Type};

use cow_db::CowDb;
pub(crate) use host::{Answer, FALSE, Host, Node, Rows, TRUE, op_code, op_of};
use symbols::{Head, HeadId, Symbols};
use tables::Tables;
pub(crate) use tables::{DbRows, Rule, StateRows, Table, Term};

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
    /// What follows from the terms that are there: no [`Phase::Instantiate`].
    Simplified,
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
/// one id; [`Host::taken_at`], so that one instance is built once; and the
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

/// See the module docs. `'b` is how long its database is lent to it ([`EGraph::lend`]). A
/// graph with a database of its own can be `'static`.
#[derive(Clone)]
pub(crate) struct EGraph<'b> {
    db: CowDb<'b>,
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
            let args: smallvec::SmallVec<[Id; 16]> = args.iter().map(|&v| v.into()).collect();
            let mut action = Action {
                host: &mut host,
                tables: &lent.tables,
                state,
            };
            f(&mut action, &args);
            Some(Value::new(0))
        },
    )))
}

impl<'b> EGraph<'b> {
    /// A graph of nothing but the builtin literals, under the structural rules
    /// except those in `dropped`.
    pub(crate) fn new(symbols: Arc<Symbols>, dropped: &[String]) -> Self {
        // One thread: the order of matches, and so every id, is a function of
        // the input.
        let mut db = Db::new(1);
        let prims = Arc::new(rewrite::Prims::register(&mut db, &symbols));
        let tables = Arc::new(Tables::new(&mut db, prims.merge_values, prims.min));
        let mut graph = Self {
            db: CowDb::new(db),
            host: Host::new(symbols),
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
        let mut rule = Rule::new(self.db.to_mut(), &self.tables, name);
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
            tables.create(self.db.to_mut(), Table::App(n));
            tables.create(self.db.to_mut(), Table::Depth(n));
            rewrite::install_arity(self, n);
        }
    }

    /// Add a row to a table that holds no terms.
    pub(crate) fn insert(&mut self, table: Table, row: &[Id]) {
        let tables = &self.tables;
        let db = self.db.to_mut();
        db.with_execution_state(None, |state| tables.insert(state, table, row));
        db.flush_updates_no_rebuild();
        self.settled = None;
    }

    /// State that the functions `funcs` read value maps.
    pub(crate) fn mark_map_reads(&mut self, funcs: impl IntoIterator<Item = FuncId>) {
        for f in funcs {
            let head = self.symbols().head(Head::Func(f));
            self.insert(Table::MapRead, &[Id(head.0), Id(0)]);
        }
    }

    // ---- Reading ------------------------------------------------------------

    /// The quantifiers stated about functions, also where the graph has no call of them:
    /// [`install_function_axiom`](rewrite::install_function_axiom) and
    /// [`install_definition`](rewrite::install_definition).
    pub(crate) fn stated_axioms(&self) -> Vec<(FuncId, RecipeId)> {
        let head = |id: Id| self.symbols().head_of(HeadId(id.0));
        let function = |id| match head(id) {
            Head::Func(f) => f,
            _ => panic!("an axiom is stated about a function"),
        };
        let mut axioms = Vec::new();
        self.tables.for_each(&self.db, Table::Axiom, |row| {
            axioms.push((function(row[0]), RecipeId(row[2].index())));
        });
        self.tables.for_each(&self.db, Table::Definition, |row| {
            let Head::Forall(quantifier) = head(row[1]) else {
                panic!("a definition is a quantifier");
            };
            axioms.push((function(row[0]), quantifier));
        });
        axioms
    }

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

    /// A graph that holds what this one does. It reads this one's tables and copies them
    /// only when it changes them; the index of the terms is copied at once.
    pub(crate) fn lend(&self) -> EGraph<'_> {
        EGraph {
            db: self.db.lend(),
            host: self.host.clone(),
            tables: Arc::clone(&self.tables),
            rules: self.rules.clone(),
            prims: Arc::clone(&self.prims),
            unions_seen: self.unions_seen,
            settled: self.settled,
            dropped: Arc::clone(&self.dropped),
        }
    }

    /// This graph, with tables of its own: they are copied if they are lent.
    pub(crate) fn into_owned(self) -> EGraph<'static> {
        EGraph {
            db: self.db.into_owned(),
            host: self.host,
            tables: self.tables,
            rules: self.rules,
            prims: self.prims,
            unions_seen: self.unions_seen,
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
        self.db.is_lent()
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

    /// What folding says about `goal` where every literal of `path` holds
    /// ([`Host::decide`]). Nothing stays in the graph.
    pub(crate) fn decide(&mut self, path: &[(Id, Polarity)], goal: Id) -> Option<Answer> {
        self.rebuild();
        let positive = |&(id, p)| (id, p == Polarity::Positive);
        let path: Vec<_> = path.iter().map(positive).collect();
        let Builder { host, rows } = self.builder();
        host.decide(&rows, &path, goal)
    }

    /// Bring everything up to date with the terms and unions added since the
    /// last call: folding, by the host, and congruence, by egglog. Each hands its
    /// changes to the other until neither has any the other has not seen.
    pub(crate) fn rebuild(&mut self) {
        loop {
            let Builder { host, rows } = self.builder();
            host.fold(&rows);
            self.stage_pending();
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
                    rows.push((Table::Depth(n), depth));
                }
                row.push(self.host.find(id));
                rows.push((table, row));
            }
        }
        for (key, &generation) in &self.host.pending().shallower {
            let mut row = key.to_vec();
            row.push(Id(generation.0));
            rows.push((Table::Depth(key.len() - 2), row));
        }
        let pending = self.host.pending();
        if rows.is_empty() && pending.unions.is_empty() && pending.values.is_empty() {
            // Only fresh values, which have no row: a lent database stays lent.
            self.host.clear_pending();
            return;
        }
        for n in arities {
            self.ensure_arity(n);
        }
        let (host, tables) = (&self.host, &self.tables);
        let db = self.db.to_mut();
        let union = UnionAction::new(db);
        db.with_execution_state(None, |state| {
            for (table, row) in &rows {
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
        db.flush_updates_no_rebuild();
    }

    /// Rebuild egglog's tables if it has unions the host has not seen, and repeat
    /// them in the host. Whether there were none.
    fn sync_unions(&mut self) -> bool {
        if self.db.union_count() == self.unions_seen {
            return true;
        }
        self.db
            .to_mut()
            .rebuild_now()
            .unwrap_or_else(|e| panic!("egglog failed to rebuild: {e:?}"));
        for [a, b] in self.db.unions_since(self.unions_seen) {
            self.host.merge(a.into(), b.into());
        }
        self.unions_seen = self.db.union_count();
        self.settled = None;
        false
    }

    /// Run the rules of `phase` once, at every match new since their last run,
    /// and take the results in. Whether anything changed, and the time spent
    /// running.
    fn run_once(&mut self, phase: Phase) -> (bool, Duration) {
        let start = Instant::now();
        let vacant = Host::vacant(Arc::clone(self.symbols()));
        let lent = Lent {
            host: Mutex::new(std::mem::replace(&mut self.host, vacant)),
            tables: Arc::clone(&self.tables),
        };
        let report = self
            .db
            .to_mut()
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
            if level == Level::Simplified {
                return;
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
            rewrite::retry_waiting(&mut self.builder());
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
