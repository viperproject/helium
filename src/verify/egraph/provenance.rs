//! `HELIUM_RULE_LOG=<path>`: which rule triggered which, appended to `<path>` as
//! one JSON object per run of a [`Phase`]. `tools/rule_combos.py` finds the rules
//! worth fusing in it.
//!
//! A rule matches when the last of the rows it joins appears or changes. So the
//! question which rule triggered a match is the question who wrote that row. A
//! rule can have written it in three ways: it inserted the row, or built its term;
//! it merged two classes, which rewrote the row; or its merge made two terms
//! congruent, whose merge rewrote the row. Folding ([`Host::fold`](super::Host))
//! counts for the rule that changed the operand; if several changed its class in one
//! pass, for the last of them.
//!
//! egglog keeps none of this, so [`Mirror`] repeats its tables with a [`Cause`]
//! for each row. A traced rule has one more action, before its own: it is given
//! the rows of the match and looks up their causes. It numbers the match, and the
//! other actions are given that number, so that what they do is counted for the
//! match.
//!
//! A line of the log, for a pass in which `proj` matched once:
//!
//! ```json
//! {"schema": 1, "file": "a.vpr", "phase": "Reduce", "scratch": false, "changed": false,
//!  "matches": [{"rule": "proj", "from": [["accessor", "App"], ["accessor", "Field"]],
//!               "effect": "nothing", "count": 1}]}
//! ```
//!
//! `from` are the triggers, each with the table of the row it wrote. `changed` is
//! `false` for the pass that shows that a phase is at its fixpoint.
//!
//! All of it exists only while tracing. It costs time, so a traced run says
//! nothing about how long a rule takes.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write as _;
use std::sync::{Arc, Mutex, OnceLock};

use super::generation::GenerationId;
use super::symbols::{Symbols, ValueId};
use super::{Id, Phase, Table};
use crate::dhash::HashMap;
use crate::verify::smt_rung::log;

/// Bump when a field changes meaning or goes away.
const SCHEMA: u64 = 1;

fn sink() -> Option<&'static Mutex<File>> {
    static SINK: OnceLock<Option<Mutex<File>>> = OnceLock::new();
    SINK.get_or_init(|| log::open("HELIUM_RULE_LOG")).as_ref()
}

/// Whether the rules are logged.
pub(super) fn enabled() -> bool {
    sink().is_some()
}

/// A rule by its name: rules of one name (one per number of arguments, one per
/// quantifier) are one rule here.
type RuleName = u16;

/// Not a rule: what the verifier states.
const INPUT: RuleName = 0;
/// Not an egglog rule: matches whose guard became true
/// ([`retry_waiting`](crate::verify::rewrite::retry_waiting)).
const RETRY: RuleName = 1;

/// Who did something, and in which run of a phase.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cause {
    rule: RuleName,
    pass: u32,
}

/// What a match did.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Effect {
    /// Nothing that was not there already, or nothing yet: a quantifier match can
    /// wait for its guard.
    Nothing,
    /// Only rows of tables that hold no terms, such as [`Table::Wanted`].
    Rows,
    /// A term, a merge or a value.
    Facts,
}

impl Effect {
    fn name(self) -> &'static str {
        match self {
            Effect::Nothing => "nothing",
            Effect::Rows => "rows",
            Effect::Facts => "facts",
        }
    }
}

#[derive(Clone)]
struct Match {
    rule: RuleName,
    /// Who wrote the newest of the rows matched, and in which table. Several, if
    /// several were written in the same pass.
    triggers: Vec<(RuleName, Table)>,
    effect: Effect,
}

/// What the tracing action of a rule is given: the rows of its atoms, the pairs
/// it merges and the rows it inserts, one after the other.
struct Shape {
    rule: RuleName,
    atoms: Vec<Table>,
    unions: usize,
    inserts: Vec<Table>,
}

#[derive(Clone)]
enum Change {
    Row(Table, Box<[Id]>),
    Union(Id, Id),
}

/// A change to the tables that egglog has not made yet.
#[derive(Clone)]
struct Event {
    change: Change,
    cause: Cause,
    by: Option<usize>,
}

/// See the module docs.
#[derive(Clone)]
pub(super) struct Provenance {
    names: Vec<Arc<str>>,
    shapes: Vec<Arc<Shape>>,
    pass: u32,
    /// Who is changing the graph at the moment, and at which match.
    now: Cause,
    at: Option<usize>,
    /// Per term, who built it.
    built: Vec<Cause>,
    /// Per term, who last changed its class.
    changed: Vec<Cause>,
    /// Who built an application again, by the key of its [`Table::Depth`] row.
    shallower: HashMap<Box<[Id]>, Cause>,
    events: Vec<Event>,
    mirror: Mirror,
    /// The matches of the pass that is running.
    matches: Vec<Match>,
}

impl Provenance {
    pub(super) fn new() -> Self {
        Self {
            names: vec!["input".into(), "forall-retry".into()],
            shapes: Vec::new(),
            pass: 0,
            now: Cause {
                rule: INPUT,
                pass: 0,
            },
            at: None,
            built: Vec::new(),
            changed: Vec::new(),
            shallower: HashMap::default(),
            events: Vec::new(),
            mirror: Mirror::default(),
            matches: Vec::new(),
        }
    }

    /// The number a rule's tracing action names it by.
    pub(super) fn add_rule(
        &mut self,
        name: &str,
        atoms: Vec<Table>,
        unions: usize,
        inserts: Vec<Table>,
    ) -> u32 {
        let rule = self.names.iter().position(|n| &**n == name);
        let rule = rule.unwrap_or_else(|| {
            self.names.push(name.into());
            self.names.len() - 1
        });
        self.shapes.push(Arc::new(Shape {
            rule: rule as RuleName,
            atoms,
            unions,
            inserts,
        }));
        (self.shapes.len() - 1) as u32
    }

    // ---- What the graph reports ---------------------------------------------------

    /// The terms are numbered as they are built.
    pub(super) fn built(&mut self) {
        self.built.push(self.now);
        self.changed.push(self.now);
        self.did(Effect::Facts);
    }

    pub(super) fn built_again(&mut self, key: &[Id]) {
        self.shallower.insert(key.into(), self.now);
        self.did(Effect::Rows);
    }

    pub(super) fn class_changed(&mut self, id: Id) {
        self.changed[id.index()] = self.now;
    }

    pub(super) fn union(&mut self, a: Id, b: Id) {
        self.did(Effect::Facts);
        self.event(Change::Union(a, b), self.now, self.at);
    }

    pub(super) fn refined(&mut self) {
        self.did(Effect::Facts);
    }

    /// A row of a table that holds no terms.
    pub(super) fn inserted(&mut self, table: Table, row: &[Id]) {
        self.event(Change::Row(table, row.into()), self.now, self.at);
    }

    /// The row the term `id` is stored as, or its generation.
    pub(super) fn term_row(&mut self, table: Table, row: &[Id], id: Id) {
        self.event(Change::Row(table, row.into()), self.built[id.index()], None);
    }

    pub(super) fn shallower_row(&mut self, table: Table, row: &[Id]) {
        let cause = self.shallower[&row[..row.len() - 1]];
        self.event(Change::Row(table, row.into()), cause, None);
    }

    pub(super) fn value_row(&mut self, row: &[Id]) {
        let cause = self.changed[row[0].index()];
        self.event(Change::Row(Table::Value, row.into()), cause, None);
    }

    fn did(&mut self, effect: Effect) {
        if let Some(at) = self.at {
            let m = &mut self.matches[at];
            m.effect = m.effect.max(effect);
        }
    }

    fn event(&mut self, change: Change, cause: Cause, by: Option<usize>) {
        self.events.push(Event { change, cause, by });
    }

    /// egglog has been told of everything pending: repeat it in the mirror.
    pub(super) fn apply(&mut self, symbols: &Symbols) {
        self.shallower.clear();
        for Event { change, cause, by } in std::mem::take(&mut self.events) {
            let (done, effect) = match change {
                Change::Row(table, row) => {
                    (self.mirror.insert(symbols, table, row, cause), Effect::Rows)
                }
                Change::Union(a, b) => (self.mirror.union(symbols, a, b, cause), Effect::Facts),
            };
            if let (true, Some(by)) = (done, by) {
                let m = &mut self.matches[by];
                m.effect = m.effect.max(effect);
            }
        }
    }

    // ---- Whose doing it is --------------------------------------------------------

    /// What happens from here on follows from the last change to `id`'s class.
    pub(super) fn because_changed(&mut self, id: Id) {
        self.now = self.changed[id.index()];
    }

    /// What happens from here on follows from the merge that absorbed `gone`.
    pub(super) fn because_absorbed(&mut self, gone: Id) {
        self.now = self.mirror.absorbed[&gone];
    }

    pub(super) fn because_retried(&mut self) {
        self.now = Cause {
            rule: RETRY,
            pass: self.pass,
        };
    }

    /// What happens from here on is the verifier's doing.
    pub(super) fn because_stated(&mut self) {
        self.at = None;
        self.now = Cause {
            rule: INPUT,
            pass: self.pass,
        };
    }

    /// What happens from here on is what the match `at` does.
    pub(super) fn because_matched(&mut self, at: usize) {
        self.at = Some(at);
        self.now = Cause {
            rule: self.matches[at].rule,
            pass: self.pass,
        };
    }

    // ---- Runs ---------------------------------------------------------------------

    pub(super) fn begin_pass(&mut self) {
        self.pass += 1;
    }

    /// The tracing action. Returns the number of the match.
    pub(super) fn matched(&mut self, args: &[Id]) -> usize {
        let shape = Arc::clone(&self.shapes[args[0].index()]);
        let mut rest = &args[1..];
        let mut next = |n: usize| {
            let (row, after) = rest.split_at(n);
            rest = after;
            row
        };
        let mut newest = 0;
        let mut triggers = Vec::new();
        for &table in &shape.atoms {
            let row = next(table.columns().len());
            let cause = (self.mirror)
                .cause(table, &row[..row.len() - 1])
                .unwrap_or_else(|| panic!("the mirror lacks the row {row:?} of {table:?}"));
            if cause.pass > newest {
                newest = cause.pass;
                triggers.clear();
            }
            if cause.pass == newest {
                triggers.push((cause.rule, table));
            }
        }
        triggers.sort();
        triggers.dedup();
        let at = self.matches.len();
        self.matches.push(Match {
            rule: shape.rule,
            triggers,
            effect: Effect::Nothing,
        });
        let cause = Cause {
            rule: shape.rule,
            pass: self.pass,
        };
        for _ in 0..shape.unions {
            let pair = next(2);
            self.event(Change::Union(pair[0], pair[1]), cause, Some(at));
        }
        for &table in &shape.inserts {
            let row = next(table.columns().len());
            self.event(Change::Row(table, row.into()), cause, Some(at));
        }
        at
    }

    /// The run is over and the graph rebuilt. Returns its matches: rule, triggers,
    /// effect, and how many there were.
    pub(super) fn end_pass(&mut self) -> Vec<Matches> {
        let mut counts = BTreeMap::new();
        for m in self.matches.drain(..) {
            *counts.entry((m.rule, m.triggers, m.effect)).or_insert(0) += 1;
        }
        let name = |rule: RuleName| Arc::clone(&self.names[rule as usize]);
        counts
            .into_iter()
            .map(|((rule, triggers, effect), count)| Matches {
                rule: name(rule),
                triggers: triggers.iter().map(|&(r, t)| (name(r), t)).collect(),
                effect,
                count,
            })
            .collect()
    }
}

/// Matches of one rule that had the same triggers and the same effect.
#[derive(Debug)]
pub(super) struct Matches {
    pub(super) rule: Arc<str>,
    pub(super) triggers: Vec<(Arc<str>, Table)>,
    pub(super) effect: Effect,
    pub(super) count: u64,
}

/// Append one run of `phase` to the log. One `write`, so that several `verify`
/// processes may share a log.
pub(super) fn log_pass(phase: Phase, scratch: bool, changed: bool, matches: &[Matches]) {
    let Some(sink) = sink() else { return };
    let matches: Vec<_> = matches
        .iter()
        .map(|m| {
            let from: Vec<_> = (m.triggers.iter())
                .map(|(rule, table)| (&**rule, table.name()))
                .collect();
            serde_json::json!({
                "rule": &*m.rule,
                "from": from,
                "effect": m.effect.name(),
                "count": m.count,
            })
        })
        .collect();
    let line = serde_json::json!({
        "schema": SCHEMA,
        "file": log::current_file(),
        "phase": format!("{phase:?}"),
        "scratch": scratch,
        "changed": changed,
        "matches": matches,
    });
    sink.lock()
        .expect("a writer panicked")
        .write_all(format!("{line}\n").as_bytes())
        .unwrap_or_else(|e| panic!("HELIUM_RULE_LOG: {e}"));
}

#[derive(Clone)]
struct Row {
    table: Table,
    /// The key, then the output.
    cells: Box<[Id]>,
    cause: Cause,
}

/// egglog's tables, with who last wrote each row.
#[derive(Clone, Default)]
struct Mirror {
    /// The class an id was absorbed by, for ids that are not roots.
    parent: HashMap<Id, Id>,
    /// Whose merge absorbed an id.
    absorbed: HashMap<Id, Cause>,
    /// `None`: merged into another row.
    rows: Vec<Option<Row>>,
    index: HashMap<(Table, Box<[Id]>), usize>,
    /// The rows a root occurs in.
    uses: HashMap<Id, Vec<usize>>,
}

impl Mirror {
    fn find(&self, mut id: Id) -> Id {
        while let Some(&up) = self.parent.get(&id) {
            id = up;
        }
        id
    }

    fn cause(&self, table: Table, key: &[Id]) -> Option<Cause> {
        let at = *self.index.get(&(table, key.into()))?;
        Some(self.rows[at].as_ref().expect("indexed rows are live").cause)
    }

    /// Whether that changed anything.
    fn insert(&mut self, symbols: &Symbols, table: Table, mut cells: Box<[Id]>, by: Cause) -> bool {
        for (cell, class) in cells.iter_mut().zip(table.columns()) {
            if class {
                *cell = self.find(*cell);
            }
        }
        let row = Row {
            table,
            cells,
            cause: by,
        };
        let at = self.rows.len();
        self.rows.push(None);
        let mut merges = Vec::new();
        let changed = self.put(symbols, at, row, by, &mut merges);
        self.close(symbols, merges, by);
        changed
    }

    /// Whether they were two classes.
    fn union(&mut self, symbols: &Symbols, a: Id, b: Id, by: Cause) -> bool {
        let changed = self.find(a) != self.find(b);
        self.close(symbols, vec![[a, b]], by);
        changed
    }

    /// Merge the pairs, and every two terms that become congruent.
    fn close(&mut self, symbols: &Symbols, mut merges: Vec<[Id; 2]>, by: Cause) {
        while let Some([a, b]) = merges.pop() {
            let (a, b) = (self.find(a), self.find(b));
            if a == b {
                continue;
            }
            // As in egglog's union-find.
            let (keep, gone) = (a.min(b), a.max(b));
            self.parent.insert(gone, keep);
            self.absorbed.insert(gone, by);
            for at in self.uses.remove(&gone).unwrap_or_default() {
                let Some(mut row) = self.rows[at].take() else {
                    continue;
                };
                let (_, key) = row.cells.split_last().expect("a row has an output");
                self.index.remove(&(row.table, key.into()));
                for (cell, class) in row.cells.iter_mut().zip(row.table.columns()) {
                    if class && *cell == gone {
                        *cell = keep;
                    }
                }
                row.cause = by;
                self.put(symbols, at, row, by, &mut merges);
            }
        }
    }

    /// Store `row` as row `at`, or merge it into the row that has its key. Whether
    /// that changed anything.
    fn put(
        &mut self,
        symbols: &Symbols,
        at: usize,
        row: Row,
        by: Cause,
        merges: &mut Vec<[Id; 2]>,
    ) -> bool {
        let (&out, key) = row.cells.split_last().expect("a row has an output");
        let columns = row.table.columns();
        let Some(&there) = self.index.get(&(row.table, key.into())) else {
            for (i, &cell) in row.cells.iter().enumerate() {
                if columns[i] {
                    let uses = self.uses.entry(cell).or_default();
                    if uses.last() != Some(&at) {
                        uses.push(at);
                    }
                }
            }
            self.index.insert((row.table, key.into()), at);
            self.rows[at] = Some(row);
            return true;
        };
        let other = self.rows[there].as_mut().expect("indexed rows are live");
        let old = other.cells.last_mut().expect("a row has an output");
        if *old == out {
            return false;
        }
        if columns[columns.len() - 1] {
            merges.push([*old, out]);
            return true;
        }
        let merged = match row.table {
            Table::Value => Id(symbols.merge(ValueId(old.0), ValueId(out.0)).0),
            Table::Depth(_) => Id(symbols
                .generation_min(GenerationId(old.0), GenerationId(out.0))
                .0),
            _ => *old,
        };
        let changed = merged != *old;
        if changed {
            *old = merged;
            other.cause = by;
        }
        changed
    }
}
