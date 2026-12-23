//! The egglog database behind an [`EGraph`](super::EGraph): its tables, reads of
//! them, and a small builder for rules over them.

use egglog_bridge::{
    ColumnTy, DefaultVal, EGraph as Db, FunctionConfig, FunctionId, MergeFn, QueryEntry,
    RuleBuilder, RuleId, TableAction,
};
use egglog_core_relations::{ExecutionState, ExternalFunctionId, Value};
use egglog_numeric_id::NumericId as _;

use super::Id;
use super::host::Rows;
use super::provenance::Provenance;

/// A table, by role. Every key column and value is an e-class unless noted;
/// heads, type lists and literals are interned
/// ([`Symbols`](super::symbols::Symbols)).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Table {
    /// `(op, l, r) -> class`.
    Bin,
    /// `(c, t, e) -> class`.
    Ite,
    /// `(x) -> class`.
    Cast,
    /// `(literal) -> class`.
    Lit,
    /// `(class) -> value`: what is known about it. No row: nothing.
    Value,
    /// `(projection, types, x) -> class`: the field as far as `x`'s terms show
    /// it, through constructors and `ite`s of them.
    Field,
    /// `(projection, types, x) -> 0`: somebody asks for that field.
    Wanted,
    /// `(function, its pre-token) -> definition` to unfold.
    Unfold,
    /// `(function, its pre-token) -> definition` whose postcondition to state.
    Post,
    /// `(function) -> its limited twin`.
    Twin,
    /// `(function) -> 0`: an address function.
    Address,
    /// `(head, types, args..) -> class`, one table per number of arguments.
    App(usize),
    /// `(head, types, args..) -> generation`, for every row of `App`: the
    /// [generation](super::generation) the application was built at, or was
    /// built at again where that was shallower, and the least of those of
    /// applications that became congruent. Unlike the generation of a class,
    /// merging it with another term does not change it.
    Depth(usize),
}

/// Every table that is not stated per number of arguments.
const FIXED: [Table; 11] = [
    Table::Bin,
    Table::Ite,
    Table::Cast,
    Table::Lit,
    Table::Value,
    Table::Field,
    Table::Wanted,
    Table::Unfold,
    Table::Post,
    Table::Twin,
    Table::Address,
];

impl Table {
    fn slot(self) -> usize {
        match self {
            Table::Bin => 0,
            Table::Ite => 1,
            Table::Cast => 2,
            Table::Lit => 3,
            Table::Value => 4,
            Table::Field => 5,
            Table::Wanted => 6,
            Table::Unfold => 7,
            Table::Post => 8,
            Table::Twin => 9,
            Table::Address => 10,
            Table::App(n) => FIXED.len() + 2 * n,
            Table::Depth(n) => FIXED.len() + 2 * n + 1,
        }
    }

    /// Its name, the same for every number of arguments.
    pub(super) fn name(self) -> String {
        match self {
            Table::App(_) => "App".into(),
            Table::Depth(_) => "Depth".into(),
            _ => format!("{self:?}"),
        }
    }

    /// Which columns are e-classes, the output column last; the others are
    /// interned symbols.
    pub(super) fn columns(self) -> Vec<bool> {
        match self {
            Table::Bin => vec![false, true, true, true],
            Table::Ite => vec![true; 4],
            Table::Cast => vec![true; 2],
            Table::Lit => vec![false, true],
            Table::Value => vec![true, false],
            Table::Field => vec![false, false, true, true],
            Table::Wanted => vec![false, false, true, false],
            Table::Unfold | Table::Post => vec![false; 3],
            Table::Twin | Table::Address => vec![false; 2],
            Table::App(n) => {
                let mut cols = vec![false; 2];
                cols.resize(n + 3, true);
                cols
            }
            Table::Depth(n) => {
                let mut cols = vec![false; 2];
                cols.resize(n + 2, true);
                cols.push(false);
                cols
            }
        }
    }
}

/// The tables an e-graph has created, with the handles to read and write them.
#[derive(Clone)]
pub(super) struct Tables {
    /// The type of a symbol column.
    symbol: ColumnTy,
    merge_values: ExternalFunctionId,
    min: ExternalFunctionId,
    slots: Vec<Option<(FunctionId, TableAction)>>,
}

impl Tables {
    /// `merge_values` merges two class values, `min` two generations.
    pub(super) fn new(
        db: &mut Db,
        merge_values: ExternalFunctionId,
        min: ExternalFunctionId,
    ) -> Self {
        let symbol = ColumnTy::Base(db.base_values_mut().register_type::<u32>());
        let mut tables = Self {
            symbol,
            merge_values,
            min,
            slots: Vec::new(),
        };
        for table in FIXED {
            tables.create(db, table);
        }
        tables
    }

    pub(super) fn has(&self, table: Table) -> bool {
        self.get(table).is_some()
    }

    pub(super) fn create(&mut self, db: &mut Db, table: Table) {
        assert!(!self.has(table), "{table:?} created twice");
        let schema: Vec<ColumnTy> = table
            .columns()
            .into_iter()
            .map(|class| if class { ColumnTy::Id } else { self.symbol })
            .collect();
        let merge = match table {
            Table::Value => MergeFn::Primitive(self.merge_values, vec![MergeFn::Old, MergeFn::New]),
            Table::Depth(_) => MergeFn::Primitive(self.min, vec![MergeFn::Old, MergeFn::New]),
            _ if matches!(schema.last(), Some(ColumnTy::Id)) => MergeFn::UnionId,
            // Facts about the program: stated once.
            _ => MergeFn::Old,
        };
        let func = db.add_table(FunctionConfig {
            schema,
            // Ids are the host's to hand out; a rule never invents one.
            default: DefaultVal::Fail,
            merge,
            name: format!("{table:?}"),
            can_subsume: false,
        });
        let slot = table.slot();
        if self.slots.len() <= slot {
            self.slots.resize(slot + 1, None);
        }
        self.slots[slot] = Some((func, TableAction::new(db, func)));
    }

    fn get(&self, table: Table) -> Option<&(FunctionId, TableAction)> {
        self.slots.get(table.slot())?.as_ref()
    }

    fn expect(&self, table: Table) -> &(FunctionId, TableAction) {
        self.get(table)
            .unwrap_or_else(|| panic!("table {table:?} does not exist"))
    }

    pub(super) fn insert(&self, state: &mut ExecutionState, table: Table, row: &[Id]) {
        self.expect(table)
            .1
            .insert(state, row.iter().map(|&id| id.into()));
    }
}

impl From<Id> for Value {
    fn from(id: Id) -> Value {
        Value::new(id.0)
    }
}

impl From<Value> for Id {
    fn from(v: Value) -> Id {
        Id(v.rep())
    }
}

fn key_of(key: &[Id]) -> smallvec::SmallVec<[Value; 12]> {
    key.iter().map(|&id| id.into()).collect()
}

/// [`Rows`] from outside a run.
pub(crate) struct DbRows<'a> {
    pub(super) db: &'a Db,
    pub(super) tables: &'a Tables,
}

impl Rows for DbRows<'_> {
    fn get(&self, table: Table, key: &[Id]) -> Option<Id> {
        let (func, _) = self.tables.get(table)?;
        self.db.lookup_id(*func, &key_of(key)).map(Id::from)
    }
}

/// [`Rows`] from a rule's action.
pub(crate) struct StateRows<'a, 'b> {
    pub(super) state: &'a ExecutionState<'b>,
    pub(super) tables: &'a Tables,
}

impl Rows for StateRows<'_, '_> {
    fn get(&self, table: Table, key: &[Id]) -> Option<Id> {
        let (_, action) = self.tables.get(table)?;
        action.lookup(self.state, &key_of(key)).map(Id::from)
    }
}

/// A variable or a constant of a rule.
pub(crate) type Term = QueryEntry;

/// One egglog rule under construction. Its atoms are a conjunction; its actions
/// run for every match that is new since the rule last ran.
pub(crate) struct Rule<'a> {
    builder: RuleBuilder<'a>,
    tables: &'a Tables,
    /// Added to the rule in the end, so that the action that traces it comes first.
    actions: Vec<RuleAction>,
    trace: Option<Trace<'a>>,
}

enum RuleAction {
    Union(Term, Term),
    Insert(Table, Vec<Term>),
    Run(ExternalFunctionId, Vec<Term>),
}

/// What it takes to trace a rule ([`provenance`](super::provenance)).
pub(super) struct Trace<'a> {
    pub(super) provenance: &'a mut Provenance,
    /// `(rule, rows.., merged pairs.., inserted rows..) -> match`.
    pub(super) matched: ExternalFunctionId,
    pub(super) name: &'a str,
    pub(super) atoms: Vec<(Table, Vec<Term>)>,
}

impl<'a> Rule<'a> {
    pub(super) fn new(
        db: &'a mut Db,
        tables: &'a Tables,
        name: &str,
        trace: Option<Trace<'a>>,
    ) -> Self {
        Self {
            builder: db.new_rule(name, true),
            tables,
            actions: Vec::new(),
            trace,
        }
    }

    /// A new variable over e-classes.
    pub(crate) fn class(&mut self) -> Term {
        self.builder.new_var(ColumnTy::Id).into()
    }

    pub(crate) fn classes<const N: usize>(&mut self) -> [Term; N] {
        std::array::from_fn(|_| self.class())
    }

    /// A new variable over interned symbols.
    pub(crate) fn symbol(&mut self) -> Term {
        let ty = self.tables.symbol;
        self.builder.new_var(ty).into()
    }

    pub(crate) fn symbols<const N: usize>(&mut self) -> [Term; N] {
        std::array::from_fn(|_| self.symbol())
    }

    /// The class `id`, which must be one of the builtin literals': no other id
    /// is sure to stay the root of its class.
    pub(crate) fn the(&self, id: Id) -> Term {
        QueryEntry::Const {
            val: id.into(),
            ty: ColumnTy::Id,
        }
    }

    /// The interned symbol `n`.
    pub(crate) fn sym(&self, n: u32) -> Term {
        QueryEntry::Const {
            val: Value::new(n),
            ty: self.tables.symbol,
        }
    }

    /// Match a row of `table`: the key columns, then the output.
    pub(crate) fn row(&mut self, table: Table, row: &[Term]) {
        if let Some(trace) = &mut self.trace {
            trace.atoms.push((table, row.to_vec()));
        }
        self.builder
            .query_table(self.tables.expect(table).0, row, None)
            .unwrap_or_else(|e| panic!("ill-typed atom over {table:?}: {e:?}"));
    }

    /// Bind (or check) the last of `args` to the result of `prim` on the others;
    /// no match if it has none.
    pub(crate) fn prim(&mut self, prim: ExternalFunctionId, args: &[Term]) {
        self.builder
            .query_prim(prim, args, ColumnTy::Id)
            .unwrap_or_else(|e| panic!("ill-typed primitive atom: {e:?}"));
    }

    /// Match only where `prim` holds of `args`.
    pub(crate) fn check(&mut self, prim: ExternalFunctionId, args: &[Term]) {
        let mut args = args.to_vec();
        args.push(self.sym(0));
        self.prim(prim, &args);
    }

    /// Action: merge two classes.
    pub(crate) fn union(&mut self, a: &Term, b: &Term) {
        self.actions.push(RuleAction::Union(a.clone(), b.clone()));
    }

    /// Action: add a row.
    pub(crate) fn insert(&mut self, table: Table, row: &[Term]) {
        self.actions.push(RuleAction::Insert(table, row.to_vec()));
    }

    /// Action: run `action`.
    pub(crate) fn run(&mut self, action: ExternalFunctionId, args: &[Term]) {
        self.actions.push(RuleAction::Run(action, args.to_vec()));
    }

    fn call(&mut self, action: ExternalFunctionId, args: &[Term]) -> Term {
        self.builder
            .call_external_func(action, args, ColumnTy::Id, || {
                "a rule's action failed".to_string()
            })
            .into()
    }

    pub(super) fn build(mut self) -> RuleId {
        let this_match = self.trace.take().map(|trace| self.trace_match(trace));
        for action in std::mem::take(&mut self.actions) {
            match action {
                RuleAction::Union(a, b) => self.builder.union(a, b),
                RuleAction::Insert(table, row) => {
                    self.builder.set(self.tables.expect(table).0, &row);
                }
                RuleAction::Run(action, mut args) => {
                    args.extend(this_match.clone());
                    self.call(action, &args);
                }
            }
        }
        self.builder.build()
    }

    /// Action: tell the log of the match. Returns its number.
    fn trace_match(&mut self, trace: Trace<'_>) -> Term {
        let (mut unions, mut inserts) = (Vec::new(), Vec::new());
        for action in &self.actions {
            match action {
                RuleAction::Union(a, b) => unions.push([a.clone(), b.clone()]),
                RuleAction::Insert(table, row) => inserts.push((*table, row.clone())),
                RuleAction::Run(..) => {}
            }
        }
        let tables = |rows: &[(Table, Vec<Term>)]| rows.iter().map(|(table, _)| *table).collect();
        let rule = trace.provenance.add_rule(
            trace.name,
            tables(&trace.atoms),
            unions.len(),
            tables(&inserts),
        );
        let mut args = vec![self.sym(rule)];
        args.extend(trace.atoms.into_iter().flat_map(|(_, row)| row));
        args.extend(unions.into_iter().flatten());
        args.extend(inserts.into_iter().flat_map(|(_, row)| row));
        self.call(trace.matched, &args)
    }
}
