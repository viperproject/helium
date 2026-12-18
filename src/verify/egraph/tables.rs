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

/// A table, by role. Every key column and value is an e-class unless noted;
/// heads, type lists and literals are interned
/// ([`Symbols`](super::symbols::Symbols)).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
    /// `(linear form) -> linear form`: the first is zero, and the second is its
    /// normal form so far. This and the tables below are those of
    /// [`rewrite::linear`](crate::verify::rewrite::linear).
    Zero,
    /// `(class) -> linear form` it equals, of smaller atoms.
    Def,
    /// `(linear form) -> class` that equals it.
    ClassOf,
    /// `(linear form, i) -> class`: its `i`-th atom.
    Atom,
    /// `(op, l, r) -> linear form`, the normal form so far of `l - r`.
    Comparison,
    /// `(linear form) -> interval` its value is in.
    Range,
    /// `(linear form) -> linear form`: its direction.
    Direction,
    /// `(direction, i) -> linear form`: its `i`-th atom alone, if it has several.
    Summand,
    /// `(head, types, args..) -> class`, one table per number of arguments.
    App(usize),
    /// `(head, types, args..) -> generation`, for every row of `App`: how many
    /// quantifier instances deep the application was built, the least of those
    /// that became congruent. Unlike the generation of a class, merging it with
    /// another term does not change it.
    Depth(usize),
}

/// Every table that is not stated per number of arguments.
const FIXED: [Table; 19] = [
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
    Table::Zero,
    Table::Def,
    Table::ClassOf,
    Table::Atom,
    Table::Comparison,
    Table::Range,
    Table::Direction,
    Table::Summand,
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
            Table::Zero => 11,
            Table::Def => 12,
            Table::ClassOf => 13,
            Table::Atom => 14,
            Table::Comparison => 15,
            Table::Range => 16,
            Table::Direction => 17,
            Table::Summand => 18,
            Table::App(n) => FIXED.len() + 2 * n,
            Table::Depth(n) => FIXED.len() + 2 * n + 1,
        }
    }

    /// Which columns are e-classes, the output column last; the others are
    /// interned symbols.
    fn columns(self) -> Vec<bool> {
        match self {
            Table::Bin => vec![false, true, true, true],
            Table::Ite => vec![true; 4],
            Table::Cast => vec![true; 2],
            Table::Lit => vec![false, true],
            Table::Value => vec![true, false],
            Table::Field => vec![false, false, true, true],
            Table::Wanted => vec![false, false, true, false],
            Table::Unfold | Table::Post => vec![false; 3],
            Table::Twin | Table::Address | Table::Zero | Table::Range | Table::Direction => {
                vec![false; 2]
            }
            Table::Summand => vec![false; 3],
            Table::Def => vec![true, false],
            Table::ClassOf => vec![false, true],
            Table::Atom => vec![false, false, true],
            Table::Comparison => vec![false, true, true, false],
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

/// The merge functions that are not egglog's own.
#[derive(Clone, Copy)]
pub(crate) struct Merges {
    /// What both of two class values say.
    pub(crate) values: ExternalFunctionId,
    /// The smaller of two generations.
    pub(crate) generations: ExternalFunctionId,
    /// The smaller of two linear forms.
    pub(crate) forms: ExternalFunctionId,
    /// The intersection of two intervals.
    pub(crate) ranges: ExternalFunctionId,
}

/// The tables an e-graph has created, with the handles to read and write them.
#[derive(Clone)]
pub(super) struct Tables {
    /// The type of a symbol column.
    symbol: ColumnTy,
    merges: Merges,
    slots: Vec<Option<(FunctionId, TableAction)>>,
}

impl Tables {
    pub(super) fn new(db: &mut Db, merges: Merges) -> Self {
        let symbol = ColumnTy::Base(db.base_values_mut().register_type::<u32>());
        let mut tables = Self {
            symbol,
            merges,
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
        let by = |f| MergeFn::Primitive(f, vec![MergeFn::Old, MergeFn::New]);
        let merge = match table {
            Table::Value => by(self.merges.values),
            Table::Depth(_) => by(self.merges.generations),
            Table::Zero | Table::Def | Table::Comparison => by(self.merges.forms),
            Table::Range => by(self.merges.ranges),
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
}

impl<'a> Rule<'a> {
    pub(super) fn new(db: &'a mut Db, tables: &'a Tables, name: &str) -> Self {
        Self {
            builder: db.new_rule(name, true),
            tables,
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
        self.builder.union(a.clone(), b.clone());
    }

    /// Action: add a row.
    pub(crate) fn insert(&mut self, table: Table, row: &[Term]) {
        self.builder.set(self.tables.expect(table).0, row);
    }

    /// Action: run `action`.
    pub(crate) fn run(&mut self, action: ExternalFunctionId, args: &[Term]) {
        self.builder
            .call_external_func(action, args, ColumnTy::Id, || {
                "a rule's action failed".to_string()
            });
    }

    pub(super) fn build(self) -> RuleId {
        self.builder.build()
    }
}
