//! The terms as rows of tables, and the rules as joins over them.
//!
//! A table is a function: a row is its key and what the key is mapped to
//! ([`Table`]). Rows are canonical, that is, they speak of the roots of classes,
//! once [`Relations::absorb`] has seen every union. Which class an id is in is for
//! the [`Host`] alone to say: there is one union-find, and its log of absorbed ids is
//! all that this side needs to follow it.
//!
//! What makes it fast is that it hardly ever searches in vain:
//!
//! - For every class there is a list of the places it occurs at, by table and column.
//!   So a union visits the rows that mention the class that went away, and a join goes
//!   from the classes that it has found to the rows that mention them.
//! - Every change of a row is logged, and a rule says which rows it reads. So a run
//!   starts from the rows that changed since the last one, and hands each to the rules
//!   that read such a row. A rule that none of them concerns costs nothing.
//!
//! A match is found once (semi-naive evaluation): from the first atom, in the order the
//! rule states them, that matches a row changed since the rule last ran. An atom sees a
//! change of a row only if it reads the column that changed.
//!
//! Nearly all of it is flat vectors, so copying a graph copies a few blocks of memory.

use std::sync::{Arc, OnceLock};
use std::time::Instant;

use hashbrown::HashTable;
use rustc_hash::FxHasher;
use smallvec::SmallVec;

use super::generation::GenerationId;
use super::host::{Host, Rows};
use super::symbols::builtin_literals;
use super::{Action, Id, Phase};
use crate::dhash::HashMap;
use crate::verify::stats;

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
    /// `(function) -> what holds at every application of it`: it equals its limited
    /// twin, or the closed quantifier that defines it is true.
    Everywhere,
    /// `(function) -> 0`: an address function.
    Address,
    /// `(function) -> 0`: it reads a value map, its first argument, at its second.
    MapRead,
    /// `(head, types, args..) -> class, generation`, one table per number of
    /// arguments. The [generation](super::generation) is the one the application was
    /// built at, or was built at again where that was shallower, and the least of
    /// those of applications that became congruent. Unlike the generation of a class,
    /// merging it with another term does not change it.
    App(usize),
}

/// Every table that is not stated per number of arguments.
const FIXED: [Table; 12] = [
    Table::Bin,
    Table::Ite,
    Table::Cast,
    Table::Lit,
    Table::Value,
    Table::Field,
    Table::Wanted,
    Table::Unfold,
    Table::Post,
    Table::Everywhere,
    Table::Address,
    Table::MapRead,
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
            Table::Everywhere => 9,
            Table::Address => 10,
            Table::MapRead => 11,
            Table::App(n) => FIXED.len() + n,
        }
    }

    fn schema(self) -> Schema {
        // What is indexed besides classes: the columns a join may start from or come
        // to when it knows no class of the row.
        let (key, out, searched): (Vec<bool>, Out, &[usize]) = match self {
            Table::Bin => (vec![false, true, true], Out::Class, &[]),
            Table::Ite => (vec![true; 3], Out::Class, &[]),
            Table::Cast => (vec![true], Out::Class, &[]),
            Table::Lit => (vec![false], Out::Class, &[]),
            Table::Value => (vec![true], Out::Value, &[]),
            Table::Field => (vec![false, false, true], Out::Class, &[]),
            Table::Wanted => (vec![false, false, true], Out::Fixed, &[]),
            Table::Unfold | Table::Post => (vec![false; 2], Out::Fixed, &[0, 1]),
            Table::Everywhere | Table::Address | Table::MapRead => (vec![false], Out::Fixed, &[0]),
            Table::App(n) => {
                let mut key = vec![false; 2];
                key.resize(n + 2, true);
                (key, Out::ClassAndGeneration, &[0])
            }
        };
        let key_len = key.len();
        let mut columns: Vec<Column> = (key.into_iter())
            .map(|class| if class { Column::Class } else { Column::Symbol })
            .collect();
        for &column in searched {
            columns[column] = Column::Searched;
        }
        columns.extend_from_slice(match out {
            Out::Class => &[Column::Class][..],
            Out::ClassAndGeneration => &[Column::Class, Column::Symbol],
            Out::Value | Out::Fixed => &[Column::Symbol],
        });
        Schema {
            columns: columns.into(),
            key_len,
            out,
            rows: 0,
        }
    }
}

/// What a table maps a key to, and with that what two rows that come to have one key say.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Out {
    /// A class: the two are one.
    Class,
    /// A class and a generation: the two classes are one, and the generation is the
    /// least of both.
    ClassAndGeneration,
    /// What the host knows of the value of the key, which is a class.
    Value,
    /// A fact about the program or a mark, stated once.
    Fixed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Column {
    Class,
    /// An interned symbol.
    Symbol,
    /// An interned symbol by which rows are found.
    Searched,
}

impl Column {
    fn indexed(self) -> bool {
        self != Column::Symbol
    }
}

#[derive(Clone)]
struct Schema {
    columns: Arc<[Column]>,
    /// How many columns, from the first, are the key.
    key_len: usize,
    out: Out,
    /// How many rows there are.
    rows: usize,
}

/// No cell, bucket or row.
const NONE: u32 = u32::MAX;

/// One column of one row.
#[derive(Clone, Copy)]
struct Cell {
    word: u32,
    row: u32,
    /// The neighbours in the bucket it is in, if its column is indexed.
    before: u32,
    after: u32,
}

/// All cells of one column that hold one word.
#[derive(Clone, Copy)]
struct Bucket {
    /// Its table and column ([`place`]).
    place: u32,
    first: u32,
    last: u32,
    len: u32,
    /// The next bucket of the same class.
    next: u32,
}

fn place(slot: usize, column: usize) -> u32 {
    u32::try_from(slot << 16 | column).expect("fewer tables and columns")
}

/// Which columns of a row changed, or which ones an atom reads.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Reads {
    out: bool,
    generation: bool,
}

#[derive(Clone, Copy)]
struct Row {
    slot: u16,
    live: bool,
    /// Whether the row is out of the index while its key changes.
    moving: bool,
    /// Where its cells start.
    start: u32,
    /// When its key, its output and its generation changed last, as places in the log.
    key: u32,
    out: u32,
    generation: u32,
}

impl Row {
    /// When it changed last for an atom that reads the key and `reads`.
    fn changed(&self, reads: Reads) -> u32 {
        let mut at = self.key;
        if reads.out {
            at = at.max(self.out);
        }
        if reads.generation {
            at = at.max(self.generation);
        }
        at
    }

    fn last_change(&self) -> u32 {
        self.key.max(self.out).max(self.generation)
    }
}

/// See the module docs.
#[derive(Clone)]
pub(crate) struct Relations {
    /// By [`Table::slot`].
    tables: Vec<Option<Schema>>,
    cells: Vec<Cell>,
    rows: Vec<Row>,
    /// The live rows by table and key.
    index: HashTable<u32>,
    buckets: Vec<Bucket>,
    /// The first bucket of each class.
    of_class: Vec<u32>,
    /// The bucket of each searched symbol, by table and column.
    of_symbol: HashMap<(u32, u32), u32>,
    /// How much of the host's log of absorbed ids has been worked in.
    absorbed: usize,
    /// The rows that changed, in order. A place in it is counted from the first change
    /// ever: the oldest entries are dropped once every phase has seen them.
    log: Vec<u32>,
    dropped: u32,
    /// How much of the log the rules of each [`Phase`] have seen.
    seen: [u32; 3],
    /// The rules that have not run yet, by phase.
    new_rules: [Vec<u32>; 3],
    rules: Arc<Rules>,
}

/// What the rules are made of. Shared by the copies of a graph until one gets a new rule.
#[derive(Clone, Default)]
struct Rules {
    rules: Vec<Arc<CompiledRule>>,
    prims: Vec<PrimFn>,
    actions: Vec<ActionFn>,
    /// By phase and table, the atoms that read its rows.
    readers: [Vec<Readers>; 3],
}

type PrimFn = Arc<dyn Fn(&[u32]) -> Option<u32> + Send + Sync>;
type ActionFn = Arc<dyn Fn(&mut Action<'_>, &[Id]) + Send + Sync>;

/// The atoms that read the rows of a table.
#[derive(Clone, Default)]
struct Readers {
    /// Whatever is in the first column.
    any: Vec<Reader>,
    /// Those that ask for a symbol in it.
    by_first: HashMap<u32, Vec<Reader>>,
}

#[derive(Clone, Copy)]
struct Reader {
    rule: u32,
    atom: u32,
    reads: Reads,
}

/// A pure function that rules may call.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Prim(u32);

/// What a rule does with a match, besides unions and rows.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActionId(u32);

impl Relations {
    pub(super) fn new() -> Self {
        let mut relations = Self {
            tables: Vec::new(),
            cells: Vec::new(),
            rows: Vec::new(),
            index: HashTable::new(),
            buckets: Vec::new(),
            of_class: Vec::new(),
            of_symbol: HashMap::default(),
            absorbed: 0,
            log: Vec::new(),
            dropped: 0,
            seen: [0; 3],
            new_rules: Default::default(),
            rules: Arc::default(),
        };
        for table in FIXED {
            relations.create(table);
        }
        relations
    }

    pub(super) fn has(&self, table: Table) -> bool {
        matches!(self.tables.get(table.slot()), Some(Some(_)))
    }

    pub(super) fn create(&mut self, table: Table) {
        assert!(!self.has(table), "{table:?} created twice");
        let slot = table.slot();
        if self.tables.len() <= slot {
            self.tables.resize(slot + 1, None);
        }
        self.tables[slot] = Some(table.schema());
    }

    fn schema(&self, slot: usize) -> &Schema {
        self.tables[slot].as_ref().expect("a table that exists")
    }

    // ---- Rows ---------------------------------------------------------------

    #[cfg(test)]
    fn cells_of(&self, row: u32) -> &[Cell] {
        let Row { slot, start, .. } = self.rows[row as usize];
        let start = start as usize;
        &self.cells[start..start + self.schema(slot as usize).columns.len()]
    }

    /// The live row with this key.
    fn find(&self, slot: usize, key: impl Iterator<Item = u32> + Clone) -> Option<u32> {
        let same = |&row: &u32| {
            let Row {
                slot: of, start, ..
            } = self.rows[row as usize];
            of as usize == slot
                && (self.cells[start as usize..].iter().zip(key.clone()))
                    .all(|(cell, word)| cell.word == word)
        };
        self.index.find(hash(slot, key.clone()), same).copied()
    }

    fn hash_of(rows: &[Row], cells: &[Cell], tables: &[Option<Schema>], row: u32) -> u64 {
        let Row { slot, start, .. } = rows[row as usize];
        let slot = slot as usize;
        let key = tables[slot].as_ref().expect("a table that exists").key_len;
        let cells = &cells[start as usize..][..key];
        hash(slot, cells.iter().map(|cell| cell.word))
    }

    fn put_in_index(&mut self, row: u32) {
        let (rows, cells, tables) = (&self.rows, &self.cells, &self.tables);
        let hash = |row: &u32| Self::hash_of(rows, cells, tables, *row);
        self.index.insert_unique(hash(&row), row, hash);
    }

    fn take_from_index(&mut self, row: u32) {
        let hash = Self::hash_of(&self.rows, &self.cells, &self.tables, row);
        let entry = self.index.find_entry(hash, |&other| other == row);
        entry.expect("a live row is in the index").remove();
    }

    fn output(&self, row: u32) -> usize {
        let Row { slot, start, .. } = self.rows[row as usize];
        start as usize + self.schema(slot as usize).key_len
    }

    /// Where the log ends.
    pub(super) fn now(&self) -> u32 {
        self.dropped + self.log.len() as u32
    }

    /// Notes that `row` changes, and when.
    fn note(&mut self, row: u32) -> u32 {
        let now = self.now();
        assert!(now < NONE, "more than 2^32 changes");
        self.log.push(row);
        now
    }

    /// Add a row: its key, then what it is mapped to. If the key has a row, the two
    /// become one.
    pub(super) fn insert(&mut self, host: &mut Host, table: Table, words: &[Id]) {
        let slot = table.slot();
        let key_len = self.schema(slot).key_len;
        assert_eq!(
            words.len(),
            self.schema(slot).columns.len(),
            "a row of {table:?}"
        );
        let columns = Arc::clone(&self.schema(slot).columns);
        let words: SmallVec<[Id; 8]> = (words.iter().zip(columns.iter()))
            .map(|(&word, column)| match column {
                Column::Class => host.find(word),
                _ => word,
            })
            .collect();
        let key = words[..key_len].iter().map(|word| word.0);
        if let Some(row) = self.find(slot, key) {
            let out: SmallVec<[u32; 2]> = words[key_len..].iter().map(|word| word.0).collect();
            self.merge_output(host, row, &out);
            return;
        }
        let row = u32::try_from(self.rows.len()).expect("fewer than 2^32 rows");
        let start = u32::try_from(self.cells.len()).expect("fewer than 2^32 cells");
        let now = self.note(row);
        self.rows.push(Row {
            slot: slot as u16,
            live: true,
            moving: false,
            start,
            key: now,
            out: now,
            generation: now,
        });
        for (at, word) in words.iter().enumerate() {
            self.cells.push(Cell {
                word: word.0,
                row,
                before: NONE,
                after: NONE,
            });
            if columns[at].indexed() {
                self.link(start + at as u32, place(slot, at), columns[at]);
            }
        }
        self.tables[slot].as_mut().expect("it exists").rows += 1;
        self.put_in_index(row);
    }

    /// Row `row` is also mapped to `out`.
    fn merge_output(&mut self, host: &mut Host, row: u32, out: &[u32]) {
        let at = self.output(row);
        let kind = self.schema(self.rows[row as usize].slot as usize).out;
        match kind {
            Out::Fixed => {}
            Out::Value => {
                // The host has merged the two values already.
                let value = host.value(Id(self.cells[at - 1].word)).0;
                if self.cells[at].word != value {
                    self.cells[at].word = value;
                    self.rows[row as usize].out = self.note(row);
                }
            }
            Out::Class | Out::ClassAndGeneration => {
                host.union(Id(self.cells[at].word), Id(out[0]));
            }
        }
        if kind == Out::ClassAndGeneration {
            self.lower(host, row, GenerationId(out[1]));
        }
    }

    /// The application in `row` is also of `generation`.
    fn lower(&mut self, host: &Host, row: u32, generation: GenerationId) {
        let at = self.output(row) + 1;
        let old = GenerationId(self.cells[at].word);
        let least = host.symbols().generation_min(old, generation);
        if least != old {
            self.cells[at].word = least.0;
            self.rows[row as usize].generation = self.note(row);
        }
    }

    /// The application with the key `key` (head, types, arguments), whose classes must be
    /// roots, was built again at `generation`.
    pub(super) fn built_again(&mut self, host: &Host, key: &[Id], generation: GenerationId) {
        let slot = Table::App(key.len() - 2).slot();
        let row = self.find(slot, key.iter().map(|word| word.0));
        self.lower(host, row.expect("it was built before"), generation);
    }

    // ---- Where a word occurs --------------------------------------------------

    fn class_bucket(&self, class: u32, place: u32) -> Option<u32> {
        let mut at = *self.of_class.get(class as usize)?;
        while at != NONE {
            let bucket = &self.buckets[at as usize];
            if bucket.place == place {
                return Some(at);
            }
            at = bucket.next;
        }
        None
    }

    fn bucket(&self, place: u32, column: Column, word: u32) -> Option<u32> {
        match column {
            Column::Class => self.class_bucket(word, place),
            Column::Searched => self.of_symbol.get(&(place, word)).copied(),
            Column::Symbol => unreachable!("not an indexed column"),
        }
    }

    /// Puts a cell at the end of the bucket of its word.
    fn link(&mut self, cell: u32, place: u32, column: Column) {
        let word = self.cells[cell as usize].word;
        let Some(at) = self.bucket(place, column, word) else {
            let new = u32::try_from(self.buckets.len()).expect("fewer than 2^32 buckets");
            let next = if column == Column::Class {
                let class = word as usize;
                if self.of_class.len() <= class {
                    self.of_class.resize(class + 1, NONE);
                }
                std::mem::replace(&mut self.of_class[class], new)
            } else {
                self.of_symbol.insert((place, word), new);
                NONE
            };
            self.buckets.push(Bucket {
                place,
                first: cell,
                last: cell,
                len: 1,
                next,
            });
            return;
        };
        let bucket = &mut self.buckets[at as usize];
        bucket.len += 1;
        let last = std::mem::replace(&mut bucket.last, cell);
        if last == NONE {
            bucket.first = cell;
        } else {
            self.cells[last as usize].after = cell;
            self.cells[cell as usize].before = last;
        }
    }

    fn unlink(&mut self, cell: u32, place: u32, column: Column) {
        let Cell {
            word,
            before,
            after,
            ..
        } = self.cells[cell as usize];
        let at = self
            .bucket(place, column, word)
            .expect("a live cell is in the bucket of its word");
        let bucket = &mut self.buckets[at as usize];
        bucket.len -= 1;
        if before == NONE {
            bucket.first = after;
        }
        if after == NONE {
            bucket.last = before;
        }
        if before != NONE {
            self.cells[before as usize].after = after;
        }
        if after != NONE {
            self.cells[after as usize].before = before;
        }
    }

    fn cells_in(&self, bucket: u32) -> impl Iterator<Item = u32> + '_ {
        let mut at = self.buckets[bucket as usize].first;
        std::iter::from_fn(move || {
            let cell = at;
            (cell != NONE).then(|| {
                at = self.cells[cell as usize].after;
                cell
            })
        })
    }

    // ---- Unions ---------------------------------------------------------------

    /// Whether all of the host's unions are worked in.
    pub(super) fn is_in_step(&self, host: &Host) -> bool {
        self.absorbed == host.absorbed().len()
    }

    /// Work in the host's unions since the last call: every row that mentions a class
    /// that went away now mentions the one that it went into. Rows that become one make
    /// their classes one (congruence), in the host, until nothing is left to do.
    pub(super) fn absorb(&mut self, host: &mut Host) {
        while let Some(&gone) = host.absorbed().get(self.absorbed) {
            self.absorbed += 1;
            let keep = host.find(gone);
            let rows = self.replace(gone.0, keep.0);
            for row in rows {
                self.settle(host, row);
            }
        }
    }

    /// Write `keep` for `gone` in all rows. Returns those, out of the index if it is their
    /// key that changed.
    fn replace(&mut self, gone: u32, keep: u32) -> Vec<u32> {
        let Some(first) = self.of_class.get_mut(gone as usize) else {
            return Vec::new();
        };
        let first = std::mem::replace(first, NONE);
        let mut rows = Vec::new();
        // The index finds rows by the words that they have now.
        let mut at = first;
        while at != NONE {
            let bucket = self.buckets[at as usize];
            let (slot, column) = (bucket.place >> 16, bucket.place & 0xffff);
            let in_key = (column as usize) < self.schema(slot as usize).key_len;
            let mut cell = bucket.first;
            while cell != NONE {
                let Cell { row, after, .. } = self.cells[cell as usize];
                if in_key && !self.rows[row as usize].moving {
                    self.take_from_index(row);
                    self.rows[row as usize].moving = true;
                }
                rows.push(row);
                cell = after;
            }
            at = bucket.next;
        }
        let mut at = first;
        while at != NONE {
            let Bucket { next, .. } = self.buckets[at as usize];
            let mut cell = self.buckets[at as usize].first;
            while cell != NONE {
                self.cells[cell as usize].word = keep;
                cell = self.cells[cell as usize].after;
            }
            self.join_bucket(at, keep);
            at = next;
        }
        rows.sort_unstable();
        rows.dedup();
        rows
    }

    /// Makes `bucket`, whose class went into `keep`, a part of the one of `keep`.
    fn join_bucket(&mut self, bucket: u32, keep: u32) {
        let Bucket {
            place,
            first,
            last,
            len,
            ..
        } = self.buckets[bucket as usize];
        if len == 0 {
            return;
        }
        match self.class_bucket(keep, place) {
            None => {
                let class = keep as usize;
                if self.of_class.len() <= class {
                    self.of_class.resize(class + 1, NONE);
                }
                let next = std::mem::replace(&mut self.of_class[class], bucket);
                self.buckets[bucket as usize].next = next;
            }
            Some(to) => {
                let to = &mut self.buckets[to as usize];
                to.len += len;
                let before = std::mem::replace(&mut to.last, last);
                if before == NONE {
                    to.first = first;
                } else {
                    self.cells[before as usize].after = first;
                    self.cells[first as usize].before = before;
                }
            }
        }
    }

    /// A row with a new word is back in the index, unless there is one with its key: then
    /// that one says what both do.
    fn settle(&mut self, host: &mut Host, row: u32) {
        let Row {
            slot,
            start,
            moving,
            ..
        } = self.rows[row as usize];
        if !moving {
            // Only what it is mapped to is another class.
            self.rows[row as usize].out = self.note(row);
            return;
        }
        self.rows[row as usize].moving = false;
        let slot = slot as usize;
        let schema = self.schema(slot);
        let (key_len, columns) = (schema.key_len, Arc::clone(&schema.columns));
        let start = start as usize;
        let key = self.cells[start..start + key_len].iter().map(|c| c.word);
        let Some(other) = self.find(slot, key) else {
            self.rows[row as usize].key = self.note(row);
            self.put_in_index(row);
            if schema_out(&self.tables, slot) == Out::Value {
                self.merge_output(host, row, &[]);
            }
            return;
        };
        for (at, column) in columns.iter().enumerate() {
            if column.indexed() {
                self.unlink((start + at) as u32, place(slot, at), *column);
            }
        }
        self.rows[row as usize].live = false;
        self.tables[slot].as_mut().expect("it exists").rows -= 1;
        let out: SmallVec<[u32; 2]> = self.cells[start + key_len..start + columns.len()]
            .iter()
            .map(|c| c.word)
            .collect();
        self.merge_output(host, other, &out);
    }

    // ---- Rules ------------------------------------------------------------------

    pub(crate) fn add_prim(
        &mut self,
        f: impl Fn(&[u32]) -> Option<u32> + Send + Sync + 'static,
    ) -> Prim {
        let rules = Arc::make_mut(&mut self.rules);
        rules.prims.push(Arc::new(f));
        Prim(rules.prims.len() as u32 - 1)
    }

    pub(crate) fn add_action(
        &mut self,
        f: impl Fn(&mut Action<'_>, &[Id]) + Send + Sync + 'static,
    ) -> ActionId {
        let rules = Arc::make_mut(&mut self.rules);
        rules.actions.push(Arc::new(f));
        ActionId(rules.actions.len() as u32 - 1)
    }

    /// Install a rule. It first runs over all rows there are.
    pub(super) fn add_rule(&mut self, phase: Phase, name: &str, rule: Rule) {
        let tables = &self.tables;
        let rule = rule.compile(name, |slot| match tables.get(slot) {
            Some(Some(schema)) => schema,
            _ => panic!("rule {name} reads table {slot}, which was not created"),
        });
        let phase = phase as usize;
        let rules = Arc::make_mut(&mut self.rules);
        let id = rules.rules.len() as u32;
        for (at, atom) in rule.atoms.iter().enumerate() {
            let readers = &mut rules.readers[phase];
            if readers.len() <= atom.slot {
                readers.resize_with(atom.slot + 1, Readers::default);
            }
            let reader = Reader {
                rule: id,
                atom: at as u32,
                reads: atom.reads,
            };
            let readers = &mut readers[atom.slot];
            match atom.terms[0] {
                Term::Const(first) => readers.by_first.entry(first).or_default().push(reader),
                Term::Var(_) => readers.any.push(reader),
            }
        }
        rules.rules.push(Arc::new(rule));
        self.new_rules[phase].push(id);
    }

    /// Whether the rules of `phase` have seen all rows as they are.
    pub(super) fn is_up_to_date(&self, phase: Phase) -> bool {
        let phase = phase as usize;
        self.seen[phase] == self.now() && self.new_rules[phase].is_empty()
    }

    /// Every match of the rules of `phase` that is new since they last ran. Changes no
    /// row, so the matches can be acted on one by one while the rows are read as they
    /// were found.
    pub(super) fn search(&mut self, phase: Phase) -> Matches {
        let phase = phase as usize;
        let mut matches = Matches {
            rules: Arc::clone(&self.rules),
            found: Vec::new(),
            words: Vec::new(),
        };
        let now = self.now();
        let since = std::mem::replace(&mut self.seen[phase], now);
        let mut new_rules = std::mem::take(&mut self.new_rules[phase]);
        new_rules.sort_unstable();
        let mut starts: Vec<Start> = Vec::new();
        if let Some(readers) = Some(&matches.rules.readers[phase]).filter(|r| !r.is_empty()) {
            for at in since..now {
                let row = self.log[(at - self.dropped) as usize];
                let r = &self.rows[row as usize];
                // Of a row that changed more than once, the last time counts.
                if !r.live || r.last_change() != at {
                    continue;
                }
                let Some(readers) = readers.get(r.slot as usize) else {
                    continue;
                };
                let first = self.cells[r.start as usize].word;
                let by_first = readers.by_first.get(&first);
                for reader in readers.any.iter().chain(by_first.into_iter().flatten()) {
                    if r.changed(reader.reads) >= since
                        && new_rules.binary_search(&reader.rule).is_err()
                    {
                        starts.push(Start {
                            rule: reader.rule,
                            atom: reader.atom,
                            row,
                        });
                    }
                }
            }
        }
        for &rule in &new_rules {
            self.start_new(&matches.rules.rules[rule as usize], rule, &mut starts);
        }
        // The rules in the order they were installed, and each from its atoms in order.
        starts.sort_by_key(|start| (start.rule, start.atom));
        for of_rule in starts.chunk_by(|a, b| a.rule == b.rule) {
            let id = of_rule[0].rule;
            let begin = Instant::now();
            let before = matches.found.len();
            let rules = Arc::clone(&matches.rules);
            let rule = &rules.rules[id as usize];
            let mut join = Join {
                relations: self,
                rules: &rules,
                rule,
                // To a rule that has not run all rows are new, and one atom is enough to
                // start from.
                old_before: if new_rules.binary_search(&id).is_ok() {
                    NONE
                } else {
                    since
                },
                bound: vec![0; rule.vars],
                found: &mut matches,
                id,
            };
            for start in of_rule {
                join.start(start.atom as usize, start.row);
            }
            let found = (matches.found.len() - before) as u64;
            stats::bump(|s| s.note_rule(&rule.name, found, begin.elapsed().as_secs_f64()));
        }
        if self.seen.iter().all(|&seen| seen == now) {
            self.dropped = now;
            self.log.clear();
        }
        matches
    }

    /// Where to start a rule that has not run yet: at the atom with the fewest rows.
    fn start_new(&self, rule: &CompiledRule, id: u32, starts: &mut Vec<Start>) {
        let candidates = |atom: &Atom| {
            let schema = self.schema(atom.slot);
            let mut best: (usize, Option<u32>) = (schema.rows, None);
            for (at, term) in atom.terms.iter().enumerate() {
                if let (Term::Const(word), true) = (term, schema.columns[at].indexed()) {
                    let bucket = self.bucket(place(atom.slot, at), schema.columns[at], *word);
                    let len = bucket.map_or(0, |b| self.buckets[b as usize].len as usize);
                    if len <= best.0 {
                        best = (len, bucket);
                    }
                }
            }
            best
        };
        let of_atoms = rule.atoms.iter().map(candidates).enumerate();
        let (atom, (len, bucket)) = of_atoms
            .min_by_key(|(_, (len, _))| *len)
            .expect("a rule has an atom");
        if len == 0 {
            return;
        }
        let mut start = |row| {
            starts.push(Start {
                rule: id,
                atom: atom as u32,
                row,
            })
        };
        match bucket {
            Some(bucket) => self
                .cells_in(bucket)
                .for_each(|cell| start(self.cells[cell as usize].row)),
            None => (0..self.rows.len())
                .filter(|&row| {
                    let row = &self.rows[row];
                    row.live && row.slot as usize == rule.atoms[atom].slot
                })
                .for_each(|row| start(row as u32)),
        }
    }
}

fn schema_out(tables: &[Option<Schema>], slot: usize) -> Out {
    tables[slot].as_ref().expect("a table that exists").out
}

fn hash(slot: usize, key: impl Iterator<Item = u32>) -> u64 {
    use std::hash::Hasher as _;
    let mut h = FxHasher::default();
    h.write_u32(slot as u32);
    key.for_each(|word| h.write_u32(word));
    h.finish()
}

impl Rows for &Relations {
    fn get(&self, table: Table, key: &[Id]) -> Option<Id> {
        if !self.has(table) {
            return None;
        }
        let row = Relations::find(self, table.slot(), key.iter().map(|word| word.0))?;
        Some(Id(self.cells[self.output(row)].word))
    }

    fn generation(&self, key: &[Id]) -> Option<GenerationId> {
        let table = Table::App(key.len() - 2);
        if !self.has(table) {
            return None;
        }
        let row = Relations::find(self, table.slot(), key.iter().map(|word| word.0))?;
        Some(GenerationId(self.cells[self.output(row) + 1].word))
    }
}

// ---- Matching ---------------------------------------------------------------------

/// A row that atom `atom` of rule `rule` is to be matched with first.
struct Start {
    rule: u32,
    atom: u32,
    row: u32,
}

/// The matches of a run: per match its rule, and where its variables are in `words`.
pub(super) struct Matches {
    rules: Arc<Rules>,
    found: Vec<(u32, u32)>,
    words: Vec<u32>,
}

impl Matches {
    pub(super) fn action(&self, id: ActionId) -> &ActionFn {
        &self.rules.actions[id.0 as usize]
    }

    /// Each match: what its rule does, and the words of its variables.
    pub(super) fn iter(&self) -> impl Iterator<Item = (&[Effect], &[u32])> {
        self.found.iter().map(|&(rule, start)| {
            let rule = &self.rules.rules[rule as usize];
            (
                &rule.effects[..],
                &self.words[start as usize..][..rule.vars],
            )
        })
    }
}

/// The search for the matches of one rule.
struct Join<'a> {
    relations: &'a Relations,
    rules: &'a Rules,
    rule: &'a CompiledRule,
    id: u32,
    /// An atom before the one that the search starts from matches only rows that have not
    /// changed since: the others are found from that atom.
    old_before: u32,
    bound: Vec<u32>,
    found: &'a mut Matches,
}

impl Join<'_> {
    fn start(&mut self, atom: usize, row: u32) {
        let plan = self.rule.plan(atom, self.relations);
        if self.unify(&plan.first, row) {
            self.extend(&plan.steps);
        }
    }

    /// Whether the row fits what is bound, and binds the rest.
    fn unify(&mut self, columns: &[(usize, Fit)], row: u32) -> bool {
        let start = self.relations.rows[row as usize].start as usize;
        columns.iter().all(|&(at, fit)| {
            let word = self.relations.cells[start + at].word;
            match fit {
                Fit::Const(c) => word == c,
                Fit::Check(v) => word == self.bound[v as usize],
                Fit::Bind(v) => {
                    self.bound[v as usize] = word;
                    true
                }
            }
        })
    }

    fn word(&self, term: Term) -> u32 {
        match term {
            Term::Const(word) => word,
            Term::Var(v) => self.bound[v as usize],
        }
    }

    fn extend(&mut self, steps: &[Step]) {
        let Some((step, rest)) = steps.split_first() else {
            let start = u32::try_from(self.found.words.len()).expect("fewer than 2^32 words");
            self.found.words.extend_from_slice(&self.bound);
            self.found.found.push((self.id, start));
            return;
        };
        let relations = self.relations;
        match step {
            Step::Call { prim, args, result } => {
                let args: SmallVec<[u32; 4]> = args.iter().map(|&t| self.word(t)).collect();
                let Some(word) = self.rules.prims[prim.0 as usize](&args) else {
                    return;
                };
                let fits = match *result {
                    Fit::Const(c) => word == c,
                    Fit::Check(v) => word == self.bound[v as usize],
                    Fit::Bind(v) => {
                        self.bound[v as usize] = word;
                        true
                    }
                };
                if fits {
                    self.extend(rest);
                }
            }
            Step::Get { atom, key, columns } => {
                let row = {
                    let word = |t: &Term| self.word(*t);
                    relations.find(atom.slot, key.iter().map(word))
                };
                if let Some(row) = row {
                    self.follow(atom, columns, row, rest);
                }
            }
            Step::Walk {
                atom,
                places,
                columns,
            } => {
                // Through the shortest list of rows that one of the words is in.
                let mut best: Option<Bucket> = None;
                for &(place, column, term) in places {
                    let Some(at) = relations.bucket(place, column, self.word(term)) else {
                        return;
                    };
                    let bucket = relations.buckets[at as usize];
                    if best.is_none_or(|best| bucket.len < best.len) {
                        best = Some(bucket);
                    }
                }
                let mut cell = best.expect("a walk starts from a known word").first;
                while cell != NONE {
                    let Cell { row, after, .. } = relations.cells[cell as usize];
                    self.follow(atom, columns, row, rest);
                    cell = after;
                }
            }
            Step::Scan { atom, columns } => {
                for row in 0..relations.rows.len() {
                    let r = &relations.rows[row];
                    if r.live && r.slot as usize == atom.slot {
                        self.follow(atom, columns, row as u32, rest);
                    }
                }
            }
        }
    }

    fn follow(&mut self, atom: &StepAtom, columns: &[(usize, Fit)], row: u32, rest: &[Step]) {
        let old = !atom.only_old
            || self.relations.rows[row as usize].changed(atom.reads) < self.old_before;
        if old && self.unify(columns, row) {
            self.extend(rest);
        }
    }
}

// ---- Rules --------------------------------------------------------------------------

/// A variable or a constant of a rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Term {
    Var(u32),
    Const(u32),
}

/// One rule under construction. Its atoms are a conjunction; its effects happen for
/// every match that is new since the rule last ran.
#[derive(Default)]
pub(crate) struct Rule {
    vars: u32,
    /// The slot of the table, and a term per column.
    atoms: Vec<(usize, Vec<Term>)>,
    calls: Vec<(Prim, Vec<Term>, Term)>,
    effects: Vec<Effect>,
}

/// What a rule does with a match.
pub(super) enum Effect {
    Union(Term, Term),
    Insert(Table, Box<[Term]>),
    Run(ActionId, Box<[Term]>),
}

impl Term {
    /// What the term is in a match that bound the variables to `words`.
    pub(super) fn of(self, words: &[u32]) -> Id {
        Id(match self {
            Term::Var(v) => words[v as usize],
            Term::Const(word) => word,
        })
    }
}

impl Rule {
    fn var(&mut self) -> Term {
        self.vars += 1;
        Term::Var(self.vars - 1)
    }

    /// A new variable over e-classes.
    pub(crate) fn class(&mut self) -> Term {
        self.var()
    }

    pub(crate) fn classes<const N: usize>(&mut self) -> [Term; N] {
        std::array::from_fn(|_| self.class())
    }

    /// A new variable over interned symbols.
    pub(crate) fn symbol(&mut self) -> Term {
        self.var()
    }

    pub(crate) fn symbols<const N: usize>(&mut self) -> [Term; N] {
        std::array::from_fn(|_| self.symbol())
    }

    /// The class `id`, which must be one of the builtin literals': no other id
    /// is sure to stay the root of its class.
    pub(crate) fn the(&self, id: Id) -> Term {
        assert!(
            (id.0 as usize) < builtin_literals().len(),
            "{id:?} is not a builtin literal"
        );
        Term::Const(id.0)
    }

    /// The interned symbol `n`.
    pub(crate) fn sym(&self, n: u32) -> Term {
        Term::Const(n)
    }

    /// Match a row of `table`: the key columns, then the output. The generation of an
    /// application is not asked for: see [`Self::application`].
    pub(crate) fn row(&mut self, table: Table, row: &[Term]) {
        let mut row = row.to_vec();
        if let Table::App(_) = table {
            row.push(self.symbol());
        }
        assert_eq!(
            row.len(),
            table.schema().columns.len(),
            "atom over {table:?}"
        );
        self.atoms.push((table.slot(), row));
    }

    /// Match an application by its key (head, types, arguments), its class and its
    /// generation.
    pub(crate) fn application(&mut self, mut key: Vec<Term>, class: Term, generation: Term) {
        let table = Table::App(key.len() - 2);
        key.extend([class, generation]);
        self.atoms.push((table.slot(), key));
    }

    /// Bind (or check) the last of `args` to the result of `prim` on the others;
    /// no match if it has none.
    pub(crate) fn prim(&mut self, prim: Prim, args: &[Term]) {
        let (result, args) = args.split_last().expect("a result");
        self.calls.push((prim, args.to_vec(), *result));
    }

    /// Match only where `prim` holds of `args`.
    pub(crate) fn check(&mut self, prim: Prim, args: &[Term]) {
        self.calls.push((prim, args.to_vec(), Term::Const(0)));
    }

    /// Effect: merge two classes.
    pub(crate) fn union(&mut self, a: &Term, b: &Term) {
        self.effects.push(Effect::Union(*a, *b));
    }

    /// Effect: add a row.
    pub(crate) fn insert(&mut self, table: Table, row: &[Term]) {
        self.effects.push(Effect::Insert(table, row.into()));
    }

    /// Effect: run `action`.
    pub(crate) fn run(&mut self, action: ActionId, args: &[Term]) {
        self.effects.push(Effect::Run(action, args.into()));
    }

    /// Every variable that is read gets a word from an atom or a call. One that does not
    /// would be read as 0, which is the class of `true`.
    fn assert_bound(&self, name: &str) {
        let mut bound = vec![false; self.vars as usize];
        let mut bind = |term: &Term| {
            if let Term::Var(v) = term {
                bound[*v as usize] = true;
            }
        };
        self.atoms.iter().flat_map(|(_, t)| t).for_each(&mut bind);
        self.calls.iter().for_each(|(_, _, result)| bind(result));
        let is_bound = |term: &Term| match term {
            Term::Const(_) => true,
            Term::Var(v) => bound[*v as usize],
        };
        let calls = self.calls.iter().flat_map(|(_, args, _)| args);
        let effects = self.effects.iter().flat_map(|effect| match effect {
            Effect::Union(a, b) => vec![a, b],
            Effect::Insert(_, terms) | Effect::Run(_, terms) => terms.iter().collect(),
        });
        for term in calls.chain(effects) {
            assert!(
                is_bound(term),
                "rule {name} reads {term:?}, which nothing binds"
            );
        }
    }

    fn compile<'s>(self, name: &str, schema: impl Fn(usize) -> &'s Schema) -> CompiledRule {
        assert!(!self.atoms.is_empty(), "rule {name} matches nothing");
        self.assert_bound(name);
        let mut uses = vec![0usize; self.vars as usize];
        {
            let mut used = |term: &Term| {
                if let Term::Var(v) = term {
                    uses[*v as usize] += 1;
                }
            };
            self.atoms.iter().flat_map(|(_, t)| t).for_each(&mut used);
            for (_, args, result) in &self.calls {
                args.iter().chain([result]).for_each(&mut used);
            }
            for effect in &self.effects {
                match effect {
                    Effect::Union(a, b) => [a, b].into_iter().for_each(&mut used),
                    Effect::Insert(_, terms) | Effect::Run(_, terms) => {
                        terms.iter().for_each(&mut used);
                    }
                }
            }
        }
        let matters = |term: &Term| match term {
            Term::Const(_) => true,
            Term::Var(v) => uses[*v as usize] > 1,
        };
        let atoms: Vec<Atom> = (self.atoms.into_iter())
            .map(|(slot, terms)| {
                let Schema { key_len, out, .. } = schema(slot);
                let matters: Vec<bool> = terms.iter().map(matters).collect();
                let reads = Reads {
                    out: matters[*key_len],
                    generation: *out == Out::ClassAndGeneration && matters[key_len + 1],
                };
                Atom {
                    slot,
                    terms,
                    matters,
                    reads,
                }
            })
            .collect();
        CompiledRule {
            name: name.into(),
            vars: self.vars as usize,
            plans: atoms.iter().map(|_| OnceLock::new()).collect(),
            atoms,
            calls: self.calls,
            effects: self.effects,
        }
    }
}

struct CompiledRule {
    name: String,
    vars: usize,
    atoms: Vec<Atom>,
    calls: Vec<(Prim, Vec<Term>, Term)>,
    /// How to find the matches from a row of each atom. Made for the first such row: most
    /// quantifiers never see one for most of their atoms, and there are as many plans as
    /// atoms, each through all of them.
    plans: Vec<OnceLock<Plan>>,
    effects: Vec<Effect>,
}

impl CompiledRule {
    fn plan(&self, first: usize, relations: &Relations) -> &Plan {
        self.plans[first].get_or_init(|| Plan::new(first, self, relations))
    }
}

struct Atom {
    slot: usize,
    /// One per column.
    terms: Vec<Term>,
    /// By column, whether it matters what is there: a variable that is used nowhere else
    /// may be anything.
    matters: Vec<bool>,
    /// The same for what the row is mapped to.
    reads: Reads,
}

struct Plan {
    first: Vec<(usize, Fit)>,
    steps: Vec<Step>,
}

/// What a word has to be.
#[derive(Clone, Copy)]
enum Fit {
    Const(u32),
    /// What the variable is bound to.
    Check(u32),
    /// Anything: it is what the variable is bound to from now on.
    Bind(u32),
}

struct StepAtom {
    slot: usize,
    reads: Reads,
    /// Whether the atom comes before the one that the search starts from.
    only_old: bool,
}

enum Step {
    Call {
        prim: Prim,
        args: Vec<Term>,
        result: Fit,
    },
    /// All of the key is known: at most one row.
    Get {
        atom: StepAtom,
        key: Vec<Term>,
        columns: Vec<(usize, Fit)>,
    },
    /// Some words are known in columns by which rows are found.
    Walk {
        atom: StepAtom,
        places: Vec<(u32, Column, Term)>,
        columns: Vec<(usize, Fit)>,
    },
    /// Nothing is known: all rows of the table.
    Scan {
        atom: StepAtom,
        columns: Vec<(usize, Fit)>,
    },
}

impl Plan {
    /// Matches atom `first`, and then always calls what can be called and goes on with
    /// the atom of which most is known.
    fn new(first: usize, rule: &CompiledRule, relations: &Relations) -> Self {
        let atoms = &rule.atoms;
        let schema = |slot| relations.schema(slot);
        let mut bound = vec![false; rule.vars];
        fn fit(bound: &mut [bool], term: Term) -> Fit {
            match term {
                Term::Const(word) => Fit::Const(word),
                Term::Var(v) if std::mem::replace(&mut bound[v as usize], true) => Fit::Check(v),
                Term::Var(v) => Fit::Bind(v),
            }
        }
        let known = |bound: &[bool], term: &Term| match term {
            Term::Const(_) => true,
            Term::Var(v) => bound[*v as usize],
        };
        let columns = |bound: &mut [bool], atom: &Atom, from: usize| -> Vec<(usize, Fit)> {
            (atom.terms.iter().enumerate().skip(from))
                .filter(|(at, _)| atom.matters[*at])
                .map(|(at, term)| (at, fit(bound, *term)))
                .collect()
        };
        let start = columns(&mut bound, &atoms[first], 0);
        let mut steps = Vec::new();
        let mut open: Vec<usize> = (0..atoms.len()).filter(|&at| at != first).collect();
        let mut calls: Vec<_> = rule.calls.iter().collect();
        loop {
            while let Some(at) =
                (calls.iter()).position(|(_, args, _)| args.iter().all(|term| known(&bound, term)))
            {
                let (prim, args, result) = calls.remove(at);
                steps.push(Step::Call {
                    prim: *prim,
                    args: args.clone(),
                    result: fit(&mut bound, *result),
                });
            }
            let score = |at: usize| {
                let atom = &atoms[at];
                let Schema {
                    key_len, columns, ..
                } = schema(atom.slot);
                let all = atom.terms[..*key_len].iter().all(|t| known(&bound, t));
                let indexed = (atom.terms.iter().zip(columns.iter()))
                    .filter(|(term, column)| column.indexed() && known(&bound, term));
                // A class says more than the head that many applications have.
                let classes = (atom.terms.iter().zip(columns.iter()))
                    .filter(|(term, column)| **column == Column::Class && known(&bound, term));
                (all, classes.count(), indexed.count())
            };
            // The first of those with the best score.
            let Some(next) = (open.iter().copied()).rev().max_by_key(|&at| score(at)) else {
                break;
            };
            let (all, _, indexed) = score(next);
            open.retain(|&at| at != next);
            let atom = &atoms[next];
            let step = StepAtom {
                slot: atom.slot,
                reads: atom.reads,
                only_old: next < first,
            };
            let Schema {
                key_len,
                columns: kinds,
                ..
            } = schema(atom.slot);
            steps.push(if all {
                Step::Get {
                    atom: step,
                    key: atom.terms[..*key_len].to_vec(),
                    columns: columns(&mut bound, atom, *key_len),
                }
            } else if indexed > 0 {
                let places = (atom.terms.iter().zip(kinds.iter()).enumerate())
                    .filter(|(_, (term, kind))| kind.indexed() && known(&bound, term))
                    .map(|(at, (term, kind))| (place(atom.slot, at), *kind, *term))
                    .collect();
                Step::Walk {
                    atom: step,
                    places,
                    columns: columns(&mut bound, atom, 0),
                }
            } else {
                Step::Scan {
                    atom: step,
                    columns: columns(&mut bound, atom, 0),
                }
            });
        }
        assert!(calls.is_empty(), "a call on what no atom binds");
        Plan {
            first: start,
            steps,
        }
    }
}

/// What the rows say if they are canonical, for tests: every live row is found by its key,
/// every class in it is a root, and it is in the bucket of each indexed word.
#[cfg(test)]
impl Relations {
    /// The rows of `table`, all columns of each.
    pub(super) fn rows_of(&self, table: Table) -> Vec<Vec<u32>> {
        (self.rows.iter().enumerate())
            .filter(|(_, row)| row.live && row.slot as usize == table.slot())
            .map(|(at, _)| self.cells_of(at as u32).iter().map(|c| c.word).collect())
            .collect()
    }

    pub(super) fn check(&self, host: &Host) {
        let mut linked = 0;
        for (at, row) in self.rows.iter().enumerate().filter(|(_, row)| row.live) {
            let slot = row.slot as usize;
            let schema = self.schema(slot);
            let cells = self.cells_of(at as u32);
            let key = cells[..schema.key_len].iter().map(|c| c.word);
            assert_eq!(Relations::find(self, slot, key), Some(at as u32));
            for (column, cell) in cells.iter().enumerate() {
                let kind = schema.columns[column];
                if kind == Column::Class {
                    assert_eq!(host.find(Id(cell.word)), Id(cell.word), "a stale class");
                }
                if kind.indexed() {
                    linked += 1;
                    let bucket = self.bucket(place(slot, column), kind, cell.word);
                    let mut cells = self.cells_in(bucket.expect("a bucket"));
                    assert!(cells.any(|c| c == row.start + column as u32));
                }
            }
        }
        let mut lens = 0;
        for class in 0..self.of_class.len() {
            let mut at = self.of_class[class];
            while at != NONE {
                lens += self.buckets[at as usize].len;
                assert_eq!(
                    self.cells_in(at).count(),
                    self.buckets[at as usize].len as usize
                );
                at = self.buckets[at as usize].next;
            }
        }
        lens += (self.of_symbol.values())
            .map(|&b| self.buckets[b as usize].len)
            .sum::<u32>();
        assert_eq!(lens, linked, "cells of dead rows in buckets");
    }
}
