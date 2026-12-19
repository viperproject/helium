//! The verifier's side of the e-graph: every term ever built, which class each
//! is in, and the **smart constructor**, the only way a term comes into being.
//!
//! egglog holds the same terms as rows of its tables, where the rules join over
//! them. What it does not offer cheaply is the reverse direction, from a class
//! to its terms and to what is known about it, which the prover asks all the
//! time. [`Host`] keeps that as flat vectors: a clone is a few `memcpy`s, and a
//! `find` is one load.
//!
//! The two sides stay equal by construction. New terms, unions and class values
//! are collected in [`Pending`] and handed to egglog together
//! ([`EGraph::flush`](super::EGraph)); unions egglog makes (by a rule or by
//! congruence) come back through its union-find log.

use std::sync::Arc;

use hashbrown::HashTable;
use rustc_hash::FxHasher;
use smallvec::SmallVec;

use super::symbols::{Head, HeadId, LitId, Symbols, TysId, ValueId, builtin_literals};
use super::{Id, Table};
use crate::dhash::{HashMap, HashSet};
use crate::verify::lang::{RecipeId, Symbolic};
use crate::verify::rewrite::Waiting;
use crate::vmir::BinOp;

/// `true` and `false`, and the units of arithmetic: the first terms of every
/// graph ([`builtin_literals`]).
pub(crate) const TRUE: Id = Id(0);
pub(crate) const FALSE: Id = Id(1);
const ZERO_INT: Id = Id(2);
const ONE_INT: Id = Id(3);
const ZERO_REAL: Id = Id(4);
const ONE_REAL: Id = Id(5);

/// A term, its operator and payload interned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Node<'a> {
    Fresh(u32),
    Lit(LitId),
    Bin(BinOp, [Id; 2]),
    Ite([Id; 3]),
    Cast(Id),
    App(HeadId, TysId, &'a [Id]),
}

const FRESH: u32 = 0;
const LIT: u32 = 1;
const BIN: u32 = 2;
const ITE: u32 = 3;
const CAST: u32 = 4;
const APP: u32 = 5;

const BIN_OPS: [BinOp; 12] = [
    BinOp::AddI,
    BinOp::AddR,
    BinOp::SubI,
    BinOp::SubR,
    BinOp::MulI,
    BinOp::MulR,
    BinOp::DivI,
    BinOp::DivR,
    BinOp::Mod,
    BinOp::LtI,
    BinOp::LtR,
    BinOp::Eq,
];

pub(crate) fn op_code(op: BinOp) -> u32 {
    op as u32
}

pub(crate) fn op_of(code: u32) -> BinOp {
    let op = BIN_OPS[code as usize];
    debug_assert_eq!(op as u32, code);
    op
}

/// The table a term is a row of, and how many leading words of its encoding are
/// not part of the row's key. `None`: a fresh value, which is in no table.
fn table_of(words: &[Id]) -> Option<(Table, usize)> {
    Some(match words[0].0 {
        FRESH => return None,
        LIT => (Table::Lit, 1),
        BIN => (Table::Bin, 1),
        ITE => (Table::Ite, 1),
        CAST => (Table::Cast, 1),
        APP => (Table::App(words.len() - 3), 1),
        tag => unreachable!("term tag {tag}"),
    })
}

/// Index of the first child in a term's encoding.
fn children_at(words: &[Id]) -> usize {
    match words[0].0 {
        FRESH | LIT => words.len(),
        BIN => 2,
        ITE | CAST => 1,
        _ => 3,
    }
}

/// Reads of the tables as of the last rebuild: from outside a run, or from a
/// rule's action, which sees the state the run started from.
pub(crate) trait Rows {
    fn get(&self, table: Table, key: &[Id]) -> Option<Id>;
}

/// What the host has done that egglog has not been told yet.
#[derive(Clone, Default)]
pub(super) struct Pending {
    /// New terms by their encoding, so that a term built twice before the next
    /// flush is one term.
    index: HashTable<Id>,
    /// They come with the generation they were built at.
    pub(super) nodes: Vec<(Id, u32)>,
    pub(super) unions: Vec<[Id; 2]>,
    /// Values to merge into classes.
    pub(super) values: Vec<(Id, ValueId)>,
}

impl Pending {
    pub(super) fn is_empty(&self) -> bool {
        self.nodes.is_empty() && self.unions.is_empty() && self.values.is_empty()
    }

    fn clear(&mut self) {
        self.index.clear();
        self.nodes.clear();
        self.unions.clear();
        self.values.clear();
    }
}

/// A set of id sequences, told apart exactly. Flat, like the terms of [`Host`],
/// so that copying a graph does not copy its keys one by one.
#[derive(Clone, Default)]
struct KeySet {
    words: Vec<Id>,
    /// Where key `i` ends in `words`; it starts where the one before ends.
    ends: Vec<usize>,
    index: HashTable<u32>,
}

impl KeySet {
    fn key<'a>(words: &'a [Id], ends: &[usize], i: u32) -> &'a [Id] {
        let i = i as usize;
        let start = if i == 0 { 0 } else { ends[i - 1] };
        &words[start..ends[i]]
    }

    fn contains(&self, key: &[Id]) -> bool {
        self.index
            .find(hash(key), |&i| Self::key(&self.words, &self.ends, i) == key)
            .is_some()
    }

    /// `false` if `key` is in the set already.
    fn insert(&mut self, key: &[Id]) -> bool {
        if self.contains(key) {
            return false;
        }
        let i = u32::try_from(self.ends.len()).expect("more than 2^32 keys");
        self.words.extend_from_slice(key);
        self.ends.push(self.words.len());
        let (words, ends) = (&self.words, &self.ends);
        self.index
            .insert_unique(hash(key), i, |&i| hash(Self::key(words, ends, i)));
        true
    }
}

/// What a binary operation is spelled as ([`Host::normalize_bin`]).
enum Binary {
    /// A class there already is.
    Class(Id),
    /// The negation of a class.
    Not(Id),
    /// A literal, as deep as this operand.
    Lit(LitId, Id),
    /// The operation itself, encoded.
    Row([Id; 4]),
}

/// See the module docs.
#[derive(Clone)]
pub(crate) struct Host {
    symbols: Arc<Symbols>,
    /// Every term's encoding, one after the other; term `i` is
    /// `words[starts[i]..starts[i + 1]]`. Children are the ids the term was
    /// built with, not necessarily canonical any more.
    words: Vec<Id>,
    starts: Vec<u32>,
    /// The class of every id: always the root itself, so a `find` is one load.
    class: Vec<Id>,
    /// The members of a class, as a ring.
    next: Vec<Id>,
    /// Per class root: what is known about its value, and how many quantifier
    /// instantiations deep its shallowest term is. New terms over the class are
    /// at least that deep; a trigger match goes by the generations of the terms
    /// themselves ([`Table::Depth`]).
    value: Vec<ValueId>,
    generation: Vec<u32>,
    /// Every id that stopped being a class root, in order.
    absorbed: Vec<Id>,
    /// Fresh values by their number.
    fresh: Vec<Option<Id>>,
    /// The generation of the instance being built, 0 outside one.
    pub(crate) building: u32,
    pending: Pending,
    /// Quantifiers built whose rules are not installed yet.
    new_recipes: Vec<RecipeId>,
    known_recipes: HashSet<RecipeId>,
    /// Instances already built and other one-time actions (see
    /// [`Self::first_time`]).
    done: KeySet,
    /// Matches found but not instantiated yet. Each copy of a graph has its own:
    /// a branch that assumes a guard wakes the match for itself only.
    pub(crate) waiting: Waiting,
    /// Whether this graph dies with the question it was made for.
    pub(crate) scratch: bool,
    /// The terms that are images of an address, with that address
    /// ([`AddressDef`](crate::verify::quant::AddressDef)).
    images: HashMap<Id, Id>,
    /// Whether an image became a real address since the last saturation, which adds
    /// neither a term nor a union but wakes the matches that wait for it.
    pub(super) image_named: bool,
}

impl Host {
    /// A graph of the builtin literals.
    pub(super) fn new(symbols: Arc<Symbols>) -> Self {
        let mut host = Self::vacant(symbols);
        host.starts.push(0);
        for lit in builtin_literals() {
            let lit = host.symbols.lit(&lit);
            let value = host.symbols.literal_value(lit);
            host.mint(&[Id(LIT), Id(lit.0)], value);
        }
        host
    }

    /// A stand-in left behind while the real host is lent to a run.
    pub(super) fn vacant(symbols: Arc<Symbols>) -> Self {
        Self {
            symbols,
            words: Vec::new(),
            starts: Vec::new(),
            class: Vec::new(),
            next: Vec::new(),
            value: Vec::new(),
            generation: Vec::new(),
            absorbed: Vec::new(),
            fresh: Vec::new(),
            building: 0,
            pending: Pending::default(),
            new_recipes: Vec::new(),
            known_recipes: HashSet::default(),
            done: KeySet::default(),
            waiting: Waiting::default(),
            scratch: false,
            images: HashMap::default(),
            image_named: false,
        }
    }

    pub(super) fn pending(&self) -> &Pending {
        &self.pending
    }

    /// Everything pending has been handed to egglog.
    pub(super) fn clear_pending(&mut self) {
        self.pending.clear();
    }

    pub(super) fn take_new_recipes(&mut self) -> Vec<RecipeId> {
        std::mem::take(&mut self.new_recipes)
    }

    // ---- Reading ------------------------------------------------------------

    pub(crate) fn symbols(&self) -> &Arc<Symbols> {
        &self.symbols
    }

    /// How many terms were ever built.
    pub(crate) fn len(&self) -> usize {
        self.class.len()
    }

    pub(crate) fn find(&self, id: Id) -> Id {
        self.class[id.index()]
    }

    pub(crate) fn absorbed(&self) -> &[Id] {
        &self.absorbed
    }

    /// Whether `true` and `false` are one class: the facts contradict each other.
    pub(crate) fn is_inconsistent(&self) -> bool {
        self.class[FALSE.index()] == TRUE
    }

    pub(crate) fn value(&self, id: Id) -> ValueId {
        self.value[self.find(id).index()]
    }

    pub(crate) fn generation(&self, id: Id) -> u32 {
        self.generation[self.find(id).index()]
    }

    fn encoding(&self, id: Id) -> &[Id] {
        let i = id.index();
        &self.words[self.starts[i] as usize..self.starts[i + 1] as usize]
    }

    /// The term built as `id`, with the children it was built with.
    pub(crate) fn node(&self, id: Id) -> Node<'_> {
        let words = self.encoding(id);
        match words[0].0 {
            FRESH => Node::Fresh(words[1].0),
            LIT => Node::Lit(LitId(words[1].0)),
            BIN => Node::Bin(op_of(words[1].0), [words[2], words[3]]),
            ITE => Node::Ite([words[1], words[2], words[3]]),
            CAST => Node::Cast(words[1]),
            _ => Node::App(HeadId(words[1].0), TysId(words[2].0), &words[3..]),
        }
    }

    /// [`Self::node`], decoded.
    pub(crate) fn term(&self, id: Id) -> Symbolic {
        let symbols = &self.symbols;
        match self.node(id) {
            Node::Fresh(n) => Symbolic::Fresh(n),
            Node::Lit(l) => Symbolic::Lit(symbols.literal(l)),
            Node::Bin(op, args) => Symbolic::Binary(op, args),
            Node::Ite(args) => Symbolic::Ite(args),
            Node::Cast(x) => Symbolic::RealCast(x),
            Node::App(head, tys, args) => {
                let tys = symbols.types(tys);
                match symbols.head_of(head) {
                    Head::Func(f) => Symbolic::FuncApp(f, tys, args.into()),
                    Head::Forall(r) => Symbolic::Forall(r, tys, args.into()),
                    Head::Coll(op) => Symbolic::Coll(tys, op, args.into()),
                    Head::CollLit(kind) => {
                        let ty = tys.into_iter().next().expect("one element type");
                        Symbolic::CollLit(kind, Box::new(ty), args[0])
                    }
                }
            }
        }
    }

    /// The terms of `id`'s class, by the ids they were built as. Terms that
    /// became congruent are all listed.
    pub(crate) fn members(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        let root = self.find(id);
        let mut at = Some(root);
        std::iter::from_fn(move || {
            let id = at?;
            at = Some(self.next[id.index()]).filter(|&n| n != root);
            Some(id)
        })
    }

    /// The encoding of `id` with canonical children, in `out`.
    fn canonical(&self, id: Id, out: &mut Vec<Id>) {
        out.clear();
        out.extend_from_slice(self.encoding(id));
        let first = children_at(out);
        for c in &mut out[first..] {
            *c = self.class[c.index()];
        }
        if out[0].0 == BIN && op_of(out[1].0) == BinOp::Eq && out[3] < out[2] {
            out.swap(2, 3);
        }
    }

    /// The row term `id` is stored as: its table and its key, canonical.
    pub(super) fn row(&self, id: Id, key: &mut Vec<Id>) -> Option<Table> {
        self.canonical(id, key);
        let (table, skip) = table_of(key)?;
        key.drain(..skip);
        Some(table)
    }

    /// Whether this is the first time `key` is asked about: for actions that need
    /// not be repeated.
    pub(crate) fn first_time(&mut self, key: &[Id]) -> bool {
        self.done.insert(key)
    }

    pub(crate) fn was_done(&self, key: &[Id]) -> bool {
        self.done.contains(key)
    }

    // ---- Images of addresses --------------------------------------------------

    /// Record that the term `id` was built only as the image of `address`.
    pub(crate) fn mark_image(&mut self, id: Id, address: Id) {
        self.images.insert(id, address);
    }

    /// The address the term `id` was built as the image of, if it was.
    pub(crate) fn image_of(&self, id: Id) -> Option<Id> {
        self.images.get(&id).copied()
    }

    /// Whether every term of the class was built as an image. One other term makes
    /// it a real address.
    fn is_image(&self, class: Id) -> bool {
        !self.images.is_empty() && self.members(class).all(|m| self.images.contains_key(&m))
    }

    /// The class is named as an address of its own: an image no longer.
    pub(crate) fn mark_real(&mut self, class: Id) {
        if self.is_image(class) {
            let terms: Vec<Id> = self.members(class).collect();
            for term in terms {
                self.images.remove(&term);
            }
            self.image_named = true;
        }
    }

    /// The real addresses an image class is an image of, sorted; `None` for a real
    /// address. Two images may be merged before either address is, and an address
    /// may itself be in a class of images by then.
    pub(crate) fn image_sources(&self, class: Id) -> Option<SmallVec<[Id; 2]>> {
        if !self.is_image(class) {
            return None;
        }
        let mut seen: SmallVec<[Id; 4]> = smallvec::smallvec![self.find(class)];
        let mut real = SmallVec::new();
        let mut next = 0;
        while let Some(&class) = seen.get(next) {
            next += 1;
            if !self.is_image(class) {
                real.push(class);
                continue;
            }
            for term in self.members(class) {
                let address = self.find(self.images[&term]);
                if !seen.contains(&address) {
                    seen.push(address);
                }
            }
        }
        real.sort_unstable();
        Some(real)
    }

    // ---- Unions -------------------------------------------------------------

    /// Merge the classes of `a` and `b`. `false` if they were one already.
    pub(crate) fn union(&mut self, a: Id, b: Id) -> bool {
        let merged = self.merge(a, b);
        if merged {
            self.pending.unions.push([a, b]);
        }
        merged
    }

    /// [`Self::union`] of two classes egglog has merged itself. The surviving
    /// root is the smaller id, as in egglog's union-find.
    pub(super) fn merge(&mut self, a: Id, b: Id) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return false;
        }
        let (keep, gone) = (a.min(b), a.max(b));
        let mut at = gone;
        loop {
            self.class[at.index()] = keep;
            at = self.next[at.index()];
            if at == gone {
                break;
            }
        }
        self.next.swap(keep.index(), gone.index());
        let shallower = self.generation[gone.index()].min(self.generation[keep.index()]);
        self.generation[keep.index()] = shallower;
        self.absorbed.push(gone);
        let value = self
            .symbols
            .merge(self.value[keep.index()], self.value[gone.index()]);
        self.set_value(keep, value);
        true
    }

    /// One contradictory class makes the whole graph contradictory, which is
    /// recorded in the graph itself, as `true == false`.
    fn set_value(&mut self, root: Id, value: ValueId) {
        self.value[root.index()] = value;
        if value == ValueId::INCONSISTENT {
            self.union(TRUE, FALSE);
        }
    }

    /// Learn that the value of `id` is also described by `value`.
    pub(crate) fn refine(&mut self, id: Id, value: ValueId) {
        let root = self.find(id);
        let merged = self.symbols.merge(self.value[root.index()], value);
        if merged != self.value[root.index()] {
            self.pending.values.push((root, merged));
            self.set_value(root, merged);
        }
    }

    // ---- Building terms -------------------------------------------------------

    fn mint(&mut self, words: &[Id], value: ValueId) -> Id {
        let id = Id::from(self.len());
        let depth = words[children_at(words)..]
            .iter()
            .map(|&c| self.generation(c))
            .fold(self.building, u32::max);
        self.words.extend_from_slice(words);
        self.starts.push(self.words.len() as u32);
        self.class.push(id);
        self.next.push(id);
        self.value.push(value);
        self.generation.push(depth);
        self.pending.nodes.push((id, depth));
        if value != ValueId::UNKNOWN {
            self.pending.values.push((id, value));
        }
        if words[0].0 != FRESH {
            let (words, starts) = (&self.words, &self.starts);
            let encoding = |id: &Id| {
                let i = id.index();
                hash(&words[starts[i] as usize..starts[i + 1] as usize])
            };
            let h = encoding(&id);
            self.pending.index.insert_unique(h, id, encoding);
        }
        id
    }

    /// The class of the term encoded by `words` (children canonical), if it has
    /// been built.
    fn lookup(&self, rows: &impl Rows, words: &[Id]) -> Option<Id> {
        let (table, skip) = table_of(words)?;
        rows.get(table, &words[skip..])
            // An equality is stored once, its operands in the order their ids had
            // then; a later union may have reversed it.
            .or_else(|| match words {
                [tag, op, l, r] if table == Table::Bin && op_of(op.0) == BinOp::Eq => {
                    debug_assert_eq!(tag.0, BIN);
                    rows.get(table, &[*op, *r, *l])
                }
                _ => None,
            })
            .or_else(|| {
                self.pending
                    .index
                    .find(hash(words), |&id| self.encoding(id) == words)
                    .copied()
            })
            .map(|id| self.find(id))
    }

    fn build(&mut self, rows: &impl Rows, words: &[Id], value: ValueId) -> Id {
        match self.lookup(rows, words) {
            Some(id) => id,
            None => self.mint(words, value),
        }
    }

    pub(crate) fn fresh(&mut self, n: u32) -> Id {
        let slot = n as usize;
        if self.fresh.len() <= slot {
            self.fresh.resize(slot + 1, None);
        }
        match self.fresh[slot] {
            Some(id) => self.find(id),
            None => {
                let id = self.mint(&[Id(FRESH), Id(n)], ValueId::UNKNOWN);
                self.fresh[slot] = Some(id);
                id
            }
        }
    }

    pub(crate) fn lit(&mut self, rows: &impl Rows, lit: LitId) -> Id {
        match lit {
            LitId::TRUE => return self.find(TRUE),
            LitId::FALSE => return self.find(FALSE),
            _ => {}
        }
        let words = [Id(LIT), Id(lit.0)];
        match self.lookup(rows, &words) {
            Some(id) => id,
            None => {
                let value = self.symbols.literal_value(lit);
                self.mint(&words, value)
            }
        }
    }

    /// A literal some term of class `of` folds to: as deep as that class, and as
    /// the instance being built.
    pub(crate) fn lit_of(&mut self, rows: &impl Rows, lit: LitId, of: Id) -> Id {
        let depth = self.generation(of).max(self.building);
        let outer = std::mem::replace(&mut self.building, depth);
        let id = self.lit(rows, lit);
        self.building = outer;
        id
    }

    pub(crate) fn bin(&mut self, rows: &impl Rows, op: BinOp, l: Id, r: Id) -> Id {
        match self.normalize_bin(op, l, r) {
            Binary::Class(id) => id,
            Binary::Not(b) => self.not(rows, b),
            Binary::Lit(lit, of) => self.lit_of(rows, lit, of),
            Binary::Row(words) => self.build(rows, &words, ValueId::UNKNOWN),
        }
    }

    /// What `op(l, r)` is spelled as, for building it and for looking it up.
    fn normalize_bin(&self, op: BinOp, l: Id, r: Id) -> Binary {
        let (mut l, mut r) = (self.find(l), self.find(r));
        if op == BinOp::Eq && r < l {
            std::mem::swap(&mut l, &mut r);
        }
        if let Some(id) = bin_identity(op, l, r) {
            return Binary::Class(self.find(id));
        }
        if op == BinOp::Eq && l == FALSE {
            return Binary::Not(r);
        }
        if let Some(lit) = self.symbols.fold_binary(op, self.value(l), self.value(r)) {
            let deeper = if self.generation(l) < self.generation(r) {
                r
            } else {
                l
            };
            return Binary::Lit(lit, deeper);
        }
        Binary::Row([Id(BIN), Id(op_code(op)), l, r])
    }

    pub(crate) fn not(&mut self, rows: &impl Rows, b: Id) -> Id {
        self.ite(rows, b, FALSE, TRUE)
    }

    pub(crate) fn ite(&mut self, rows: &impl Rows, c: Id, t: Id, e: Id) -> Id {
        let (c, t, e) = (self.find(c), self.find(t), self.find(e));
        if let Some(id) = ite_identity(c, t, e) {
            return self.find(id);
        }
        let value = self
            .symbols
            .join(self.value(t), self.value(e))
            .unwrap_or(ValueId::UNKNOWN);
        self.build(rows, &[Id(ITE), c, t, e], value)
    }

    pub(crate) fn cast(&mut self, rows: &impl Rows, x: Id) -> Id {
        let x = self.find(x);
        if let Some(lit) = self.symbols.fold_cast(self.value(x)) {
            return self.lit_of(rows, lit, x);
        }
        self.build(rows, &[Id(CAST), x], ValueId::UNKNOWN)
    }

    /// A tester its argument decides is a term like any other, merged with its
    /// verdict right away: a trigger may ask for the application.
    pub(crate) fn app(&mut self, rows: &impl Rows, head: HeadId, tys: TysId, args: &[Id]) -> Id {
        let id = self.build_app(rows, head, tys, args);
        // Outside an instance it is the program that names the term. A scratch graph
        // is also built from ground's instances, and is told which are images
        // (`BlockScratch::import`).
        if self.building == 0 && !self.scratch {
            self.mark_real(id);
        }
        match self.decided_test(head, args) {
            Some(holds) => {
                self.union(id, holds);
                self.find(id)
            }
            None => id,
        }
    }

    fn build_app(&mut self, rows: &impl Rows, head: HeadId, tys: TysId, args: &[Id]) -> Id {
        let mut words = smallvec::SmallVec::<[Id; 12]>::new();
        words.extend([Id(APP), Id(head.0), Id(tys.0)]);
        words.extend(args.iter().map(|&a| self.find(a)));
        if let Some(id) = self.lookup(rows, &words) {
            return id;
        }
        let value = self.symbols.initial_value(head, tys);
        if let Head::Forall(recipe) = self.symbols.head_of(head)
            && self.known_recipes.insert(recipe)
        {
            self.new_recipes.push(recipe);
        }
        self.mint(&words, value)
    }

    /// The verdict of the application if `head` is a tester its argument's
    /// possible variants decide.
    fn decided_test(&self, head: HeadId, args: &[Id]) -> Option<Id> {
        let &[arg] = args else { return None };
        let holds =
            self.symbols.is_sole_tester(head) || self.symbols.test(head, self.value(arg))?;
        Some(if holds { TRUE } else { FALSE })
    }

    // ---- Looking terms up, without building ------------------------------------

    /// The class `node` is in, if the graph holds it or can tell without it.
    pub(crate) fn peek(&self, rows: &impl Rows, node: Node<'_>) -> Option<Id> {
        let words: smallvec::SmallVec<[Id; 12]> = match node {
            Node::Fresh(n) => {
                let id = *self.fresh.get(n as usize)?;
                return id.map(|id| self.find(id));
            }
            Node::Lit(l) => smallvec::smallvec![Id(LIT), Id(l.0)],
            Node::Bin(op, [l, r]) => match self.normalize_bin(op, l, r) {
                Binary::Class(id) => return Some(id),
                Binary::Not(b) => return self.peek(rows, Node::Ite([b, FALSE, TRUE])),
                Binary::Lit(lit, _) => return self.peek(rows, Node::Lit(lit)),
                Binary::Row(words) => words.into_iter().collect(),
            },
            Node::Ite([c, t, e]) => {
                let (c, t, e) = (self.find(c), self.find(t), self.find(e));
                if let Some(id) = ite_identity(c, t, e) {
                    return Some(self.find(id));
                }
                smallvec::smallvec![Id(ITE), c, t, e]
            }
            Node::Cast(x) => {
                if let Some(lit) = self.symbols.fold_cast(self.value(x)) {
                    return self.peek(rows, Node::Lit(lit));
                }
                smallvec::smallvec![Id(CAST), self.find(x)]
            }
            Node::App(head, tys, args) => {
                if let Some(holds) = self.decided_test(head, args) {
                    return Some(self.find(holds));
                }
                let mut words = smallvec::smallvec![Id(APP), Id(head.0), Id(tys.0)];
                words.extend(args.iter().map(|&a| self.find(a)));
                words
            }
        };
        self.lookup(rows, &words)
    }
}

fn hash(words: &[Id]) -> u64 {
    use std::hash::Hasher as _;
    let mut h = FxHasher::default();
    for w in words {
        h.write_u32(w.0);
    }
    h.finish()
}

/// What `op(l, r)` equals whatever the values of its operands are, as far as
/// their classes tell: the units, the absorbing zeros, and both operands being
/// the same. No `x / x` and no `0 / x`, which are unspecified at zero.
pub(crate) fn bin_identity(op: BinOp, l: Id, r: Id) -> Option<Id> {
    use BinOp::*;
    let pick = |holds: bool, id: Id| holds.then_some(id);
    let (zero, one) = match op {
        AddR | SubR | MulR | DivR => (ZERO_REAL, ONE_REAL),
        _ => (ZERO_INT, ONE_INT),
    };
    match op {
        AddI | AddR => pick(r == zero, l).or(pick(l == zero, r)),
        SubI | SubR => pick(r == zero, l).or(pick(l == r, zero)),
        MulI | MulR => pick(r == one, l)
            .or(pick(l == one, r))
            .or(pick(l == zero || r == zero, zero)),
        DivI | DivR => pick(r == one, l),
        LtI | LtR => pick(l == r, FALSE),
        Eq => pick(l == r, TRUE)
            .or(pick(l == TRUE, r))
            .or(pick(r == TRUE, l)),
        Mod => None,
    }
}

/// What `ite(c, t, e)` equals, as far as the classes of its parts tell.
pub(crate) fn ite_identity(c: Id, t: Id, e: Id) -> Option<Id> {
    match (c, t, e) {
        (TRUE, _, _) => Some(t),
        (FALSE, _, _) => Some(e),
        _ if t == e => Some(t),
        (_, TRUE, FALSE) => Some(c),
        (_, _, FALSE) if t == c => Some(c),
        (_, TRUE, _) if e == c => Some(c),
        (_, _, TRUE) if t == c => Some(TRUE),
        (_, FALSE, _) if e == c => Some(FALSE),
        _ => None,
    }
}
