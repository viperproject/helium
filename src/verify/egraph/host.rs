//! The verifier's side of the e-graph: every term, which class each is in, and the
//! **smart constructor**, the only way a term comes into being.
//!
//! It also goes from a class to its terms and to what is known about it, which the
//! prover asks all the time. [`Host`] keeps that as flat vectors: a clone is a few
//! `memcpy`s, and a `find` is one load.
//!
//! [`Relations`](super::Relations) has the same terms as rows, for the rules. New terms
//! and class values are collected in [`Pending`] and written to the rows together
//! ([`EGraph::rebuild`](super::EGraph::rebuild)). Which terms are equal is only here:
//! the rows follow the log of [`Host::absorbed`] ids, and a rule or congruence makes a
//! union by calling [`Host::union`].
//!
//! What an operator, a cast or an `ite` equals because of what is known about its
//! operands is the host's part: the constructors fold a term as it is built, and
//! [`Host::fold`] folds it again when an operand changes. So a sum whose parts
//! become numbers folds at once, however long it is, with one update
//! of the rows after it. The other direction is there where it needs no search
//! ([`Host::decide_parts`]): an `==` that becomes `true` merges its operands, an `ite`
//! that cannot equal one of its arms decides its condition, and a sum gives an operand
//! where the rest of it folds.
//!
//! The host also answers questions by folding alone ([`Host::decide`]): it assumes
//! something, folds what follows, and takes everything back.

use std::sync::Arc;

use hashbrown::HashTable;
use indexmap::{IndexMap, IndexSet};
use rustc_hash::{FxBuildHasher, FxHasher};

use super::generation::GenerationId;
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

/// Whether a term equals what the values of its operands say it does.
fn folds(words: &[Id]) -> bool {
    matches!(words[0].0, BIN | ITE | CAST)
}

/// Reads of the tables as of the last rebuild: from outside a run, or from a
/// rule's action, which sees the state the run started from.
pub(crate) trait Rows {
    /// What a row with this key is mapped to.
    fn get(&self, table: Table, key: &[Id]) -> Option<Id>;

    /// The generation of the application with this key (head, types, arguments).
    fn generation(&self, key: &[Id]) -> Option<GenerationId>;
}

/// What is left to do before the terms and the rows agree
/// ([`EGraph::rebuild`](super::EGraph::rebuild)): the terms and
/// values that no row says yet, and what the host has to fold first.
#[derive(Clone, Default)]
pub(super) struct Pending {
    /// New terms by their encoding, so that a term built twice before the next
    /// flush is one term.
    index: HashTable<Id>,
    /// They come with the generation they were built at.
    pub(super) nodes: Vec<(Id, GenerationId)>,
    /// Applications that were built again at a lower generation, by the key
    /// of their row of [`Table::App`] (head, types, arguments), in the
    /// order they were first lowered: the generation to give the row.
    pub(super) shallower: IndexMap<Box<[Id]>, GenerationId, FxBuildHasher>,
    /// Values to merge into classes.
    pub(super) values: Vec<(Id, ValueId)>,
    /// Ids whose class changed since the terms over them were last folded. A set, so
    /// that these are folded once, however often the class changes in between.
    changed: IndexSet<Id, FxBuildHasher>,
}

impl Pending {
    pub(super) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
            && self.shallower.is_empty()
            && self.values.is_empty()
            && self.changed.is_empty()
    }

    /// Whether nothing of this is written to the rows.
    pub(super) fn has_no_rows(&self, host: &Host) -> bool {
        self.shallower.is_empty()
            && self.values.is_empty()
            && (self.nodes.iter()).all(|&(id, _)| table_of(host.encoding(id)).is_none())
    }

    /// The numbers of arguments of the new applications.
    pub(super) fn arities(&self, host: &Host) -> Vec<usize> {
        let mut arities = Vec::new();
        for &(id, _) in &self.nodes {
            if let Some((Table::App(n), _)) = table_of(host.encoding(id))
                && !arities.contains(&n)
            {
                arities.push(n);
            }
        }
        arities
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

    /// Which key `key` is, in the order they were added.
    fn position(&self, key: &[Id]) -> Option<usize> {
        self.index
            .find(hash(key), |&i| Self::key(&self.words, &self.ends, i) == key)
            .map(|&i| i as usize)
    }
}

/// For every id, the operators, casts and `ite`s that were built over it: the
/// terms to fold again when its class changes. Lists linked through one vector,
/// so that copying a graph does not copy them one by one.
#[derive(Clone, Default)]
struct Uses {
    /// Per id, where its last use is in `links`.
    last: Vec<Option<u32>>,
    /// A user, and where the use before it is.
    links: Vec<(Id, Option<u32>)>,
}

impl Uses {
    fn add(&mut self, id: Id, user: Id) {
        let at = u32::try_from(self.links.len()).expect("more than 2^32 uses");
        let before = self.last[id.index()].replace(at);
        self.links.push((user, before));
    }

    /// Take back the last [`Self::add`], which was of `id`.
    fn remove_last(&mut self, id: Id) {
        let (_, before) = self.links.pop().expect("a use");
        self.last[id.index()] = before;
    }

    fn of(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        let mut at = self.last[id.index()];
        std::iter::from_fn(move || {
            let (user, before) = self.links[at? as usize];
            at = before;
            Some(user)
        })
    }
}

/// What folding knows of a goal on a path ([`Host::decide`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Answer {
    /// The path contradicts itself, so every goal holds there.
    Unreachable,
    Holds,
    /// The goal is false, and the graph knows the path already.
    Fails,
}

/// A question while it is asked ([`Host::decide`]).
#[derive(Clone, Default)]
struct Question {
    /// All that changed since it began, oldest first.
    changes: Vec<Change>,
    /// Whether what is assumed contradicts what is known. Only noted: to merge
    /// `true` with `false` would take a walk over all that is known to hold.
    contradiction: bool,
}

/// What [`Host::take_back`] has to undo, besides the terms built since.
#[derive(Clone, Copy)]
enum Change {
    /// The second root's class went into the first's.
    Merge(Id, Id),
    /// What a root had before.
    Value(Id, ValueId),
    Generation(Id, GenerationId),
}

/// What a binary operation is spelled as ([`Host::normalize_bin`]).
enum Binary {
    /// A class there already is.
    Class(Id),
    /// The negation of a class.
    Not(Id),
    /// A literal.
    Lit(LitId),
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
    /// Per class root: what is known about its value, and the least generation
    /// of its terms ([`generation`](super::generation)). New terms over the
    /// class are at least that deep; a trigger match goes by the generations of
    /// the terms themselves ([`Table::App`]).
    value: Vec<ValueId>,
    generation: Vec<GenerationId>,
    /// Every id that stopped being a class root, in order.
    absorbed: Vec<Id>,
    uses: Uses,
    /// Fresh values by their number.
    fresh: Vec<Option<Id>>,
    /// The generation of the instance being built, 0 outside one.
    pub(crate) building: GenerationId,
    pending: Pending,
    /// Quantifiers built whose rules are not installed yet.
    new_recipes: Vec<RecipeId>,
    known_recipes: HashSet<RecipeId>,
    /// For each quantifier stated here
    /// ([`RecipeTable::quantifier`](crate::verify::quant::RecipeTable::quantifier)):
    /// the recipe this graph saw it as first.
    stated: HashMap<RecipeId, RecipeId>,
    /// Instances already built and other one-time actions (see
    /// [`Self::first_time`]), and the generation each was taken at
    /// ([`Self::taken_at`]).
    done: KeySet,
    done_at: Vec<GenerationId>,
    /// Matches found but not instantiated yet. Each copy of a graph has its own:
    /// a branch that assumes a guard wakes the match for itself only.
    pub(crate) waiting: Waiting,
    /// Whether this graph dies with the question it was made for.
    pub(crate) scratch: bool,
    /// The question being asked, if any. All that changes is taken back after it.
    question: Option<Question>,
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
            uses: Uses::default(),
            fresh: Vec::new(),
            building: GenerationId::INPUT,
            pending: Pending::default(),
            new_recipes: Vec::new(),
            known_recipes: HashSet::default(),
            stated: HashMap::default(),
            done: KeySet::default(),
            done_at: Vec::new(),
            waiting: Waiting::default(),
            scratch: false,
            question: None,
        }
    }

    pub(super) fn pending(&self) -> &Pending {
        &self.pending
    }

    /// What is to be written to the rows. The caller does that now.
    pub(super) fn take_pending(&mut self) -> Pending {
        assert!(
            self.pending.changed.is_empty(),
            "pending terms must be folded before they are written to the rows"
        );
        std::mem::take(&mut self.pending)
    }

    pub(super) fn take_new_recipes(&mut self) -> Vec<RecipeId> {
        std::mem::take(&mut self.new_recipes)
    }

    /// Note that the quantifier `quantifier` is stated here as `recipe`.
    /// Returns the recipe this graph saw it as first, if that is another.
    pub(super) fn state_as(&mut self, quantifier: RecipeId, recipe: RecipeId) -> Option<RecipeId> {
        let first = *self.stated.entry(quantifier).or_insert(recipe);
        (first != recipe).then_some(first)
    }

    // ---- Reading ------------------------------------------------------------

    pub(crate) fn symbols(&self) -> &Arc<Symbols> {
        &self.symbols
    }

    /// How many terms there are.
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
        self.class[FALSE.index()] == TRUE || self.question.as_ref().is_some_and(|q| q.contradiction)
    }

    pub(crate) fn value(&self, id: Id) -> ValueId {
        self.value[self.find(id).index()]
    }

    pub(crate) fn generation(&self, id: Id) -> GenerationId {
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
    /// not be repeated. Recorded as taken from the input, so that
    /// [`Self::taken_at`] never calls for one of these again.
    pub(crate) fn first_time(&mut self, key: &[Id]) -> bool {
        let first = self.done.insert(key);
        if first {
            self.done_at.push(GenerationId::INPUT);
        }
        first
    }

    /// The generation the action `key` was last taken at, if it was taken.
    /// One taken from a match that has become shallower since is taken again
    /// ([`Self::built_again`]).
    pub(crate) fn taken_at(&self, key: &[Id]) -> Option<GenerationId> {
        self.done.position(key).map(|i| self.done_at[i])
    }

    /// The action `key` is taken at `generation`.
    pub(crate) fn take_at(&mut self, key: &[Id], generation: GenerationId) {
        match self.done.position(key) {
            Some(i) => self.done_at[i] = generation,
            None => {
                self.done.insert(key);
                self.done_at.push(generation);
            }
        }
    }

    // ---- Unions -------------------------------------------------------------

    /// Merge the classes of `a` and `b`. `false` if they were one already. The surviving
    /// root is the smaller id.
    pub(crate) fn union(&mut self, a: Id, b: Id) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return false;
        }
        let (keep, gone) = (a.min(b), a.max(b));
        let value = self
            .symbols
            .merge(self.value[keep.index()], self.value[gone.index()]);
        if self.note_contradiction(value) {
            return true;
        }
        // The terms over a side fold differently if it learns a value. A side that is
        // merged with `true` or `0` always learns one, because only the class of a
        // literal has its value. If no side learns one, only terms over both can fold,
        // such as `x == y`, and they are found from the smaller side. (`x == false`
        // folds to the negation of the class of `x`, whose id may change here. Congruence
        // finds that the negations by both ids are one.)
        let [keep_learns, gone_learns] = [keep, gone].map(|root| self.value(root) != value);
        if keep_learns {
            self.queue_class(keep);
        }
        if gone_learns {
            self.queue_class(gone);
        }
        if !keep_learns && !gone_learns {
            self.queue_class(self.smaller_class(keep, gone));
        }
        let mut at = gone;
        loop {
            self.class[at.index()] = keep;
            at = self.next[at.index()];
            if at == gone {
                break;
            }
        }
        self.next.swap(keep.index(), gone.index());
        let shallower = self
            .symbols
            .generation_min(self.generation[gone.index()], self.generation[keep.index()]);
        self.set_generation(keep, shallower);
        self.absorbed.push(gone);
        self.note(Change::Merge(keep, gone));
        if keep_learns {
            self.set_value(keep, value);
        }
        true
    }

    /// The class of root `a` or of root `b`, whichever is less work to queue: its
    /// members and the terms over them. Walks both in step, so only twice as far as
    /// that.
    fn smaller_class(&self, a: Id, b: Id) -> Id {
        let work = |root| {
            self.members(root)
                .flat_map(|id| std::iter::once(id).chain(self.uses.of(id)))
        };
        let mut other = work(b);
        if work(a).all(|_| other.next().is_some()) {
            a
        } else {
            b
        }
    }

    /// The terms over the members of this class are to be folded again.
    fn queue_class(&mut self, root: Id) {
        let mut at = root;
        loop {
            self.pending.changed.insert(at);
            at = self.next[at.index()];
            if at == root {
                break;
            }
        }
    }

    /// One contradictory class makes the whole graph contradictory, which is
    /// recorded in the graph itself, as `true == false`.
    fn set_value(&mut self, root: Id, value: ValueId) {
        self.note(Change::Value(root, self.value[root.index()]));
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
            if !self.note_contradiction(merged) {
                self.queue_class(root);
                self.set_value(root, merged);
            }
        }
    }

    /// Fold the terms whose operands have changed since they were built or last
    /// folded, until none is left: they equal what they would be built as now, and what
    /// is known of them is known of their parts ([`Self::decide_parts`]).
    /// A literal is as deep as the class that folds to it, so that the next
    /// instance is not handed a shallower binding than the term it comes from.
    ///
    /// What was queued last goes first: in a question, a contradiction is found where
    /// the last changes lead. There, all that is assumed is taken apart before that.
    pub(super) fn fold(&mut self, rows: &impl Rows) {
        if self.question.is_some() {
            self.take_apart(rows);
        }
        while let Some(changed) = self.pending.changed.pop() {
            self.decide_parts(rows, changed);
            let users: Vec<_> = self.uses.of(changed).collect();
            for user in users {
                if self.is_inconsistent() {
                    self.pending.changed.clear();
                    return;
                }
                self.fold_again(rows, user);
            }
        }
    }

    /// Fold every term once more. Up to congruence nothing may change by it:
    /// [`Self::union`] and [`Self::refine`] queue all that can.
    #[cfg(test)]
    pub(super) fn fold_all(&mut self, rows: &impl Rows) {
        self.pending
            .changed
            .extend((0..self.len()).map(|i| Id(i as u32)));
        self.fold(rows);
    }

    fn fold_again(&mut self, rows: &impl Rows, id: Id) {
        let depth = self.generation(id);
        let folded = match self.node(id) {
            Node::Bin(op, [l, r]) => self.fold_bin(rows, op, l, r, depth).ok(),
            Node::Ite([c, t, e]) => {
                let folded = self.fold_ite(c, t, e).ok();
                if folded.is_none() {
                    self.refine(id, self.ite_value(t, e));
                }
                folded
            }
            Node::Cast(x) => self.fold_cast(rows, x, depth),
            _ => unreachable!("only a term that folds is a use"),
        };
        if let Some(folded) = folded {
            self.union(id, folded);
        }
        self.decide_parts(rows, id);
    }

    /// What the changed terms say of their parts ([`Self::decide_parts`]), and what
    /// those say of theirs.
    fn take_apart(&mut self, rows: &impl Rows) {
        let mut at = 0;
        while let Some(&id) = self.pending.changed.get_index(at) {
            self.decide_parts(rows, id);
            at += 1;
        }
    }

    /// What is known of term `id` says something about its parts: the sides of an
    /// equality that holds are one class, and an arm whose value excludes the value of
    /// the `ite` is not the one taken, so the condition is decided. Over booleans this
    /// is how `a && b`, `a || b` and `!a` decompose (they are `ite`s): a false
    /// `c ==> e` makes `c` true and `e` false, however many of them are nested. When
    /// both arms are excluded the condition is decided both ways, which is the
    /// contradiction: `ite(c, 1, 2) == 0` is refuted without a split on `c`.
    ///
    /// On constructors this inverts a tower of `ite`s (an enum snapshot) equated with
    /// one construction: each arm of another variant decides its guard, and folding
    /// exposes the next level.
    ///
    /// An operand of a sum or difference is known where the rest folds to a number or a
    /// class. The rules that cancel an operand cannot find it there: from `a == b + c`
    /// they find `c` as `a - b`, but that is no term to match where it folds: to `2` once
    /// `a` is `3` and `b` is `1`, and to `0` once `a` and `b` are one class.
    ///
    /// This ends: every step merges two classes, no term is built but a number, and an
    /// operand gets a number only once, as a second one is a contradiction.
    fn decide_parts(&mut self, rows: &impl Rows, id: Id) {
        match self.node(id) {
            Node::Bin(BinOp::Eq, [l, r]) if self.find(id) == TRUE => {
                self.union(l, r);
            }
            Node::Bin(op, [l, r]) => {
                // `l + r == whole` or `l - r == whole`.
                let (undo_r, undo_l) = match op {
                    BinOp::AddI => (BinOp::SubI, (BinOp::SubI, id, l)),
                    BinOp::AddR => (BinOp::SubR, (BinOp::SubR, id, l)),
                    BinOp::SubI => (BinOp::AddI, (BinOp::SubI, l, id)),
                    BinOp::SubR => (BinOp::AddR, (BinOp::SubR, l, id)),
                    _ => return,
                };
                // Nothing is left to find where all three are numbers. If they do not fit,
                // folding the sum finds the contradiction.
                if ([l, r, id].iter()).all(|&t| self.symbols.is_known(self.value(t))) {
                    return;
                }
                for (operand, (op, a, b)) in [(l, (undo_r, id, r)), (r, undo_l)] {
                    let depth =
                        (self.symbols).generation_max(self.generation(a), self.generation(b));
                    if let Ok(value) = self.fold_bin(rows, op, a, b, depth) {
                        self.union(operand, value);
                    }
                }
            }
            Node::Ite([c, t, e]) => {
                for (arm, taken) in [(t, FALSE), (e, TRUE)] {
                    if self.symbols.differ(self.value(arm), self.value(id)) {
                        self.union(c, taken);
                    }
                }
            }
            _ => {}
        }
    }

    // ---- Questions ------------------------------------------------------------

    /// What folding says about `goal` where every literal of `path` holds: the
    /// literals are assumed, then that `goal` is false, and everything is taken back.
    /// So a question costs what follows from the assumptions and not what a copy of
    /// the graph does. First they are only taken apart: that is cheap, and two of them
    /// that exclude each other need nothing of what is built over them.
    pub(super) fn decide(
        &mut self,
        rows: &impl Rows,
        path: &[(Id, bool)],
        goal: Id,
    ) -> Option<Answer> {
        assert!(
            self.pending.is_empty(),
            "a question is asked between rebuilds"
        );
        self.ask(path, goal, |host| host.take_apart(rows))
            .or_else(|| self.ask(path, goal, |host| host.fold(rows)))
    }

    /// [`Self::decide`], with `follow` to find what follows from what was assumed.
    fn ask(&mut self, path: &[(Id, bool)], goal: Id, follow: impl Fn(&mut Self)) -> Option<Answer> {
        let terms = self.len();
        self.question = Some(Question::default());
        for &(id, holds) in path {
            self.union(id, if holds { TRUE } else { FALSE });
        }
        let known = self.pending.is_empty() && self.find(goal) == FALSE;
        follow(self);
        let answer = if self.is_inconsistent() {
            Some(Answer::Unreachable)
        } else {
            self.union(goal, FALSE);
            follow(self);
            if self.is_inconsistent() {
                Some(Answer::Holds)
            } else {
                known.then_some(Answer::Fails)
            }
        };
        self.take_back(terms);
        answer
    }

    fn note(&mut self, change: Change) {
        if let Some(question) = &mut self.question {
            question.changes.push(change);
        }
    }

    /// Whether a question is being asked and a class of this value contradicts what it
    /// assumes. That is noted, and the caller need not change anything.
    fn note_contradiction(&mut self, value: ValueId) -> bool {
        match &mut self.question {
            Some(question) if value == ValueId::INCONSISTENT => {
                question.contradiction = true;
                true
            }
            _ => false,
        }
    }

    fn set_generation(&mut self, root: Id, generation: GenerationId) {
        self.note(Change::Generation(root, self.generation[root.index()]));
        self.generation[root.index()] = generation;
    }

    /// Back to when [`Self::decide`] began, with this many terms.
    fn take_back(&mut self, terms: usize) {
        let question = self.question.take().expect("a question");
        for change in question.changes.into_iter().rev() {
            match change {
                Change::Value(root, value) => self.value[root.index()] = value,
                Change::Generation(root, generation) => self.generation[root.index()] = generation,
                Change::Merge(keep, gone) => {
                    // Swapping them back takes the ring apart again.
                    self.next.swap(keep.index(), gone.index());
                    let mut at = gone;
                    loop {
                        self.class[at.index()] = gone;
                        at = self.next[at.index()];
                        if at == gone {
                            break;
                        }
                    }
                    self.absorbed.pop();
                }
            }
        }
        while self.len() > terms {
            self.unmint();
        }
        self.pending = Pending::default();
    }

    /// Take back the last term, which is in a class of its own again.
    fn unmint(&mut self) {
        self.starts.pop();
        let words = self
            .words
            .split_off(*self.starts.last().expect("a start") as usize);
        if folds(&words) {
            for &child in words[children_at(&words)..].iter().rev() {
                self.uses.remove_last(child);
            }
        }
        self.class.pop();
        self.next.pop();
        self.value.pop();
        self.generation.pop();
        self.uses.last.pop();
    }

    // ---- Building terms -------------------------------------------------------

    /// The generation of the term `words` if it is built now: as deep as its
    /// children, and as the instance being built.
    fn generation_now(&self, words: &[Id]) -> GenerationId {
        words[children_at(words)..]
            .iter()
            .map(|&c| self.generation(c))
            .fold(self.building, |a, b| self.symbols.generation_max(a, b))
    }

    /// The term `words`, of class `class`, is built again. It becomes as
    /// shallow as it is built now, whoever builds it: the program, an
    /// instance or the unfolding of a call.
    ///
    /// A term the program states is a term of the input from here on, as
    /// shallow as its children: otherwise a term an instance happened to
    /// build first would stay as deep as that instance, and what is proved
    /// would depend on what was proved before. What follows from such a term
    /// follows it: its row of [`Table::App`] changes, the rules that read
    /// it are found again, and what was built from the term when it was
    /// deeper is built again and lowers what it builds in turn: an instance
    /// or the unfolding of a call ([`Self::taken_at`]), and the fields of a
    /// construction. So a term is as deep as the instances from a stated
    /// term to it, in whatever order the program stated them, as it is for a
    /// solver that is given the terms afresh for every query.
    ///
    /// Only to a generation that is no deeper in any respect. The least of
    /// two that differ both ways (one through this trigger set, one through
    /// that) is the generation of neither derivation, and under it both sets
    /// would match again. Of two such derivations the first decides how deep
    /// the term is (`known_limitations/quantifiers`).
    fn built_again(&mut self, rows: &impl Rows, words: &[Id], class: Id) {
        let now = self.generation_now(words);
        if (self.symbols).generation_shallower(now, self.generation[class.index()]) {
            self.set_generation(class, now);
        }
        let Some((Table::App(_), skip)) = table_of(words) else {
            return;
        };
        let key = &words[skip..];
        // What the term's row says once everything pending is flushed: a
        // lowering since the last flush, else the row, else the generation of
        // a term that is new since then and has no row yet.
        let own = (self.pending.shallower.get(key).copied())
            .or_else(|| rows.generation(key))
            .or_else(|| self.pending_generation(words));
        if own.is_none_or(|own| self.symbols.generation_shallower(now, own)) {
            self.pending.shallower.insert(key.into(), now);
        }
    }

    /// The generation the term `words` was built at, if it is new since the
    /// last flush.
    fn pending_generation(&self, words: &[Id]) -> Option<GenerationId> {
        let pending = &self.pending;
        let id = pending
            .index
            .find(hash(words), |&id| self.encoding(id) == words)?;
        // Terms are numbered as they are built.
        let at = pending.nodes.binary_search_by_key(id, |&(id, _)| id).ok()?;
        Some(pending.nodes[at].1)
    }

    fn mint(&mut self, words: &[Id], value: ValueId) -> Id {
        let id = Id::from(self.len());
        let depth = self.generation_now(words);
        self.words.extend_from_slice(words);
        self.starts.push(self.words.len() as u32);
        self.class.push(id);
        self.next.push(id);
        self.value.push(value);
        self.uses.last.push(None);
        if folds(words) {
            for &child in &words[children_at(words)..] {
                self.uses.add(child, id);
            }
        }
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
            Some(id) => {
                self.built_again(rows, words, id);
                id
            }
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
            Some(id) => {
                self.built_again(rows, &words, id);
                id
            }
            None => {
                let value = self.symbols.literal_value(lit);
                self.mint(&words, value)
            }
        }
    }

    /// A literal that takes terms of `generation` to fold to: as deep as that,
    /// and as the instance being built.
    fn lit_at(&mut self, rows: &impl Rows, lit: LitId, generation: GenerationId) -> Id {
        let depth = self.symbols.generation_max(generation, self.building);
        let outer = std::mem::replace(&mut self.building, depth);
        let id = self.lit(rows, lit);
        self.building = outer;
        id
    }

    pub(crate) fn bin(&mut self, rows: &impl Rows, op: BinOp, l: Id, r: Id) -> Id {
        let depth = (self.symbols).generation_max(self.generation(l), self.generation(r));
        self.fold_bin(rows, op, l, r, depth)
            .unwrap_or_else(|words| self.build(rows, &words, ValueId::UNKNOWN))
    }

    /// The class `op(l, r)` folds to, or else its encoding. A literal is as deep as
    /// `depth`.
    fn fold_bin(
        &mut self,
        rows: &impl Rows,
        op: BinOp,
        l: Id,
        r: Id,
        depth: GenerationId,
    ) -> Result<Id, [Id; 4]> {
        Ok(match self.normalize_bin(op, l, r) {
            Binary::Class(id) => id,
            Binary::Not(b) => self.not(rows, b),
            Binary::Lit(lit) => self.lit_at(rows, lit, depth),
            Binary::Row(words) => return Err(words),
        })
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
            return Binary::Lit(lit);
        }
        Binary::Row([Id(BIN), Id(op_code(op)), l, r])
    }

    pub(crate) fn not(&mut self, rows: &impl Rows, b: Id) -> Id {
        self.ite(rows, b, FALSE, TRUE)
    }

    pub(crate) fn ite(&mut self, rows: &impl Rows, c: Id, t: Id, e: Id) -> Id {
        self.fold_ite(c, t, e)
            .unwrap_or_else(|words| self.build(rows, &words, self.ite_value(t, e)))
    }

    /// The class `c ? t : e` folds to, or else its encoding.
    pub(super) fn fold_ite(&self, c: Id, t: Id, e: Id) -> Result<Id, [Id; 4]> {
        let (c, t, e) = (self.find(c), self.find(t), self.find(e));
        if let Some(id) = ite_identity(c, t, e) {
            return Ok(self.find(id));
        }
        Err([Id(ITE), c, t, e])
    }

    /// What is known of an `ite` with these arms: if both are constructions, it is
    /// of one of their variants.
    fn ite_value(&self, t: Id, e: Id) -> ValueId {
        let either = self.symbols.join(self.value(t), self.value(e));
        either.unwrap_or(ValueId::UNKNOWN)
    }

    pub(crate) fn cast(&mut self, rows: &impl Rows, x: Id) -> Id {
        self.fold_cast(rows, x, self.generation(x))
            .unwrap_or_else(|| {
                let words = [Id(CAST), self.find(x)];
                self.build(rows, &words, ValueId::UNKNOWN)
            })
    }

    /// The literal a cast of `x` folds to, as deep as `depth`.
    fn fold_cast(&mut self, rows: &impl Rows, x: Id, depth: GenerationId) -> Option<Id> {
        let lit = self.symbols.fold_cast(self.value(x))?;
        Some(self.lit_at(rows, lit, depth))
    }

    /// A tester its argument decides is a term like any other, merged with its
    /// verdict right away: a trigger may ask for the application.
    pub(crate) fn app(&mut self, rows: &impl Rows, head: HeadId, tys: TysId, args: &[Id]) -> Id {
        let id = self.build_app(rows, head, tys, args);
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
            self.built_again(rows, &words, id);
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
                Binary::Lit(lit) => return self.peek(rows, Node::Lit(lit)),
                Binary::Row(words) => words.into_iter().collect(),
            },
            Node::Ite([c, t, e]) => match self.fold_ite(c, t, e) {
                Ok(id) => return Some(id),
                Err(words) => words.into_iter().collect(),
            },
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
fn bin_identity(op: BinOp, l: Id, r: Id) -> Option<Id> {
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
fn ite_identity(c: Id, t: Id, e: Id) -> Option<Id> {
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
