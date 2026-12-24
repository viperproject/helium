//! The program-wide interner behind the e-graph's base columns.
//!
//! An egglog table stores 32-bit values. Ids of e-classes are such values
//! already; everything else a [`Symbolic`](crate::verify::lang::Symbolic) node
//! carries (its operator, its type arguments, a literal) and everything a rule
//! reads about a class ([`ClassValue`]) is interned here, once per program, and
//! shared by every e-graph of the run through an [`Arc`].
//!
//! Interning is append-only, so an index means the same thing in every graph and
//! every clone of one. That is what lets a merge function or a rule primitive,
//! which egglog shares between a graph and its clones, hold on to this table.

use std::sync::{Arc, RwLock, RwLockReadGuard};

use indexmap::IndexSet;
use rustc_hash::FxBuildHasher;
use typed_index_collections::TiVec;

use super::generation::{GenerationId, Generations, TriggerSet};
use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::{AdtData, ClassValue, Data, UniqueConst};
use crate::verify::lang::{FuncId, RecipeId};
use crate::verify::quant::RecipeTable;
use crate::verify::rewrite::{CompiledDef, CompiledRecipe};
use crate::vmir::{BinOp, CollKind, CollOp, Literal, MemberId, Type};

macro_rules! index {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
        pub(crate) struct $name(pub(crate) u32);
    };
}

index!(
    /// An interned [`Literal`].
    LitId
);
index!(
    /// An interned [`Head`].
    HeadId
);
index!(
    /// An interned list of type arguments.
    TysId
);
index!(
    /// An interned [`ClassValue`].
    ValueId
);

impl LitId {
    pub(crate) const TRUE: LitId = LitId(0);
    pub(crate) const FALSE: LitId = LitId(1);
}

impl TysId {
    /// The empty list: a ground, non-generic operator.
    pub(crate) const NONE: TysId = TysId(0);
}

impl ValueId {
    /// Nothing known. Never stored in a table: a class without a row is unknown.
    pub(crate) const UNKNOWN: ValueId = ValueId(0);
    pub(crate) const INCONSISTENT: ValueId = ValueId(1);
}

/// The literals every graph holds from the start, in this order, so that their
/// node ids are fixed. A class id is the least id of its members, so these are
/// also the ids of their classes forever: a rule can name `true` as a constant.
pub(crate) fn builtin_literals() -> [Literal; 6] {
    let int = |n: i64| Literal::Int(n.into());
    let real = |n: i64| Literal::Real(num::BigRational::from_integer(n.into()));
    [
        Literal::Bool(true),
        Literal::Bool(false),
        int(0),
        int(1),
        real(0),
        real(1),
    ]
}

/// The operator of an n-ary application node, without its type arguments.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Head {
    Func(FuncId),
    Coll(CollOp),
    CollLit(CollKind),
    Forall(RecipeId),
}

/// What the structural rules know about a function.
#[derive(Clone, Debug)]
pub(crate) enum Role {
    /// Constructor of an ADT, with its field projections in field order.
    Ctor {
        adt: MemberId,
        projections: Box<[FuncId]>,
    },
    /// Tester `is_ctor` of an ADT. The tester of an only constructor always holds.
    Tester { adt: MemberId, ctor: FuncId },
    /// Field projection of a constructor.
    Projection,
    /// A `unique` domain constant.
    Unique,
    /// A function with injective parameters ([`Params`](crate::vmir::Params)).
    Injective {
        positions: Box<[usize]>,
        /// Whether these are all of its parameters.
        all: bool,
    },
}

#[derive(Default)]
struct Inner {
    lits: IndexSet<Literal, FxBuildHasher>,
    heads: IndexSet<Head, FxBuildHasher>,
    tys: IndexSet<Box<[Type]>, FxBuildHasher>,
    values: IndexSet<ClassValue, FxBuildHasher>,
    /// [`ClassValue::merge`] and the `ite` join, by operand ids.
    merged: HashMap<(ValueId, ValueId), ValueId>,
    joined: HashMap<(ValueId, ValueId), Option<ValueId>>,
    /// Type substitutions already done: `(pattern, arguments)` to the result.
    substituted: HashMap<(TysId, TysId), TysId>,
    /// [`Symbols::match_types`] already done.
    matched: HashMap<[TysId; 3], Option<TysId>>,
}

/// See the module docs.
///
/// All graphs share it while it grows, so its tables have locks, although Helium runs on
/// one thread. For `inner` and `generations` there is no other way: egglog's merge functions
/// read them, must be `Send + Sync`, and get no context of ours.
pub(crate) struct Symbols {
    roles: HashMap<FuncId, Role>,
    /// The constructors of each ADT, in no particular order.
    ctors: HashMap<MemberId, Vec<FuncId>>,
    /// The preconditions and postconditions of other functions, whatever their role.
    contracts: HashSet<FuncId>,
    inner: RwLock<Inner>,
    /// The program's quantifiers, compiled when the registry adds them.
    recipes: RwLock<TiVec<RecipeId, Arc<CompiledRecipe>>>,
    generations: RwLock<Generations>,
    /// The compiled function definitions, by the index their fact row carries.
    defs: RwLock<Vec<Arc<CompiledDef>>>,
}

impl Default for Symbols {
    fn default() -> Self {
        Self::new(HashMap::default(), HashSet::default())
    }
}

const POISON: &str = "a thread panicked while interning";

impl Symbols {
    pub(crate) fn new(roles: HashMap<FuncId, Role>, contracts: HashSet<FuncId>) -> Self {
        let mut inner = Inner::default();
        for lit in builtin_literals() {
            inner.lits.insert(lit);
        }
        assert_eq!(inner.tys.insert_full(Box::new([])).0, 0);
        for value in [Data::Unknown, Data::Inconsistent] {
            inner.values.insert(ClassValue::of(value));
        }
        let mut ctors: HashMap<_, Vec<_>> = HashMap::default();
        for (&func, role) in &roles {
            if let Role::Ctor { adt, .. } = role {
                ctors.entry(*adt).or_default().push(func);
            }
        }
        Self {
            roles,
            ctors,
            contracts,
            inner: RwLock::new(inner),
            recipes: Default::default(),
            generations: Default::default(),
            defs: Default::default(),
        }
    }

    fn read(&self) -> RwLockReadGuard<'_, Inner> {
        self.inner.read().expect(POISON)
    }

    pub(crate) fn lit(&self, lit: &Literal) -> LitId {
        match lit {
            Literal::Bool(true) => return LitId::TRUE,
            Literal::Bool(false) => return LitId::FALSE,
            _ => {}
        }
        if let Some(i) = self.read().lits.get_index_of(lit) {
            return LitId(i as u32);
        }
        LitId(
            self.inner
                .write()
                .expect(POISON)
                .lits
                .insert_full(lit.clone())
                .0 as u32,
        )
    }

    pub(crate) fn literal(&self, lit: LitId) -> Literal {
        self.read().lits[lit.0 as usize].clone()
    }

    pub(crate) fn head(&self, head: Head) -> HeadId {
        if let Some(i) = self.read().heads.get_index_of(&head) {
            return HeadId(i as u32);
        }
        HeadId(self.inner.write().expect(POISON).heads.insert_full(head).0 as u32)
    }

    pub(crate) fn func(&self, func: FuncId) -> HeadId {
        self.head(Head::Func(func))
    }

    pub(crate) fn head_of(&self, head: HeadId) -> Head {
        *self
            .read()
            .heads
            .get_index(head.0 as usize)
            .expect("interned head")
    }

    pub(crate) fn role(&self, head: HeadId) -> Option<&Role> {
        match self.head_of(head) {
            Head::Func(f) => self.roles.get(&f),
            _ => None,
        }
    }

    /// Whether `head` applies a function (not a collection operation or a
    /// quantifier).
    pub(crate) fn is_func(&self, head: HeadId) -> bool {
        matches!(self.head_of(head), Head::Func(_))
    }

    pub(crate) fn is_contract(&self, head: HeadId) -> bool {
        matches!(self.head_of(head), Head::Func(f) if self.contracts.contains(&f))
    }

    /// The positions of the injective parameters of `f`.
    pub(crate) fn injective_positions(&self, f: FuncId) -> &[usize] {
        match self.roles.get(&f) {
            Some(Role::Injective { positions, .. }) => positions,
            _ => &[],
        }
    }

    pub(crate) fn is_projection(&self, head: HeadId) -> bool {
        matches!(self.role(head), Some(Role::Projection))
    }

    pub(crate) fn tys(&self, tys: &[Type]) -> TysId {
        if tys.is_empty() {
            return TysId::NONE;
        }
        if let Some(i) = self.read().tys.get_index_of(tys) {
            return TysId(i as u32);
        }
        TysId(
            self.inner
                .write()
                .expect(POISON)
                .tys
                .insert_full(tys.into())
                .0 as u32,
        )
    }

    pub(crate) fn types(&self, tys: TysId) -> Box<[Type]> {
        self.read().tys[tys.0 as usize].clone()
    }

    /// The type list `pattern` with every `Generic(i)` replaced by `args[i]`.
    pub(crate) fn subst(&self, pattern: TysId, args: TysId) -> TysId {
        if pattern == TysId::NONE || args == TysId::NONE {
            return pattern;
        }
        if let Some(&done) = self.read().substituted.get(&(pattern, args)) {
            return done;
        }
        let with = self.types(args);
        let out: Vec<Type> = self
            .types(pattern)
            .iter()
            .map(|t| t.subst_generics(&with))
            .collect();
        let out = self.tys(&out);
        self.inner
            .write()
            .expect(POISON)
            .substituted
            .insert((pattern, args), out);
        out
    }

    /// The type payload `payload` of a generic quantifier extended so that the
    /// type arguments `pattern` equal `ground`: parameters fixed already are
    /// substituted in, and one still open (entry `i` is `Generic(i)`) is bound.
    /// `None` on a mismatch.
    pub(crate) fn match_types(
        &self,
        pattern: TysId,
        ground: TysId,
        payload: TysId,
    ) -> Option<TysId> {
        let key = [pattern, ground, payload];
        if let Some(&done) = self.read().matched.get(&key) {
            return done;
        }
        let (patterns, ground, tys) =
            (self.types(pattern), self.types(ground), self.types(payload));
        let mut bound: Vec<Option<Type>> = vec![None; tys.len()];
        let matches = patterns.len() == ground.len()
            && patterns
                .iter()
                .zip(&ground)
                .all(|(p, g)| p.subst_generics(&tys).match_generics(g, &mut bound));
        let out = matches.then(|| {
            let fixed: Vec<Type> = tys
                .iter()
                .zip(bound)
                .map(|(t, b)| b.unwrap_or_else(|| t.clone()))
                .collect();
            self.tys(&fixed)
        });
        self.inner.write().expect(POISON).matched.insert(key, out);
        out
    }

    // ---- Class values -----------------------------------------------------

    pub(crate) fn value(&self, value: ClassValue) -> ValueId {
        if let Some(i) = self.read().values.get_index_of(&value) {
            return ValueId(i as u32);
        }
        ValueId(
            self.inner
                .write()
                .expect(POISON)
                .values
                .insert_full(value)
                .0 as u32,
        )
    }

    pub(crate) fn value_of(&self, value: ValueId) -> ClassValue {
        self.read().values[value.0 as usize].clone()
    }

    /// The literal a value folds to.
    pub(crate) fn known(&self, value: ValueId) -> Option<Literal> {
        if value == ValueId::UNKNOWN {
            return None;
        }
        self.read().values[value.0 as usize].known().cloned()
    }

    /// Whether a value folds to a literal.
    pub(crate) fn is_known(&self, value: ValueId) -> bool {
        value != ValueId::UNKNOWN && self.read().values[value.0 as usize].known().is_some()
    }

    /// What is known about a class both `a` and `b` describe: the merge function
    /// of the value table.
    pub(crate) fn merge(&self, a: ValueId, b: ValueId) -> ValueId {
        if a == b || b == ValueId::UNKNOWN {
            return a;
        }
        if a == ValueId::UNKNOWN {
            return b;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&m) = self.read().merged.get(&key) {
            return m;
        }
        let m = self.value(self.value_of(key.0).merge(self.value_of(key.1)));
        self.inner.write().expect(POISON).merged.insert(key, m);
        m
    }

    /// What is known about an `ite` whose arms are described by `t` and `e` and
    /// whose condition is open (see [`ClassValue::join`]).
    pub(crate) fn join(&self, t: ValueId, e: ValueId) -> Option<ValueId> {
        if t == ValueId::UNKNOWN || e == ValueId::UNKNOWN {
            return None;
        }
        let key = (t.min(e), t.max(e));
        if let Some(&j) = self.read().joined.get(&key) {
            return j;
        }
        let j = self
            .value_of(key.0)
            .join(&self.value_of(key.1))
            .map(|v| self.value(v));
        self.inner.write().expect(POISON).joined.insert(key, j);
        j
    }

    /// Whether classes described by `a` and `b` cannot be equal.
    pub(crate) fn differ(&self, a: ValueId, b: ValueId) -> bool {
        if a == b || a == ValueId::UNKNOWN || b == ValueId::UNKNOWN {
            return false;
        }
        let inner = self.read();
        inner.values[a.0 as usize].differs_from(&inner.values[b.0 as usize])
    }

    /// The literal `op` folds to on operands described by `l` and `r`.
    pub(crate) fn fold_binary(&self, op: BinOp, l: ValueId, r: ValueId) -> Option<LitId> {
        if l == ValueId::UNKNOWN || r == ValueId::UNKNOWN {
            return None;
        }
        let lit = {
            let inner = self.read();
            ClassValue::fold_binary(op, &inner.values[l.0 as usize], &inner.values[r.0 as usize])
        }?;
        Some(self.lit(&lit))
    }

    /// The literal an `Int`-to-`Real` cast of an operand described by `v` folds to.
    pub(crate) fn fold_cast(&self, v: ValueId) -> Option<LitId> {
        match self.known(v)? {
            Literal::Int(n) => Some(self.lit(&Literal::Real(num::BigRational::from(n)))),
            lit => unreachable!("the operand of a cast to Real is the literal {lit}"),
        }
    }

    /// The value an application node starts with: a constructor is its own
    /// variant, a unique constant is itself.
    pub(crate) fn initial_value(&self, head: HeadId, tys: TysId) -> ValueId {
        let Head::Func(func) = self.head_of(head) else {
            return ValueId::UNKNOWN;
        };
        match self.roles.get(&func) {
            Some(Role::Ctor { adt, .. }) => self.value(ClassValue::of(Data::Adt(AdtData {
                head: *adt,
                tys: self.types(tys),
                possible: [func].into(),
            }))),
            Some(Role::Unique) => self.value(ClassValue {
                value: Data::Unknown,
                unique: Some(UniqueConst {
                    func,
                    tys: self.types(tys),
                }),
            }),
            Some(Role::Tester { .. } | Role::Projection | Role::Injective { .. }) | None => {
                ValueId::UNKNOWN
            }
        }
    }

    /// The value of a literal's class.
    pub(crate) fn literal_value(&self, lit: LitId) -> ValueId {
        self.value(ClassValue::of(Data::Known(self.literal(lit))))
    }

    /// Whether the tester `head` holds of an argument described by `arg`, if the
    /// variants it may still be decide it.
    pub(crate) fn test(&self, head: HeadId, arg: ValueId) -> Option<bool> {
        let Some(Role::Tester { ctor, .. }) = self.role(head) else {
            return None;
        };
        match &self.read().values[arg.0 as usize].value {
            Data::Adt(adt) if !adt.possible.contains(ctor) => Some(false),
            Data::Adt(adt) if adt.possible.len() == 1 => Some(true),
            _ => None,
        }
    }

    /// Whether `head` tests for the only constructor of its ADT.
    pub(crate) fn is_sole_tester(&self, head: HeadId) -> bool {
        matches!(self.role(head), Some(Role::Tester { adt, .. }) if self.ctors[adt].len() == 1)
    }

    /// What the tester `head`, decided as `holds`, says about its argument: it is
    /// the tested variant, or any of the others. `None` if `head` is no tester.
    pub(crate) fn narrowing(&self, head: HeadId, tys: TysId, holds: bool) -> Option<ValueId> {
        let Some(Role::Tester { adt, ctor }) = self.role(head) else {
            return None;
        };
        let possible: std::collections::BTreeSet<FuncId> = self.ctors[adt]
            .iter()
            .copied()
            .filter(|&c| (c == *ctor) == holds)
            .collect();
        if possible.is_empty() {
            return Some(ValueId::INCONSISTENT);
        }
        Some(self.value(ClassValue::of(Data::Adt(AdtData {
            head: *adt,
            tys: self.types(tys),
            possible,
        }))))
    }

    // ---- Compiled quantifiers and definitions -------------------------------

    /// [`Generations::shallower`].
    pub(crate) fn generation_shallower(&self, a: GenerationId, b: GenerationId) -> bool {
        // The common cases need no lock.
        if a == b || b == GenerationId::INPUT {
            return false;
        }
        a == GenerationId::INPUT || self.generations.read().expect(POISON).shallower(a, b)
    }

    /// [`Generations::min`].
    pub(crate) fn generation_min(&self, a: GenerationId, b: GenerationId) -> GenerationId {
        // The common cases need no lock.
        if a == b || a == GenerationId::INPUT || b == GenerationId::INPUT {
            return if a == b { a } else { GenerationId::INPUT };
        }
        self.generations.write().expect(POISON).min(a, b)
    }

    /// [`Generations::max`].
    pub(crate) fn generation_max(&self, a: GenerationId, b: GenerationId) -> GenerationId {
        if a == b || b == GenerationId::INPUT {
            return a;
        }
        if a == GenerationId::INPUT {
            return b;
        }
        self.generations.write().expect(POISON).max(a, b)
    }

    /// [`Generations::instance`].
    pub(crate) fn instance_generation(
        &self,
        of: GenerationId,
        counted: Option<TriggerSet>,
    ) -> GenerationId {
        self.generations
            .write()
            .expect(POISON)
            .instance(of, counted)
    }

    /// [`Generations::uncounted`].
    pub(crate) fn generation_uncounted(&self, of: GenerationId) -> GenerationId {
        self.generations.write().expect(POISON).uncounted(of)
    }

    /// [`Generations::depth`].
    pub(crate) fn generation_depth(&self, generation: GenerationId) -> u32 {
        self.generations.read().expect(POISON).depth(generation)
    }

    /// [`Generations::depth`] and [`Generations::count`] of `set`.
    pub(crate) fn generation_depth_and_count(
        &self,
        of: GenerationId,
        set: TriggerSet,
    ) -> (u32, u32) {
        let generations = self.generations.read().expect(POISON);
        (generations.depth(of), generations.count(of, set))
    }

    /// Compile the quantifier `rid`, the newest of `table`.
    pub(crate) fn add_recipe(&self, table: &RecipeTable, rid: RecipeId) {
        let compiled = Arc::new(CompiledRecipe::compile(self, table, rid));
        let added = self
            .recipes
            .write()
            .expect(POISON)
            .push_and_get_key(compiled);
        assert_eq!(
            added, rid,
            "every recipe of the table is added once, in order"
        );
    }

    pub(crate) fn recipe(&self, rid: RecipeId) -> Arc<CompiledRecipe> {
        Arc::clone(&self.recipes.read().expect(POISON)[rid])
    }

    pub(crate) fn add_def(&self, def: CompiledDef) -> u32 {
        let mut defs = self.defs.write().expect(POISON);
        defs.push(Arc::new(def));
        defs.len() as u32 - 1
    }

    pub(crate) fn def(&self, ix: u32) -> Arc<CompiledDef> {
        Arc::clone(&self.defs.read().expect(POISON)[ix as usize])
    }
}
