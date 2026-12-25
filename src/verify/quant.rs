//! The program-level **recipe table**: every syntactic `forall` in the program,
//! compiled once into registry-resolved pure steps + trigger patterns, and named
//! by a [`RecipeId`] that rides in the payload of a
//! [`Symbolic::Forall`](crate::verify::lang::Symbolic::Forall) e-node.
//!
//! A VMIR `forall` body shares its *enclosing* temp space (capture is implicit,
//! see [`vmir::Forall`]); a recipe lives in a canonical `caps ++ binders ++ steps`
//! space. [`intern`] does that renaming, which is what makes the same quantifier
//! stated at two program points one entry — and what turns the derived capture
//! list into the node's children.
//!
//! A recipe is added when the walk through a body reaches its quantifier ([`intern`]),
//! and never changes. Instantiation can materialize new forall *nodes* (an outer
//! instance builds its inner quantifier with the outer σ as capture children) but never
//! a new *recipe*: a nested body is interned innermost-first along with its encloser.
//! That is what lets a quantifier be compiled to its egglog rules once, when its first
//! node appears (`rewrite::install_quantifier`).

use crate::dhash::HashMap;
use crate::verify::egraph::Id;
use crate::verify::egraph::symbols::Symbols;
use nonmax::NonMaxU32;
use std::sync::Arc;

use typed_index_collections::TiVec;

use crate::verify::cert::{BodyRecipe, PermRecipe, ResourceDefinition, SeedRef, SlotShape};
use crate::verify::declaration::{prepare_body, prepare_trig_term};
use crate::verify::error::VerifyError;
use crate::verify::func_registry::FuncRegistry;
use crate::verify::heap::Value;
use crate::verify::lang::{FuncId, RecipeId};
use crate::verify::rewrite::{
    AxiomInst, AxiomPure, Call, Calls, Gate, PreparedTerm, PreparedTrigger,
};
use crate::vmir::{self, InstKind, Polarity, PureInst, Type, Val};

/// A compiled `forall` body: the pure steps, the boolean result, the binder arity,
/// and the trigger groups (alternatives — a match of any one instantiates).
///
/// A recipe lives in a **canonical** temp space, independent of the program point
/// the quantifier was stated at: the captures first (they are the node's children,
/// so `n_caps` is the node's arity), then the binders (σ, see `bound`), then one per
/// step. [`intern`] renames the VMIR body — which shares its *enclosing* space, see
/// [`vmir::Forall`] — into it, which is what makes two structurally identical
/// quantifiers at different program points share one entry.
pub(crate) struct QuantRecipe {
    /// The capture arity: the number of enclosing values the body reads, hence the
    /// arity of every `Symbolic::Forall` node naming this recipe.
    pub(crate) n_caps: usize,
    /// The binder types, in binder order. Z3 reads them to declare its bound
    /// variables (`verify::smt_rung`); a generic quantifier's mention its `Generic(i)`.
    pub(crate) bound: Box<[Type]>,
    /// The type arity: one past the highest `Generic(i)` the quantifier (binders,
    /// triggers, body, nested quantifiers) mentions, hence the length of every
    /// `Symbolic::Forall` node's type payload. `0` for a ground quantifier; only a
    /// generic axiom's quantifiers have one.
    pub(crate) n_tys: usize,
    /// The type parameters this quantifier's own level (binders, triggers, body
    /// outside nested quantifiers) mentions: what an instantiation must have
    /// fixed. A parameter only a nested quantifier mentions may stay open, for
    /// that quantifier's own trigger to fix.
    pub(crate) own_tys: Vec<usize>,
    /// Alternative trigger groups; each group is a conjunctive multi-pattern.
    pub(crate) groups: Vec<Vec<PreparedTrigger>>,
    pub(crate) insts: Vec<AxiomInst>,
    /// What it says of its binders: all of these. A quantifier of the program says
    /// one thing, its body's result.
    pub(crate) says: Vec<Val>,
    /// The condition an instance waits for (see [`Guard`]). Only the built-in
    /// collection axioms (`verify::coll_axioms`) have one, for conjuncts that
    /// are not trigger terms; a program's quantifier waits only through its
    /// true- and false-triggers ([`PreparedTrigger::must_be`]), which the matcher
    /// checks instead.
    pub(crate) guard: Option<Guard>,
}

/// When a recipe's instances are worth building, independent of its body and
/// not part of what the quantifier says: the applier builds the instance at a
/// σ only once every conjunct is already known `true` in the e-graph, and until
/// then skips it without memoizing it, so a later iteration builds it. For a
/// body `a ==> b`, a guard `a` skips the instances that would say nothing yet
/// but add terms the next round matches triggers against. The guard is
/// evaluated by lookup only and never added to the graph, so it also holds for
/// a conjunct that folds to `true` without existing (`|s| == 0` once `|s|` is
/// known `0`, `5 > 0` at σ = 5). A conjunct that is a trigger term needs no
/// guard: it is a true-trigger, which the matcher only finds in the `true`
/// class.
pub(crate) struct Guard {
    /// The steps that compute the conjuncts, in their own temp space: the seed
    /// (captures ++ binders, as for the body), then one temp per step.
    /// Shares no steps with the body.
    pub(crate) insts: Vec<AxiomInst>,
    /// The conjuncts, in that temp space.
    pub(crate) conds: Vec<Val>,
}

impl QuantRecipe {
    /// The type payload of a node whose type parameters are all still open:
    /// `Generic(0..n_tys)`. How a quantifier is stated in a generic axiom; an
    /// enclosing instantiation substitutes into it.
    pub(crate) fn open_types(&self) -> Vec<Type> {
        (0..self.n_tys).map(Type::Generic).collect()
    }
}

/// The identity of a recipe: the canonicalized body **and** its triggers. Two
/// `forall`s dedup onto one entry only when they denote the same proposition *and*
/// were written with the same patterns — a body match alone must not pool trigger
/// sets, or a quantifier silently instantiates on a trigger its author never wrote.
/// Alpha-equivalence and program-point independence are free: canonicalization has
/// already made binders and captures positional.
///
/// The limits of its trigger sets are not part of the key: they say how deep
/// a quantifier is instantiated, not which one it is. Recipes that share a key
/// differ only in limits, their own or those of a nested quantifier, which the
/// key names by [`RecipeTable::quantifier`].
#[derive(PartialEq, Eq, Hash)]
struct RecipeKey {
    n_caps: usize,
    bound: Box<[Type]>,
    n_tys: usize,
    own_tys: Vec<usize>,
    groups: Vec<Vec<PreparedTrigger>>,
    insts: Vec<AxiomInst>,
    calls: Vec<Call>,
    res: Val,
}

/// The limit of a trigger set of the program that states none
/// ([`vmir::InstDepth::Default`]): on the way to any term, one instance made by
/// a match of that set. See [`RecipeTable::limits`].
///
/// One is what the measurements allow. A program's quantifiers feed each
/// other: at two, eight loop invariants over one sequence, with a sortedness
/// invariant triggered on `{s[i], s[j]}`, took a file from 0.2 GB past 3 GB. At
/// one, the files measured lost no verdict to the limit: a proof that needs a
/// set twice in a row (a chain through one axiom) is left to Z3, or states
/// its depth.
pub(crate) const DEFAULT_SET_LIMIT: SetLimit = Some(NonMaxU32::ONE);

/// The limit of a trigger set, `None` if it has none.
pub(crate) type SetLimit = Option<NonMaxU32>;

#[derive(Default)]
pub(crate) struct RecipeTable {
    /// Shared with their compiled form ([`Symbols::recipe`]), which the rules use.
    recipes: TiVec<RecipeId, Arc<QuantRecipe>>,
    /// [`Self::limits`], for every recipe.
    limits: TiVec<RecipeId, Box<[SetLimit]>>,
    /// [`Self::quantifier`], for every recipe.
    quantifier: TiVec<RecipeId, RecipeId>,
    /// [`Self::calls`], by [`Self::quantifier`].
    calls: HashMap<RecipeId, Arc<Calls>>,
    /// Dedup index: canonicalized recipe ⟹ its ids, one per choice of limits,
    /// the first first.
    by_key: HashMap<RecipeKey, Vec<RecipeId>>,
    /// Lookup index for the eval walk: the syntactic `forall` ⟹ its recipe and its
    /// derived capture list ([`vmir::Forall::free_temps`], in the *enclosing* temp
    /// space). A `vmir::Forall` is `Hash + Eq`, so no id bookkeeping is needed on
    /// the IR, and caching the free list keeps a re-walked body from rescanning.
    by_forall: HashMap<vmir::Forall, (RecipeId, Arc<[usize]>)>,
    /// The definitions of functions that would send a solver round in circles: those of a
    /// recursion cycle with a quantifier in one of its bodies. An instance of the quantifier
    /// calls the cycle again, and that call's body can match the quantifier once more. In the
    /// e-graph the bound on the depth of terms ends that soon. A solver can go on until its
    /// resources are used up, beside a goal that does not need these definitions, so it is not
    /// told them.
    pub(crate) endless: crate::dhash::HashSet<RecipeId>,
    /// The built-in collection axioms' recipes (`verify::coll_axioms`), by
    /// `CollKind` (`CollKind::ALL` order), each compiled on first use.
    coll_axioms: [Option<Vec<RecipeId>>; 4],
    /// The axioms of each location kind's value map
    /// (`verify::builtin_axioms::value_map`), compiled on first use.
    value_map_axioms: HashMap<crate::verify::heap::LocationKind, Vec<(FuncId, RecipeId)>>,
    /// The inverse axioms of chunk sets, by shape and capture types.
    pub(crate) inverse_axioms: crate::verify::heap::InverseAxioms,
}

impl RecipeTable {
    pub(crate) fn get(&self, id: RecipeId) -> &Arc<QuantRecipe> {
        &self.recipes[id]
    }

    /// For each trigger group of `id`: how long a chain of instances made by
    /// matches of that group may be. A match of a term that has that many on
    /// the way to it is deferred like one past
    /// [`MAX_GENERATION`](crate::verify::rewrite::MAX_GENERATION), which
    /// bounds every instance whatever its limit.
    ///
    /// It keeps a quantifier that feeds itself from multiplying. An instance
    /// of "every value is one of the `k` constructors" builds `k` values and
    /// matches each again, `k^d` instances `d` deep; a limit of one builds the
    /// first `k`.
    ///
    /// - A quantifier of the program has what it states (`@helium.depth`),
    ///   else [`DEFAULT_SET_LIMIT`].
    /// - A quantifier the heap states for one of the program's
    ///   ([`FuncRegistry::add_fresh_recipe`]) has the default too: it follows a quantifier
    ///   of the program, and multiplies as it does.
    /// - The built-in axioms of collections and of value maps have none. Their
    ///   instances take a term apart (`(s ++ t)[i]` into `s[i]` and `t[i - |s|]`),
    ///   so a chain is as long as the term is deep, and cutting it would send
    ///   every read through two writes to Z3.
    /// - The axioms of functions have none: what one builds is as deep as the
    ///   call (`rewrite::function`), so no chain gets longer.
    pub(crate) fn limits(&self, id: RecipeId) -> &[SetLimit] {
        &self.limits[id]
    }

    /// The quantifier `id` is a recipe of, named by the first recipe with
    /// its body and triggers, whatever the limits. A `forall` is the same
    /// quantifier whatever depths it states, so the e-graph keeps the nodes
    /// of these recipes in one class (`rewrite::install_quantifier`) and
    /// counts their instances as this one's
    /// ([`TriggerSet`](crate::verify::egraph::generation::TriggerSet)): stated
    /// with two limits, a trigger set has the larger.
    pub(crate) fn quantifier(&self, id: RecipeId) -> RecipeId {
        self.quantifier[id]
    }

    /// The calls of the quantifier `id`, `None` if it makes none. A recipe
    /// built from a body with calls states nothing about them unless they were
    /// given to [`FuncRegistry::add_recipe`].
    pub(crate) fn calls(&self, id: RecipeId) -> Option<&Arc<Calls>> {
        self.calls.get(&self.quantifier(id))
    }

    /// See [`FuncRegistry::add_recipe`]. `calls` only for the first recipe of a quantifier.
    fn push(
        &mut self,
        symbols: &Symbols,
        recipe: QuantRecipe,
        limits: Box<[SetLimit]>,
        quantifier: Option<RecipeId>,
        calls: Option<Calls>,
    ) -> RecipeId {
        debug_assert_eq!(recipe.groups.len(), limits.len());
        let id = self.recipes.push_and_get_key(Arc::new(recipe));
        let pushed = self.limits.push_and_get_key(limits);
        debug_assert_eq!(id, pushed);
        let pushed = self.quantifier.push_and_get_key(quantifier.unwrap_or(id));
        debug_assert_eq!(id, pushed);
        self.calls.extend(calls.map(|calls| (id, Arc::new(calls))));
        symbols.add_recipe(self, id);
        id
    }

    /// Add the axiom `recipe`, which has no limits and states no calls.
    fn push_axiom(&mut self, symbols: &Symbols, recipe: QuantRecipe) -> RecipeId {
        let limits = vec![None; recipe.groups.len()].into();
        self.push(symbols, recipe, limits, None, None)
    }

    /// The recipes of the built-in axioms of the collection `kind`, compiled
    /// into the table on the first call, their witnesses applications of
    /// `skolems`. Each is a closed quantifier (no captures) whose collection
    /// type arguments are open (`Generic(0)`, and `Generic(1)` for a map's
    /// value type), or `Int` for an axiom only about ranges.
    pub(crate) fn coll_axioms(
        &mut self,
        symbols: &Symbols,
        kind: crate::vmir::CollKind,
        skolems: &crate::verify::builtin_axioms::Skolems,
        antecedent_triggers: bool,
    ) -> Vec<RecipeId> {
        if self.coll_axioms[kind as usize].is_none() {
            let recipes =
                crate::verify::builtin_axioms::recipes(kind, skolems, antecedent_triggers);
            let ids = recipes.into_iter().map(|r| self.push_axiom(symbols, r));
            self.coll_axioms[kind as usize] = Some(ids.collect());
        }
        self.coll_axioms[kind as usize]
            .clone()
            .expect("just compiled")
    }

    /// The axioms of `kind`'s value map, its functions `f`, each with the function where it is
    /// stated, compiled into the table on the first call.
    pub(crate) fn value_map_axioms(
        &mut self,
        symbols: &Symbols,
        kind: &crate::verify::heap::LocationKind,
        f: crate::verify::func_registry::ValueFunction,
    ) -> Vec<(FuncId, RecipeId)> {
        if let Some(ids) = self.value_map_axioms.get(kind) {
            return ids.clone();
        }
        let ids: Vec<_> = crate::verify::builtin_axioms::value_map::recipes(kind, f)
            .into_iter()
            .map(|(func, r)| (func, self.push_axiom(symbols, r)))
            .collect();
        self.value_map_axioms.insert(kind.clone(), ids.clone());
        ids
    }

    /// Whether `id` is one of the built-in collection axioms' recipes.
    pub(crate) fn is_coll_axiom(&self, id: RecipeId) -> bool {
        self.coll_axioms
            .iter()
            .flatten()
            .any(|ids| ids.contains(&id))
    }

    /// How many recipes have been compiled so far — i.e. how many distinct
    /// quantifiers the run has actually reached. Observes laziness; tests only.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.recipes.len()
    }

    /// A table of the one recipe `recipe`, for applier tests.
    #[cfg(test)]
    pub(crate) fn of(recipe: QuantRecipe) -> (Self, RecipeId) {
        Self::of_limited(recipe, None)
    }

    /// [`Self::of`], with `limit` on every trigger group.
    #[cfg(test)]
    pub(crate) fn of_limited(recipe: QuantRecipe, limit: SetLimit) -> (Self, RecipeId) {
        let mut table = Self::default();
        let limits = vec![limit; recipe.groups.len()].into();
        let id = table.push(&Symbols::default(), recipe, limits, None, None);
        (table, id)
    }

    /// The recipe of an already-interned `forall`, with its capture list. A miss is
    /// a bug: every read is either preceded by [`intern`] on the same
    /// quantifier, or reads a nested one that its encloser's innermost-first
    /// interning has already compiled.
    pub(crate) fn entry_of(
        &self,
        q: &vmir::Forall,
    ) -> Result<&(RecipeId, Arc<[usize]>), VerifyError> {
        self.by_forall
            .get(q)
            .ok_or(VerifyError::Unimplemented("forall recipe not interned"))
    }
}

impl FuncRegistry {
    /// Add `recipe` with the `limits` of its trigger groups. `quantifier` is the first recipe
    /// of the same quantifier, `None` if this is the first. `calls` are stated wherever the
    /// quantifier is instantiated, behind a token of its own. All its recipes make the same
    /// calls, so those of a later one are ignored.
    fn add_recipe(
        &mut self,
        recipe: QuantRecipe,
        limits: Box<[SetLimit]>,
        quantifier: Option<RecipeId>,
        calls: Vec<Call>,
    ) -> RecipeId {
        let calls = (quantifier.is_none() && !calls.is_empty()).then(|| {
            let checked = self.forall_token("forall%checked");
            let made = |call: &Call| matches!(call.gate, Gate::Made | Gate::MadeAndTrue);
            let made = calls.iter().any(made);
            Calls {
                checked,
                made: made.then(|| self.forall_token("forall%made")),
                calls,
            }
        });
        let symbols = self.symbols();
        (self.recipes).push(&symbols, recipe, limits, quantifier, calls)
    }

    /// Add a recipe built outside [`intern`], bypassing dedup: an axiom or a
    /// definition that the heap states for a quantified permission, which names
    /// freshly minted functions and so can never equal an existing recipe.
    ///
    /// A definition, assumed on every path, must not state the `calls` in its body: they
    /// were checked on one.
    pub(crate) fn add_fresh_recipe(&mut self, recipe: QuantRecipe, calls: Vec<Call>) -> RecipeId {
        let limits = vec![DEFAULT_SET_LIMIT; recipe.groups.len()].into();
        self.add_recipe(recipe, limits, None, calls)
    }

    /// Add an axiom about a function (`declaration::function_axioms`).
    pub(crate) fn add_function_axiom(&mut self, axiom: QuantRecipe) -> RecipeId {
        let symbols = self.symbols();
        self.recipes.push_axiom(&symbols, axiom)
    }
}

/// The resource certificates a call's snapshot is rebuilt from
/// ([`Canonical::new`]); `None` where no call is compiled per binding.
pub(crate) type Certs<'a> = Option<&'a HashMap<vmir::MemberId, ResourceDefinition>>;

/// Compile the quantifiers in the body `insts`, which [`Canonical::new`] looks up.
pub(crate) fn intern_nested(
    alloc: &mut FuncRegistry,
    names: &dyn Fn(vmir::MemberId) -> String,
    insts: &[vmir::Inst],
) -> Result<(), VerifyError> {
    for inst in insts {
        if let InstKind::Pure(_, PureInst::Forall(q)) = &inst.kind {
            // Its maps would have to be capture children of the enclosing
            // recipe's `AxiomInst::Forall`, which carries only its temps;
            // translation rejects such a body (`lower_forall`).
            assert!(
                q.heap_reads().is_empty() && q.heap_calls().is_empty(),
                "a nested quantifier reads the heap: translation rejects it"
            );
            intern(alloc, names, q, &Shape::default(), None)?;
        }
    }
    Ok(())
}

/// Compile one `forall` and intern it, **innermost-first**: its nested `forall`s
/// are interned first, so this body can name each of them by id (and read back its
/// capture list) while compiling. Idempotent.
///
/// It runs on the eval walk, so a quantifier a unit never reaches costs that unit
/// nothing, and a quantifier stated later in a body cannot be scanned for before
/// the walk gets there.
///
/// The VMIR body lives in the *enclosing* temp space (capture is implicit); the
/// recipe lives in the canonical `caps ++ binders ++ steps` space the applier
/// replays. Canonicalization is the whole job here:
///
/// ```text
///   free:   e0, e2   (Forall::free_temps, triggers first)  -->  t0, t1
///   binder: e5                          (binder_base = 5)  -->  t2
///   steps:  e6, e7                                         -->  t3, t4
/// ```
///
/// A body that reads the heap compiles by how its reads and calls were
/// resolved (its [`Shape`]), which can differ between uses: it is not cached
/// by occurrence, and its recipe is found again by [`RecipeKey`].
pub(crate) fn intern(
    alloc: &mut FuncRegistry,
    names: &dyn Fn(vmir::MemberId) -> String,
    q: &vmir::Forall,
    shape: &Shape,
    certs: Certs<'_>,
) -> Result<(RecipeId, Arc<[usize]>), VerifyError> {
    intern_nested(alloc, names, &q.body.insts)?;
    if let Some(entry) = alloc.recipes.by_forall.get(q) {
        return Ok(entry.clone());
    }

    let free = q.free_temps();
    let c = Canonical::new(
        alloc,
        names,
        certs,
        q.binder_base,
        q.bound.len(),
        &free,
        &q.heap_reads(),
        shape,
        &q.triggers,
        &q.body.insts,
    )?;
    let res = c.rename(&q.body.res);
    let limits: Box<[SetLimit]> = c
        .depths
        .iter()
        .map(|depth| match depth {
            vmir::InstDepth::Default => DEFAULT_SET_LIMIT,
            vmir::InstDepth::Limit(n) => Some(*n),
            vmir::InstDepth::Unbounded => None,
        })
        .collect();
    let (n_caps, insts, calls, groups) = (c.n_caps(), c.insts, c.calls, c.groups);
    let mut generics = crate::dhash::HashSet::default();
    forall_generics(q, true, &mut generics);
    let n_tys = generics.iter().max().map_or(0, |m| m + 1);
    let mut own = crate::dhash::HashSet::default();
    forall_generics(q, false, &mut own);
    let mut own_tys: Vec<usize> = own.into_iter().collect();
    own_tys.sort_unstable();

    let table = &alloc.recipes;
    let keyed = |inst: &AxiomInst| match inst {
        AxiomInst::Forall {
            recipe,
            type_args,
            caps,
        } => AxiomInst::Forall {
            recipe: table.quantifier(*recipe),
            type_args: type_args.clone(),
            caps: caps.clone(),
        },
        other => other.clone(),
    };
    let key = RecipeKey {
        n_caps,
        bound: q.bound.clone(),
        n_tys,
        own_tys: own_tys.clone(),
        groups: groups.clone(),
        insts: insts.iter().map(keyed).collect(),
        calls: calls.clone(),
        res: res.clone(),
    };
    let recipes = table.by_key.get(&key).map_or(&[][..], Vec::as_slice);
    let first = recipes.first().copied();
    let found = recipes
        .iter()
        .copied()
        .find(|&id| *table.limits(id) == *limits && table.get(id).insts == insts);
    let id = match found {
        Some(id) => id,
        None => {
            let recipe = QuantRecipe {
                n_caps,
                bound: q.bound.clone(),
                n_tys,
                own_tys,
                groups,
                insts,
                says: vec![res],
                guard: None,
            };
            let id = alloc.add_recipe(recipe, limits, first, calls);
            alloc.recipes.by_key.entry(key).or_default().push(id);
            id
        }
    };
    let entry = (id, Arc::from(free));
    if shape.fixed() {
        (alloc.recipes.by_forall).insert(q.clone(), entry.clone());
    }
    Ok(entry)
}

/// One heap read of a quantifier body ([`vmir::HeapRead`]), resolved to what
/// stands for the enclosing heap there (`heap::ReadResolver`), so the body
/// stays heap-free: the stand-in is one more capture, in instances
/// ([`crate::verify::eval::EvalState::read_maps`]) and in the compiled body
/// ([`Canonical`], after the captured temps) alike.
#[derive(Debug, Clone)]
pub(crate) struct ResolvedRead {
    /// The body temp the `Deref` yields: which read this resolves. Two reads of one
    /// heap and address can have different guards, and then different holders.
    pub(crate) temp: usize,
    pub(crate) kind: crate::verify::heap::LocationKind,
    pub(crate) stand: Stand,
    /// The stand-in's recipe in a certificate walk (a footprint slot's seed),
    /// which a pure `forall` there captures it by; `None` otherwise.
    pub(crate) recipe: Option<Val>,
}

/// What stands for a resolved read.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Stand {
    /// A chunk set's value map: the read is `lookup(map, addr)`.
    Map(Id),
    /// A single chunk's value, which the read is for every binding: one chunk
    /// frames it, so every address the read names is that chunk's.
    Value(Id),
}

impl Stand {
    /// The captured e-class.
    pub(crate) fn id(self) -> Id {
        match self {
            Stand::Map(id) | Stand::Value(id) => id,
        }
    }
}

/// One heap-dependent call of a quantifier body ([`vmir::HeapCall`]),
/// resolved: what its frame-only `exhale`'s snapshot is rebuilt from, per
/// binding.
#[derive(Debug, Clone)]
pub(crate) struct ResolvedCall {
    /// The body temp the exhale yields.
    pub(crate) temp: usize,
    /// What stands for each footprint slot's value.
    pub(crate) slots: std::rc::Rc<[ResolvedSlot]>,
}

/// One footprint slot of a quantifier body's call, resolved like a read: the
/// one holder that frames it for every binding where it is present.
#[derive(Debug, Clone)]
pub(crate) struct ResolvedSlot {
    pub(crate) kind: crate::verify::heap::LocationKind,
    pub(crate) stand: Stand,
    /// The stand-in's recipe in a certificate walk; `None` otherwise.
    pub(crate) recipe: Option<Val>,
}

/// What stands for the heaps a quantifier body names: its resolved reads,
/// then its resolved calls, captured in that order after its temps.
#[derive(Debug, Clone)]
pub(crate) struct Resolved {
    pub(crate) reads: std::rc::Rc<[ResolvedRead]>,
    pub(crate) calls: std::rc::Rc<[ResolvedCall]>,
}

impl Default for Resolved {
    fn default() -> Self {
        Resolved {
            reads: std::rc::Rc::from([]),
            calls: std::rc::Rc::from([]),
        }
    }
}

impl Resolved {
    pub(crate) fn is_empty(&self) -> bool {
        self.reads.is_empty() && self.calls.is_empty()
    }

    /// The captured e-classes, in [`Canonical`]'s slot order.
    pub(crate) fn cap_ids(&self) -> Vec<Id> {
        let reads = self.reads.iter().map(|r| r.stand.id());
        let calls = self.calls.iter().flat_map(|c| c.slots.iter());
        reads.chain(calls.map(|s| s.stand.id())).collect()
    }

    /// The captured stand-ins' recipes, in [`Canonical`]'s slot order.
    pub(crate) fn cap_recipes(&self) -> Vec<Option<Val>> {
        let reads = self.reads.iter().map(|r| r.recipe.clone());
        let calls = self.calls.iter().flat_map(|c| c.slots.iter());
        reads.chain(calls.map(|s| s.recipe.clone())).collect()
    }

    /// How a body with these stand-ins compiles.
    pub(crate) fn shape(&self) -> Shape {
        let by_value = self
            .reads
            .iter()
            .map(|r| matches!(r.stand, Stand::Value(_)))
            .collect();
        let calls = self
            .calls
            .iter()
            .map(|c| {
                c.slots
                    .iter()
                    .map(|s| match s.stand {
                        Stand::Map(_) => Some(s.kind.clone()),
                        Stand::Value(_) => None,
                    })
                    .collect()
            })
            .collect();
        Shape { by_value, calls }
    }

    /// The resolved call whose exhale yields body temp `temp`.
    pub(crate) fn call_at(&self, temp: usize) -> &ResolvedCall {
        self.calls
            .iter()
            .find(|c| c.temp == temp)
            .unwrap_or_else(|| panic!("the heap-dependent call yielding e{temp} is not resolved"))
    }
}

/// How the reads and calls of a body were resolved, for a certificate: the
/// stand-ins themselves belong to the e-graph they were resolved in, so
/// [`Self::with_stands`] replaces them.
#[derive(Debug, Clone)]
pub(crate) struct Resolution(Resolved);

impl From<Resolved> for Resolution {
    fn from(resolved: Resolved) -> Self {
        Resolution(resolved)
    }
}

impl Resolution {
    /// The reads and calls resolved to `stands`, in [`Canonical`]'s slot order.
    pub(crate) fn with_stands(&self, stands: Vec<Value>) -> Resolved {
        let mut resolved = self.0.clone();
        let mut stands = stands.into_iter();
        let mut set = |stand: &mut Stand, recipe: &mut Option<Val>| {
            let v = stands.next().expect("a stand-in for every read and slot");
            let (Stand::Map(id) | Stand::Value(id)) = stand;
            (*id, *recipe) = (v.id, v.recipe);
        };
        for r in std::rc::Rc::make_mut(&mut resolved.reads) {
            set(&mut r.stand, &mut r.recipe);
        }
        for c in std::rc::Rc::make_mut(&mut resolved.calls) {
            for s in std::rc::Rc::make_mut(&mut c.slots) {
                set(&mut s.stand, &mut s.recipe);
            }
        }
        assert!(stands.next().is_none(), "a read or slot for every stand-in");
        resolved
    }
}

/// Whether a prepared trigger group mentions every one of the `n_bound`
/// binders, so that a match of it determines an instance.
fn covers(group: &[PreparedTrigger], n_bound: usize) -> bool {
    fn mark(t: &PreparedTerm, seen: &mut [bool]) {
        match t {
            PreparedTerm::Bound(i) => seen[*i] = true,
            PreparedTerm::App { args, .. } => args.iter().for_each(|a| mark(a, seen)),
            PreparedTerm::Capture(_) | PreparedTerm::Lit(_) | PreparedTerm::Wild => {}
        }
    }
    let mut seen = vec![false; n_bound];
    group.iter().for_each(|t| mark(&t.term, &mut seen));
    seen.iter().all(|&b| b)
}

/// How a quantifier body compiles, given how its heap reads and calls were
/// resolved ([`Resolved::shape`]): read `j` is captured by value iff
/// `by_value[j]`, and each call as [`CallShape`] says.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(crate) struct Shape {
    pub(crate) by_value: Vec<bool>,
    pub(crate) calls: Vec<CallShape>,
}

/// How a heap-dependent call of a body compiles (see [`ResolvedCall`]): its
/// snapshot is rebuilt per binding; per footprint slot, the kind of a
/// captured map to `lookup`, or `None` for a captured value.
pub(crate) type CallShape = Vec<Option<crate::verify::heap::LocationKind>>;

impl Shape {
    /// Whether every use of a body with this shape compiles alike: no read
    /// and no call, whose stand-ins may differ between uses.
    fn fixed(&self) -> bool {
        self.by_value.is_empty() && self.calls.is_empty()
    }
}

/// How [`prepare_body`] compiles a resolved `Deref` (see [`Stand`]).
pub(crate) enum ReadStep {
    /// `lookup(map, addr)`, the map a capture already in the recipe's space.
    Lookup(Box<crate::verify::heap::LocationKind>, Val),
    /// No step: the read is its captured value, which [`Canonical::rename`]
    /// names in its place.
    Captured,
}

impl ResolvedRead {
    /// The resolved read among `reads` that yields body temp `temp`.
    pub(crate) fn find(reads: &[ResolvedRead], temp: usize) -> Option<&ResolvedRead> {
        reads.iter().find(|r| r.temp == temp)
    }
}

/// A quantifier body moved into a recipe's canonical `caps ++ binders ++ steps`
/// temp space: its steps prepared ([`prepare_body`]) and renamed, its triggers
/// prepared. What [`intern`] does to a pure `forall`; also the starting point
/// of a quantified permission's inverse axiom
/// (`heap::quantified_permissions`), which [`Self::push`]es steps after it.
pub(crate) struct Canonical {
    binder_base: usize,
    /// The recipe's own bound variables ahead of the body's binders: `0` when
    /// the body's binders are the recipe's ([`Self::new`]); otherwise the body
    /// is evaluated at a binding the recipe computes, and its binders are the
    /// first steps ([`Self::at_binding`]).
    lead: usize,
    /// Enclosing temp -> capture slot.
    slot: HashMap<usize, usize>,
    /// How many read stand-ins, then call stand-ins, are captured after the
    /// temps (see [`Resolved`]).
    n_reads: usize,
    n_calls: usize,
    /// A call rebuilt per binding emits its snapshot's steps in place of its
    /// own (`(temp, steps - 1)`, ascending): the temps after it shift by that
    /// many, and its own temp names its last step.
    extra: Vec<(usize, usize)>,
    /// Body temp of a read captured by value -> its capture slot. Its step is
    /// dropped ([`ReadStep::Captured`]), so [`Self::rename`] closes the gaps
    /// those steps leave (`dropped`, ascending).
    alias: HashMap<usize, usize>,
    dropped: Vec<usize>,
    /// The next free temp: one past the binders and every value step so far.
    next: usize,
    pub(crate) insts: Vec<AxiomInst>,
    /// The calls the body makes. For [`FuncRegistry::add_recipe`], but only if the
    /// quantifier is stated where its body was checked, not for a definition.
    pub(crate) calls: Vec<Call>,
    pub(crate) groups: Vec<Vec<PreparedTrigger>>,
    /// What each of `groups` states about its instances' depth.
    pub(crate) depths: Vec<vmir::InstDepth>,
}

impl Canonical {
    /// `free` is the scope's capture list (enclosing temps, in child order);
    /// the stand-ins of its heap `reads` ([`vmir::HeapRead`], resolved at each
    /// use into [`ResolvedRead`]s) are captured after them, in order, read `j`
    /// by value iff `shape.by_value[j]`. Then the stand-ins of each
    /// heap-dependent call ([`ResolvedCall`]), in body order: its slots, from
    /// which [`snapshot_steps`] rebuild its snapshot (`certs`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        alloc: &mut FuncRegistry,
        names: &dyn Fn(vmir::MemberId) -> String,
        certs: Certs<'_>,
        binder_base: usize,
        n_bound: usize,
        free: &[usize],
        reads: &[vmir::HeapRead],
        shape: &Shape,
        triggers: &[vmir::QuantTrigger],
        insts: &[vmir::Inst],
    ) -> Result<Self, VerifyError> {
        Self::build(
            alloc,
            names,
            certs,
            binder_base,
            n_bound,
            free,
            reads,
            shape,
            triggers,
            insts,
            0,
        )
    }

    /// The body of [`Self::new`] evaluated at a binding the recipe computes
    /// from `lead` bound variables of its own (temps `n_caps..n_caps + lead`).
    /// The body's `n_bound` binders are the temps right after them, which the
    /// caller defines with [`Self::bind`] before pushing anything else. The
    /// body's triggers name its binders, which the recipe does not bind, so
    /// none are prepared: the caller sets [`Self::groups`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn at_binding(
        alloc: &mut FuncRegistry,
        names: &dyn Fn(vmir::MemberId) -> String,
        certs: Certs<'_>,
        binder_base: usize,
        n_bound: usize,
        free: &[usize],
        reads: &[vmir::HeapRead],
        shape: &Shape,
        insts: &[vmir::Inst],
        lead: usize,
    ) -> Result<Self, VerifyError> {
        Self::build(
            alloc,
            names,
            certs,
            binder_base,
            n_bound,
            free,
            reads,
            shape,
            &[],
            insts,
            lead,
        )
    }

    /// Define the body's binders of an [`Self::at_binding`] body, in order, as
    /// steps over the captures and the lead variables.
    pub(crate) fn bind(&mut self, binding: Vec<AxiomPure>) {
        debug_assert!(self.lead > 0, "only a body at a computed binding is bound");
        self.insts
            .splice(0..0, binding.into_iter().map(AxiomInst::Val));
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        alloc: &mut FuncRegistry,
        names: &dyn Fn(vmir::MemberId) -> String,
        certs: Certs<'_>,
        binder_base: usize,
        n_bound: usize,
        free: &[usize],
        reads: &[vmir::HeapRead],
        shape: &Shape,
        triggers: &[vmir::QuantTrigger],
        insts: &[vmir::Inst],
        lead: usize,
    ) -> Result<Self, VerifyError> {
        let by_value = &shape.by_value;
        // Read `j`'s stand-in is the capture after the temps': slot `free.len() + j`.
        let mut read_temps = Vec::with_capacity(reads.len());
        let mut c = Self {
            binder_base,
            lead,
            slot: free.iter().copied().zip(0..).collect(),
            n_reads: reads.len(),
            n_calls: shape.calls.iter().map(Vec::len).sum(),
            extra: Vec::new(),
            next: 0,
            alias: HashMap::default(),
            dropped: Vec::new(),
            insts: Vec::new(),
            calls: Vec::new(),
            groups: Vec::new(),
            depths: Vec::new(),
        };
        // The steps, as body temps from `binder_base + n_bound` on, in order:
        // a read captured by value aliases its capture and drops its step; a
        // call emits its snapshot's steps instead (`spliced`, one entry per
        // call).
        let steps = insts.iter().filter(|i| match &i.kind {
            InstKind::Pure(..) => true,
            InstKind::Heap(hi) => hi.frame_exhale().is_some(),
            _ => false,
        });
        let mut call_shapes = shape.calls.iter();
        let mut call_cap = free.len() + reads.len();
        let mut spliced = Vec::new();
        let mut n_vals = 0;
        for (t, inst) in (binder_base + n_bound..).zip(steps) {
            n_vals += 1;
            match &inst.kind {
                InstKind::Pure(_, PureInst::Deref(..)) => {
                    if by_value[read_temps.len()] {
                        c.alias.insert(t, free.len() + read_temps.len());
                        c.dropped.push(t);
                    }
                    read_temps.push(t);
                }
                InstKind::Heap(hi) => {
                    let (_, call) = hi.frame_exhale().expect("filtered above");
                    let slots = call_shapes.next().expect("a shape per heap-dependent call");
                    let def = certs
                        .and_then(|m| m.get(&call.resource))
                        .ok_or(VerifyError::DependencyFailed)?;
                    let args: Vec<Val> = call.args.iter().map(|a| c.rename(a)).collect();
                    let caps: Vec<Val> =
                        (call_cap..call_cap + slots.len()).map(Val::Temp).collect();
                    call_cap += slots.len();
                    // Its first step takes the temp its own would.
                    let Val::Temp(first) = c.rename(&Val::Temp(t)) else {
                        unreachable!("a step renames to a temp")
                    };
                    let snapshot =
                        snapshot_steps(alloc, def, call.resource, &args, slots, &caps, first)?;
                    c.extra.push((t, snapshot.steps.len() - 1));
                    spliced.push(snapshot);
                }
                _ => {}
            }
        }
        let extra: usize = c.extra.iter().map(|&(_, n)| n).sum();
        c.next = c.n_caps() + lead + n_bound + n_vals - c.dropped.len() + extra;
        let read = |j: usize| {
            if *by_value.get(j)? {
                return Some(ReadStep::Captured);
            }
            let kind = crate::verify::heap::LocationKind::from_addr_type(&reads[j].addr_ty)
                .expect("a heap read's address is an address");
            Some(ReadStep::Lookup(Box::new(kind), Val::Temp(free.len() + j)))
        };
        (c.insts, c.calls) = prepare_body(alloc, names, insts, &|v| c.rename(v), &read, &spliced)?;
        // A trigger's field read names the body's read of the same heap and
        // location, and matches what that read compiled to: its captured
        // value, or `lookup(map, loc)` of its captured map. If different
        // holders frame two reads that are written alike, it names the first,
        // also below another location.
        let values = read_temps.iter().map(|&t| c.rename(&Val::Temp(t)));
        let reads: Vec<_> = reads.iter().zip(values).collect();
        let read_trig = |term: &vmir::TrigTerm, loc| {
            let j = reads
                .iter()
                .position(|(_, v)| c.is_written_as(alloc, &reads, v, term));
            let j = j.ok_or(VerifyError::Unimplemented(
                "a trigger reads a location its quantifier's body does not read",
            ))?;
            let stand = PreparedTerm::Capture(free.len() + j);
            Ok(match c.app(&reads[j].1) {
                Some((func, type_args, _)) => PreparedTerm::App {
                    head: crate::verify::rewrite::TermHead::Func {
                        func,
                        type_args: type_args.iter().cloned().collect(),
                    },
                    args: vec![stand, loc],
                },
                None => stand,
            })
        };
        let mut groups = Vec::with_capacity(triggers.len());
        let mut depths = Vec::with_capacity(triggers.len());
        for g in triggers {
            let group: Vec<PreparedTrigger> = g
                .terms
                .iter()
                .map(|t| {
                    Ok(PreparedTrigger {
                        term: prepare_trig_term(alloc, &t.term, binder_base, &c.slot, &read_trig)?,
                        must_be: t.must_be,
                    })
                })
                .collect::<Result<_, VerifyError>>()?;
            // A read captured by value stands for its value at every binding,
            // so a binder its address names is gone from the pattern. Such a
            // group binds no instance; it is dropped (typecheck guarantees
            // coverage of every group that reads no binder-dependent value).
            if covers(&group, n_bound) {
                groups.push(group);
                depths.push(g.depth);
            } else {
                crate::verify::qp_trace::note(|| {
                    "trigger group dropped: a field read resolved to one value,                      losing a binder"
                        .to_string()
                });
            }
        }
        c.groups = groups;
        c.depths = depths;
        Ok(c)
    }

    /// The capture arity: the captured temps, the read stand-ins, then the
    /// call snapshots.
    pub(crate) fn n_caps(&self) -> usize {
        self.slot.len() + self.n_reads + self.n_calls
    }

    /// Canonicalize one operand. Below `binder_base` it is a capture, and its
    /// slot is its position in `free`; a read captured by value is its
    /// capture; otherwise it is a binder or a step, which keep their order
    /// after the captures, less the dropped steps before it.
    pub(crate) fn rename(&self, v: &Val) -> Val {
        match v {
            Val::Temp(k) if *k < self.binder_base => Val::Temp(self.slot[k]),
            Val::Temp(k) if let Some(&s) = self.alias.get(k) => Val::Temp(s),
            Val::Temp(k) => {
                let gaps = self.dropped.partition_point(|d| d < k);
                let extra: usize = self
                    .extra
                    .iter()
                    .filter(|(t, _)| t <= k)
                    .map(|&(_, n)| n)
                    .sum();
                Val::Temp(self.n_caps() + self.lead + (k - self.binder_base) - gaps + extra)
            }
            lit => lit.clone(),
        }
    }

    /// The step that the canonical value `v` is, if it is one.
    pub(crate) fn step_of(&self, v: &Val) -> Option<&AxiomPure> {
        let Val::Temp(k) = v else { return None };
        let first = self.next - self.insts.len();
        match self.insts.get(k.checked_sub(first)?)? {
            AxiomInst::Val(step) => Some(step),
            _ => None,
        }
    }

    /// The application that the canonical value `v` is a step of.
    fn app(&self, v: &Val) -> Option<(crate::verify::lang::FuncId, &[Type], &[Val])> {
        match self.step_of(v)? {
            AxiomPure::App {
                func,
                type_args,
                args,
            } => Some((*func, type_args, args)),
            _ => None,
        }
    }

    /// Whether the canonical value `v` is written like the trigger term `t`, whichever
    /// holders frame the reads in it. `reads` are the body's, with their values. Each part of
    /// `t` is compared once, so a value that the body uses many times is not written out.
    fn is_written_as(
        &self,
        alloc: &FuncRegistry,
        reads: &[(&vmir::HeapRead, Val)],
        v: &Val,
        t: &vmir::TrigTerm,
    ) -> bool {
        match t {
            vmir::TrigTerm::Read { heap, loc } => reads
                .iter()
                .find(|(_, value)| value == v)
                .is_some_and(|(read, _)| {
                    read.heap == *heap
                        && self.is_written_as(alloc, reads, &self.rename(&read.addr), loc)
                }),
            vmir::TrigTerm::App {
                head,
                type_args,
                args,
            } => self.app(v).is_some_and(|(func, tys, vals)| {
                let head = crate::verify::declaration::trig_head(alloc, head, type_args);
                matches!(head, crate::verify::rewrite::TermHead::Func { func: f, type_args } if f == func && *type_args == *tys)
                    && vals.len() == args.len()
                    && vals.iter().zip(args).all(|(v, t)| self.is_written_as(alloc, reads, v, t))
            }),
            vmir::TrigTerm::Var(k) => self.rename(&Val::Temp(*k)) == *v,
            vmir::TrigTerm::Lit(lit) => Val::Literal(lit.clone()) == *v,
            vmir::TrigTerm::Wild => false,
        }
    }

    /// The trigger pattern the canonical value `v` is built as, if it mentions
    /// every one of the `n_bound` binders: captures and binders become
    /// variables, a function application step an application. `None` if some
    /// part is not matchable (an interpreted operation) or a binder is missing.
    /// A step that is used twice is written out once and is anything the second time:
    /// the steps share their parts, and written out they can be exponentially large.
    ///
    /// What a quantified permission's location `f(e(xs))` triggers on when the
    /// receiver reads the heap: the read is a `lookup` of a captured map here,
    /// which a VMIR trigger cannot name.
    pub(crate) fn pattern_of(&self, v: &Val, n_bound: usize) -> Option<PreparedTerm> {
        debug_assert_eq!(self.lead, 0, "a body at a computed binding binds no binder");
        /// `seen`: the binders the pattern has. `built`: the steps that are written out.
        fn build(
            c: &Canonical,
            v: &Val,
            n_bound: usize,
            seen: &mut [bool],
            built: &mut [bool],
        ) -> Option<PreparedTerm> {
            let n_caps = c.n_caps();
            Some(match v {
                Val::Literal(lit) => PreparedTerm::Lit(lit.clone()),
                Val::Temp(k) if *k < n_caps => PreparedTerm::Capture(*k),
                Val::Temp(k) if *k < n_caps + n_bound => {
                    seen[k - n_caps] = true;
                    PreparedTerm::Bound(k - n_caps)
                }
                Val::Temp(k) => {
                    let step = k - n_caps - n_bound;
                    if std::mem::replace(&mut built[step], true) {
                        return Some(PreparedTerm::Wild);
                    }
                    let AxiomInst::Val(AxiomPure::App {
                        func,
                        type_args,
                        args,
                    }) = c.insts.get(step)?
                    else {
                        return None;
                    };
                    let args = args.iter().map(|a| build(c, a, n_bound, seen, built));
                    PreparedTerm::App {
                        head: crate::verify::rewrite::TermHead::Func {
                            func: *func,
                            type_args: type_args.iter().cloned().collect(),
                        },
                        args: args.collect::<Option<_>>()?,
                    }
                }
            })
        }
        let mut seen = vec![false; n_bound];
        let mut built = vec![false; self.insts.len()];
        let pattern = build(self, v, n_bound, &mut seen, &mut built)?;
        seen.iter().all(|&b| b).then_some(pattern)
    }

    /// Append a step (operands already canonical) and return its temp.
    pub(crate) fn push(&mut self, p: crate::verify::rewrite::AxiomPure) -> Val {
        self.insts.push(AxiomInst::Val(p));
        self.next += 1;
        Val::Temp(self.next - 1)
    }
}

/// The recipe steps that rebuild a call's snapshot at one binding, from the
/// callee's certificate `def`, the call's `args` and the captures `caps` that
/// stand for its footprint slots (`slots`, see [`CallShape`]). Per
/// slot: its address (the slot's recipe over the arguments and earlier slot
/// values), its value (`lookup` of the captured map, or the captured value),
/// its presence (the permission, `wildcard` read as present), and its member;
/// then the `cons`. Mirrors `declaration::frame_snapshot` over stand-ins. The
/// steps' temps count from `first`; the last is the snapshot.
fn snapshot_steps(
    alloc: &mut FuncRegistry,
    def: &ResourceDefinition,
    resource: vmir::MemberId,
    args: &[Val],
    slots: &[Option<crate::verify::heap::LocationKind>],
    caps: &[Val],
    first: usize,
) -> Result<SnapshotSteps, VerifyError> {
    let mut out = Vec::new();
    let mut covers = Vec::new();
    let mut values: Vec<Val> = Vec::new();
    // What the locations of later slots name (`declaration::snapshot_value`).
    let mut named: Vec<Val> = Vec::new();
    let mut members = Vec::new();
    for (i, slot) in def.footprint.iter().enumerate() {
        let SlotShape::Single { addr, .. } = &slot.shape else {
            // A quantified slot: its value is the captured map, and the snapshot has it
            // on the slot's locations (`declaration::walk_qp_slot`, `heap::restrict`).
            let SlotShape::Quant { locs, .. } = &slot.shape else {
                unreachable!("a footprint slot is single or quantified")
            };
            let app = |func, args| AxiomPure::App {
                func,
                type_args: vec![],
                args,
            };
            let maps = alloc.value_map(&slot.kind);
            let locs = locs
                .as_ref()
                .expect("a function's precondition names its locations");
            let (func, seeds) = locs.at(args, &named);
            let locs = push(&mut out, first, app(func, seeds));
            let of = vec![caps[i].clone(), locs];
            covers.push((maps.covers, of.clone()));
            let restricted = push(&mut out, first, app(maps.restrict, of));
            let some = push(
                &mut out,
                first,
                AxiomPure::App {
                    func: alloc.option_some(),
                    type_args: vec![slot.elem.clone()],
                    args: vec![restricted.clone()],
                },
            );
            let present = slot_presence(&mut out, first, &slot.shape, args, &values)?;
            let member = optional(alloc, &mut out, first, &slot.elem, some, present.clone());
            values.push(caps[i].clone());
            named.push(match present {
                Some(_) if def.is_named_later(i) => {
                    unwrapped(alloc, &mut out, first, &slot.elem, member.clone())
                }
                _ => restricted,
            });
            members.push(member);
            continue;
        };
        let addr = splice(&mut out, first, addr, |s| s.resolve(args, &values, &[]))?;
        let value = match &slots[i] {
            Some(kind) => push(
                &mut out,
                first,
                AxiomPure::App {
                    func: alloc.value_map(kind).lookup,
                    type_args: vec![],
                    args: vec![caps[i].clone(), addr],
                },
            ),
            None => caps[i].clone(),
        };
        let elem = slot.elem.clone();
        let some = push(
            &mut out,
            first,
            AxiomPure::App {
                func: alloc.option_some(),
                type_args: vec![elem.clone()],
                args: vec![value.clone()],
            },
        );
        let present = slot_presence(&mut out, first, &slot.shape, args, &values)?;
        let member = optional(alloc, &mut out, first, &slot.elem, some, present.clone());
        named.push(match present {
            Some(_) if def.is_named_later(i) => {
                unwrapped(alloc, &mut out, first, &slot.elem, member.clone())
            }
            _ => value.clone(),
        });
        values.push(value);
        members.push(member);
    }
    push(
        &mut out,
        first,
        AxiomPure::App {
            func: alloc.cons(resource, 0),
            type_args: vec![],
            args: members,
        },
    );
    Ok(SnapshotSteps { steps: out, covers })
}

/// What a call's snapshot is rebuilt by at one binding ([`snapshot_steps`]).
pub(crate) struct SnapshotSteps {
    pub(crate) steps: Vec<AxiomInst>,
    /// What the check of the call showed of each quantified slot, a function and its
    /// arguments: that the slot's locations are held (`heap::restrict`).
    pub(crate) covers: Vec<(crate::verify::lang::FuncId, Vec<Val>)>,
}

/// The value of a snapshot member of type `elem`: unspecified if it is `None`.
fn unwrapped(
    alloc: &FuncRegistry,
    out: &mut Vec<AxiomInst>,
    first: usize,
    elem: &Type,
    member: Val,
) -> Val {
    let value = AxiomPure::App {
        func: alloc.option_value(),
        type_args: vec![elem.clone()],
        args: vec![member],
    };
    push(out, first, value)
}

/// `value`, which the member of `slot` has where the slot is present, as the locations of later
/// slots name it (`declaration::snapshot_value`).
pub(crate) fn snapshot_value(
    alloc: &mut FuncRegistry,
    out: &mut Vec<AxiomInst>,
    first: usize,
    slot: &crate::verify::cert::SlotRecipe,
    args: &[Val],
    values: &[Val],
    value: Val,
) -> Result<Val, VerifyError> {
    let Some(present) = slot_presence(out, first, &slot.shape, args, values)? else {
        return Ok(value);
    };
    let some = AxiomPure::App {
        func: alloc.option_some(),
        type_args: vec![slot.elem.clone()],
        args: vec![value],
    };
    let some = push(out, first, some);
    let member = optional(alloc, out, first, &slot.elem, some, Some(present));
    Ok(unwrapped(alloc, out, first, &slot.elem, member))
}

/// `some` where `present`, `None` elsewhere: a snapshot member of type `elem`.
fn optional(
    alloc: &mut FuncRegistry,
    out: &mut Vec<AxiomInst>,
    first: usize,
    elem: &Type,
    some: Val,
    present: Option<Val>,
) -> Val {
    let Some(present) = present else {
        return some;
    };
    let none = AxiomPure::App {
        func: alloc.option_none(),
        type_args: vec![elem.clone()],
        args: vec![],
    };
    let none = push(out, first, none);
    push(out, first, AxiomPure::Ternary(present, some, none))
}

/// Append a step to `out`, whose temps count from `first`; its temp.
fn push(out: &mut Vec<AxiomInst>, first: usize, p: AxiomPure) -> Val {
    out.push(AxiomInst::Val(p));
    Val::Temp(first + out.len() - 1)
}

/// Append a certificate recipe's steps to `out` (temps from `first`), its
/// parameters and slot values read as `seed` says; its result.
pub(crate) fn splice(
    out: &mut Vec<AxiomInst>,
    first: usize,
    r: &BodyRecipe,
    seed: impl Fn(&SeedRef) -> Val,
) -> Result<Val, VerifyError> {
    assert!(
        r.token_steps.is_empty(),
        "nothing here would state the tokens of the spliced recipe"
    );
    let mut map: Vec<Val> = r.seed_refs.iter().map(seed).collect();
    let rename = |map: &[Val], v: &Val| match v {
        Val::Temp(k) => map[*k].clone(),
        lit => lit.clone(),
    };
    for step in &r.steps {
        out.push(crate::verify::cert::map_operands(step, |v| rename(&map, v)));
        map.push(Val::Temp(first + out.len() - 1));
    }
    Ok(rename(&map, &r.res))
}

/// Where a footprint slot is present, as a step of `out`: where a single location's amount
/// is positive, or where every condition in front of a set holds. `None` when it always is.
/// (Conjuncts in front of a set hold wherever its resource does, so what is left of them
/// are the branches.)
pub(crate) fn slot_presence(
    out: &mut Vec<AxiomInst>,
    first: usize,
    shape: &SlotShape<BodyRecipe, PermRecipe>,
    args: &[Val],
    values: &[Val],
) -> Result<Option<Val>, VerifyError> {
    let guards = match shape {
        SlotShape::Single { perm, .. } => {
            return presence(out, first, perm, &perm.res, args, values);
        }
        SlotShape::Quant { guards, .. } => guards,
    };
    let mut present = None;
    for (guard, p) in guards.iter().rev() {
        let guard = splice(out, first, guard, |s| s.resolve(args, values, &[]))?;
        let rest = present.unwrap_or(vmir::TRUE);
        let step = match p {
            Polarity::Positive => AxiomPure::Ternary(guard, rest, vmir::FALSE),
            Polarity::Negative => AxiomPure::Ternary(guard, vmir::FALSE, rest),
        };
        present = Some(push(out, first, step));
    }
    Ok(present)
}

/// Whether a footprint slot of permission `perm` (at `v`) is present, as a
/// step of `out`: `None` when it always is (a `wildcard`). In a function's
/// precondition every amount is a `wildcard`, or `0` where nothing is asked for.
pub(crate) fn presence(
    out: &mut Vec<AxiomInst>,
    first: usize,
    perm: &PermRecipe,
    v: &vmir::PermVal<BodyRecipe>,
    args: &[Val],
    values: &[Val],
) -> Result<Option<Val>, VerifyError> {
    Ok(match v {
        vmir::PermVal::Wildcard => None,
        vmir::PermVal::Amount(r) => {
            let amount = splice(out, first, r, |s| s.resolve(args, values, &[]))?;
            let zero = Val::Literal(vmir::Literal::Real(num::BigInt::from(0).into()));
            Some(push(
                out,
                first,
                AxiomPure::Binary(vmir::BinOp::LtR, zero, amount),
            ))
        }
        vmir::PermVal::Temp(i) => {
            let vmir::PermInst::Ite(cond, then, els) = &perm.steps[*i];
            let cond = splice(out, first, cond, |s| s.resolve(args, values, &[]))?;
            let then = presence(out, first, perm, then, args, values)?;
            let els = presence(out, first, perm, els, args, values)?;
            match (then, els) {
                (None, None) => None,
                (then, els) => Some(push(
                    out,
                    first,
                    AxiomPure::Ternary(cond, then.unwrap_or(vmir::TRUE), els.unwrap_or(vmir::TRUE)),
                )),
            }
        }
    })
}

/// Every `Generic(i)` index `q` mentions: its binder types, its triggers' type
/// arguments, and every type of its body — nested quantifiers included when
/// `deep`.
fn forall_generics(q: &vmir::Forall, deep: bool, out: &mut crate::dhash::HashSet<usize>) {
    fn trig(t: &vmir::TrigTerm, out: &mut crate::dhash::HashSet<usize>) {
        t.collect_generics(out);
    }
    q.bound.iter().for_each(|ty| ty.collect_generics(out));
    q.triggers
        .iter()
        .flat_map(vmir::QuantTrigger::patterns)
        .for_each(|t| trig(t, out));
    for inst in &q.body.insts {
        let InstKind::Pure(ty, pi) = &inst.kind else {
            continue;
        };
        ty.collect_generics(out);
        match pi {
            PureInst::FunctionCall(fc) => fc.type_args.iter().for_each(|t| t.collect_generics(out)),
            PureInst::AdtCons { type_args, .. }
            | PureInst::AdtProj { type_args, .. }
            | PureInst::AdtIs { type_args, .. } => {
                type_args.iter().for_each(|t| t.collect_generics(out))
            }
            PureInst::Coll { tys, .. } => tys.iter().for_each(|t| t.collect_generics(out)),
            PureInst::CollLit { elem_ty, .. } => elem_ty.collect_generics(out),
            PureInst::Forall(inner) if deep => forall_generics(inner, deep, out),
            _ => {}
        }
    }
}
