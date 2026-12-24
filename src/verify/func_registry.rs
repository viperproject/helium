//! Verifier-side ADT id allocator.
//!
//! ADT operations (`PureInst::{AdtCons,AdtProj,AdtIs}` and predicate snapshots)
//! are interpreted as `Symbolic::FuncApp`s over **verifier-minted** function ids,
//! distinct from any VMIR declaration id — so no synthetic tester/`@dtor`/
//! constructor declarations exist. The registry mints the constructors, testers and
//! projections of every ADT when it is built and records the [`Role`] of each,
//! which is all the structural rules know of them.
//!
//! The e-graph is **polymorphic**, not monomorphized: a generic operation gets
//! **one** id, and its ground type arguments are part of the application
//! (`Symbolic::FuncApp(FuncId, Box<[Type]>, _)`), not children. That keeps
//! instantiations apart (`Box[Int]` vs `Box[Bool]`), and the reductions are
//! instantiation-agnostic.
//!
//! The allocator is owned by `verify::verify` and threaded `&mut` through each
//! (sequential) verification unit, so a function gets the **same** id wherever it
//! appears — required for a resource certificate's grafted nodes to
//! congruence-match the caller.

use crate::dhash::{HashMap, HashSet};
use std::{fmt::Debug, hash::Hash, sync::Arc};

use crate::verify::egraph::symbols::{Role, Symbols};
use crate::verify::heap::LocationKind;
use crate::verify::lang::FuncId;
use crate::vmir::{Declaration, MemberId, Opening, Program, Type};

#[derive(Debug, Clone, Copy)]
pub enum FuncKind {
    Decl(MemberId),
    Cons {
        head: MemberId,
        variant: usize,
    },
    Proj {
        head: MemberId,
        variant: usize,
        field: usize,
    },
    IsVariant {
        head: MemberId,
        variant: usize,
    },
    Limited(MemberId),
    /// `f%pre`, over the parameters of `f`.
    PreToken(MemberId),
    /// `f%made`, over the parameters of `f`.
    MadeToken(MemberId),
    /// `f%open`, over the parameters of `f`.
    OpenToken(MemberId),
    /// A quantifier's token, over its captures, at its type arguments
    /// ([`Calls`](crate::verify::rewrite::Calls)).
    ForallToken,
    /// A skolem function: the witness of an existential in a built-in axiom's
    /// conclusion, applied to the instance's binders, so every instance at one
    /// σ has the same witness. Indexes the registry's skolem signatures (see
    /// [`FuncRegistry::skolem_signature`]).
    Skolem(usize),
}

/// A skolem function's signature, generic over its axiom's type parameters
/// (`Generic(i)`), substituted by an application's type arguments.
#[derive(Debug, Clone)]
pub struct SkolemSig {
    pub params: Vec<Type>,
    pub ret: Type,
}

/// The value-map functions of one location kind (see
/// [`FuncRegistry::value_map`]): `lookup(m, a)` reads the value at address `a`
/// of map `m`, and `store(m, a, v)` is `m` with `a` set to `v`.
/// `restrict(m, S)` is `m` on the locations `S` only, `covers(m, S)` says that what has the
/// map `m` holds all of them, and `within(S, T)` that they are among the locations `T` (see
/// `heap::restrict`).
#[derive(Debug, Clone, Copy)]
pub struct ValueFunction {
    pub lookup: FuncId,
    pub store: FuncId,
    pub restrict: FuncId,
    pub covers: FuncId,
    pub within: FuncId,
}

/// A function's precondition token, as [`FuncRegistry::fn_pre_token`] hands it
/// out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FuncPreToken {
    /// `f%pre`, minted on first use.
    PreToken(FuncId),
    /// An uninterpreted function with no contract: no precondition, no
    /// postcondition and no body. A token would gate nothing (no unfold rule, no
    /// post fact), so none is minted and none is released at its calls. Decided
    /// once, for every function, in [`FuncRegistry::new`].
    Unconstrained,
}

impl FuncPreToken {
    /// Whether a function declaration gets no pre-token at all (see
    /// [`FuncPreToken::Unconstrained`]).
    fn is_unconstrained(f: &crate::vmir::Function) -> bool {
        f.requires.is_none() && f.ensures.is_none() && f.body.is_none()
    }
}

/// The id minted for `key`, which starts with the ADT's head.
fn adt_function<K: Eq + Hash + Debug>(ids: &HashMap<K, FuncId>, what: &str, key: K) -> FuncId {
    *ids.get(&key).unwrap_or_else(|| {
        panic!("no {what} {key:?} in the ADTs and the snapshots of self-framed resources")
    })
}

/// Allocates and names the verifier ids for polymorphic ADT constructors /
/// testers / projections, and records their roles for the rules.
pub struct FuncRegistry {
    /// Next func id to mint (starts past every real declaration id, so a minted
    /// id never collides with a plain function reusing its declaration index).
    next: usize,

    /// Returns the kind of function.
    kind: HashMap<FuncId, FuncKind>,

    /// Keyed by **concept**, not by type instantiation: one id per `(head,
    /// variant)` / `(head, variant, field)`. The e-graph is polymorphic —
    /// the ground type args are part of the application, so a single id serves
    /// every instantiation.
    cons: HashMap<(MemberId, usize), FuncId>,
    proj: HashMap<(MemberId, usize, usize), FuncId>,
    /// The tester `Adt::Ctor?` of each `(head, variant)`: the discriminator
    /// `x.isCtor`, one `Bool` function per variant.
    adt_is: HashMap<(MemberId, usize), FuncId>,
    /// Limited-function twin id per recursive function (see
    /// [`FuncRegistry::limited`]): an uninterpreted `f'` with no unfold rule,
    /// used to break recursive unfolding.
    limited: HashMap<MemberId, FuncId>,
    /// Precondition-token id keyed on the **function member**, over the
    /// function's own args `fargs`. Minted identically for every function flavour
    /// except an unconstrained one ([`FuncPreToken::Unconstrained`], entered up
    /// front by [`FuncRegistry::new`]): it is the `forall`-style presence trigger
    /// that gates the definitional body-unfold (`rewrite::function`), unless the
    /// function has an [`open_token`](FuncRegistry::open_token), and its *truth*,
    /// released at the call under that call's pc, is what lets the function's
    /// facts fire. The one and only precondition token.
    fn_pre_token: HashMap<MemberId, FuncPreToken>,
    /// See [`FuncRegistry::made_token`].
    made_token: HashMap<MemberId, FuncId>,
    /// See [`FuncRegistry::open_token`].
    open_token: HashMap<MemberId, FuncId>,
    /// The value-map functions of each location kind a quantified permission
    /// uses, minted on first use (see [`Self::value_map`]).
    fn_value_map: HashMap<LocationKind, ValueFunction>,
    /// Display names for minted ids (which are outside the interner).
    names: HashMap<FuncId, String>,
    /// What the structural rules know of each function: the constructors, testers
    /// and projections of every ADT, and the unique constants. Complete once
    /// [`FuncRegistry::new`] returns, because the interner built from it
    /// ([`Self::symbols`]) is shared by every e-graph of the program.
    roles: HashMap<FuncId, Role>,
    /// The program's interner, made on first use.
    symbols: std::sync::OnceLock<Arc<Symbols>>,
    /// The ids of every `unique` domain function (`vmir::Function::unique`).
    unique_fns: HashSet<FuncId>,
    /// The `forall`s **reached so far**, compiled on demand (see
    /// [`crate::verify::quant::intern_forall`]). It lives here because interning a
    /// recipe needs the `FuncId` minting this registry owns. Shared with the
    /// interner ([`Symbols`]), through which a graph compiles the recipe of a
    /// quantifier that reaches it: a recipe is added on the eval walk, never from
    /// inside a rule.
    quant_table: std::sync::Arc<std::sync::RwLock<crate::verify::quant::RecipeTable>>,
    /// The functions of amounts and spread value maps (`heap::spread`), with their
    /// definitions. For the whole program: what a function or a predicate says of such a map
    /// is about the map that its caller names, too.
    pub(crate) spread_fns: crate::verify::heap::SpreadFns,
    /// See [`Self::quantifier_name`].
    quantifier_names: HashMap<QuantifierKey, std::rc::Rc<QuantifierName>>,
    /// The signature of each skolem function, by its [`FuncKind::Skolem`] index.
    skolems: Vec<SkolemSig>,
    /// Each collection kind's axiom skolem functions, minted with its
    /// recipes, by `CollKind` (`CollKind::ALL` order).
    coll_skolems: [Option<crate::verify::builtin_axioms::Skolems>; 4],
    /// See [`Self::spread_definitions`].
    spread_maps: HashMap<FuncId, Vec<(crate::verify::lang::RecipeId, Vec<usize>)>>,
}

/// The quantifier, the types of its captured temps, and of what stands for each read.
type QuantifierKey = (
    crate::verify::lang::RecipeId,
    Vec<Type>,
    Vec<(LocationKind, bool)>,
);

/// The functions that name the value of a quantifier ([`FuncRegistry::quantifier_name`]). What
/// it has read so far is one term, which grows by one step per read.
pub(crate) struct QuantifierName {
    /// Of the captured temps: nothing is read yet.
    pub(crate) start: FuncId,
    /// For each read, if a map stands for it the locations that it reads, given what was read
    /// before; and what is read then.
    pub(crate) reads: Vec<(Option<FuncId>, FuncId)>,
    /// The value, given all that is read.
    pub(crate) value: FuncId,
}

// Builtin reserved operator ids (starting from the top of the usize space).
pub const BUILTIN_OPTION_SOME: FuncId = FuncId(usize::MAX - 1);
pub const BUILTIN_OPTION_NONE: FuncId = FuncId(usize::MAX - 2);
pub const BUILTIN_OPTION_VALUE: FuncId = FuncId(usize::MAX - 3);
pub const BUILTIN_OPTION_IS_SOME: FuncId = FuncId(usize::MAX - 4);
pub const BUILTIN_OPTION_IS_NONE: FuncId = FuncId(usize::MAX - 5);
/// Synthetic ADT head for the builtin `Option` (which has no `Adt` declaration).
pub const BUILTIN_OPTION_HEAD: MemberId = MemberId(usize::MAX);

impl FuncRegistry {
    /// Registers the functions of `program`'s declarations, and mints the
    /// constructors, testers and projections of every ADT head (an ADT
    /// declaration, or a predicate for its snapshot, see [`Type::Snap`]).
    /// Everything else is minted when a body first needs it.
    pub fn new(program: &Program) -> Self {
        let mut registry = FuncRegistry {
            next: program.decls.len(),
            ..Self::empty()
        };
        let contracts: HashSet<MemberId> = (program.decls.iter())
            .filter_map(|decl| match decl {
                Declaration::Function(f) => Some(f),
                _ => None,
            })
            .flat_map(|f| {
                let ensures = f.ensures.iter().map(|ensures| ensures.member);
                f.requires.into_iter().chain(ensures)
            })
            .collect();
        for (id, decl) in program.decls.iter_enumerated() {
            // Declaration-backed ids are never minted: `func_id_for_member` reuses
            // the member index. Every `Function` (plain, domain, contract) and every
            // `Resource` (its field/predicate location function) can be applied, so
            // each gets its `Decl` kind here.
            let func = func_id_for_member(id);
            match decl {
                Declaration::Function(f) => {
                    registry.kind.insert(func, FuncKind::Decl(id));
                    if f.unique {
                        assert!(
                            f.params.is_empty() && f.body.is_none(),
                            "unique function `{}` must be a nullary abstract constant",
                            program.name(id)
                        );
                        registry.unique_fns.insert(func);
                        registry.roles.insert(func, Role::Unique);
                    }
                    if contracts.contains(&id) {
                        registry.roles.insert(func, Role::Contract);
                    }
                    // The uninterpreted functions are recorded explicitly now; every other
                    // function's `f%pre` is minted lazily by `fn_pre_token`, so the ids
                    // of the tokens actually used keep their first-use order.
                    if FuncPreToken::is_unconstrained(f) {
                        registry
                            .fn_pre_token
                            .insert(id, FuncPreToken::Unconstrained);
                    }
                    if f.body.is_some() && f.opaque {
                        let name = format!("{}%open", program.name(id));
                        let token = registry.mint(name, FuncKind::OpenToken(id));
                        registry.open_token.insert(id, token);
                    }
                }
                Declaration::Resource(r) => {
                    registry.kind.insert(func, FuncKind::Decl(id));
                    if let Some(snapshot) = r.derive_snapshot() {
                        let label = format!("{}@snap", program.name(id));
                        registry.mint_adt(id, &label, &snapshot, program);
                    }
                }
                Declaration::Adt(adt) => {
                    registry.mint_adt(id, program.name(id), adt, program);
                }
                Declaration::Domain(_) | Declaration::Axiom(_) | Declaration::Method(_) => {}
            }
        }
        registry
    }

    /// The program's compiled `forall`s, filled in **as bodies are walked** —
    /// a recipe exists only once the quantifier that needs it has been reached.
    /// Cheap to clone (`Arc`).
    pub(crate) fn quant_table(
        &self,
    ) -> &std::sync::Arc<std::sync::RwLock<crate::verify::quant::RecipeTable>> {
        &self.quant_table
    }

    /// An allocator with no ADT heads: only the builtin `Option` ids, names and
    /// roles. The base [`FuncRegistry::new`] builds on; also used directly by
    /// tests / programs without ADTs.
    pub fn empty() -> Self {
        let mut names = HashMap::default();
        names.insert(BUILTIN_OPTION_SOME, "Option::Some".to_string());
        names.insert(BUILTIN_OPTION_NONE, "Option::None".to_string());
        names.insert(BUILTIN_OPTION_VALUE, "Option::Some.0".to_string());
        names.insert(BUILTIN_OPTION_IS_SOME, "Option::Some?".to_string());
        names.insert(BUILTIN_OPTION_IS_NONE, "Option::None?".to_string());

        let ctors: Arc<[FuncId]> = Arc::from([BUILTIN_OPTION_SOME, BUILTIN_OPTION_NONE]);
        let mut roles = HashMap::default();
        add_roles(
            &mut roles,
            BUILTIN_OPTION_HEAD,
            &ctors,
            &[BUILTIN_OPTION_IS_SOME, BUILTIN_OPTION_IS_NONE],
            &[vec![BUILTIN_OPTION_VALUE], vec![]],
        );

        let kind: HashMap<_, _> = [
            (
                BUILTIN_OPTION_SOME,
                FuncKind::Cons {
                    head: BUILTIN_OPTION_HEAD,
                    variant: 0,
                },
            ),
            (
                BUILTIN_OPTION_NONE,
                FuncKind::Cons {
                    head: BUILTIN_OPTION_HEAD,
                    variant: 1,
                },
            ),
            (
                BUILTIN_OPTION_VALUE,
                FuncKind::Proj {
                    head: BUILTIN_OPTION_HEAD,
                    variant: 0,
                    field: 0,
                },
            ),
            (
                BUILTIN_OPTION_IS_SOME,
                FuncKind::IsVariant {
                    head: BUILTIN_OPTION_HEAD,
                    variant: 0,
                },
            ),
            (
                BUILTIN_OPTION_IS_NONE,
                FuncKind::IsVariant {
                    head: BUILTIN_OPTION_HEAD,
                    variant: 1,
                },
            ),
        ]
        .into_iter()
        .collect();

        FuncRegistry {
            next: 0,
            kind,
            cons: HashMap::default(),
            proj: HashMap::default(),
            adt_is: HashMap::default(),
            limited: HashMap::default(),
            fn_pre_token: HashMap::default(),
            made_token: HashMap::default(),
            open_token: HashMap::default(),
            fn_value_map: Default::default(),
            names,
            roles,
            symbols: Default::default(),
            unique_fns: HashSet::default(),
            quant_table: Default::default(),
            spread_fns: Default::default(),
            quantifier_names: Default::default(),
            skolems: Vec::new(),
            coll_skolems: [None, None, None, None],
            spread_maps: HashMap::default(),
        }
    }

    /// Constructor id for variant `variant` of `adt`. Polymorphic — one id for
    /// every instantiation; the ground type args are part of the application,
    /// never key the id.
    pub fn cons(&self, adt: MemberId, variant: usize) -> FuncId {
        adt_function(&self.cons, "constructor", (adt, variant))
    }

    /// Field-`field` projection id of variant `variant` of `adt`.
    pub fn proj(&self, adt: MemberId, variant: usize, field: usize) -> FuncId {
        adt_function(&self.proj, "projection", (adt, variant, field))
    }

    /// Tester id `Adt::Ctor?` of variant `variant` of `adt`: the `Bool`
    /// discriminator a VMIR `AdtIs` / `TrigHead::AdtIs` lowers to.
    pub fn adt_is(&self, adt: MemberId, variant: usize) -> FuncId {
        adt_function(&self.adt_is, "tester", (adt, variant))
    }

    /// The limited-function twin id `f'` of recursive function `func` (minting it
    /// on first use). `f'` is **uninterpreted** — no unfold rule is ever
    /// registered for it — so a recursive call routed through `f'` never unfolds
    /// further, bounding saturation. A full `f`'s unfold rule additionally frames
    /// `f(x) == f'(x)` so a materialized `f(x)` value flows to its twin. `name` is
    /// the function's source name (the registry holds no interner), used only for
    /// the display label `name#lim`.
    pub fn limited(&mut self, func: MemberId, name: &str) -> FuncId {
        if let Some(&id) = self.limited.get(&func) {
            return id;
        }
        let id = self.mint(format!("{name}#lim"), FuncKind::Limited(func));
        self.limited.insert(func, id);
        id
    }

    /// The uniform **function** precondition token `f%pre` (minting it on first
    /// use), keyed on the function member and applied to the function's own args
    /// `fargs`. Uninterpreted — no unfold rule — it is only ever *added* (present)
    /// at a genuine value-position call line; its presence is the trigger that
    /// lets [`crate::verify::rewrite::function`] unfold `f(fargs)==body` (for an
    /// opaque function `f%open` does that, see [`Self::open_token`]).
    /// Identical for heap-free and heap-dep functions. A function with no
    /// precondition, no postcondition and no body is [`FuncPreToken::Unconstrained`]
    /// (recorded by [`FuncRegistry::new`]) and never gets a token.
    pub fn fn_pre_token(&mut self, func: MemberId, name: &str) -> FuncPreToken {
        if let Some(&token) = self.fn_pre_token.get(&func) {
            return token;
        }
        let token =
            FuncPreToken::PreToken(self.mint(format!("{name}%pre"), FuncKind::PreToken(func)));
        self.fn_pre_token.insert(func, token);
        token
    }

    /// Mint a quantifier's token `name` (see [`FuncKind::ForallToken`]).
    pub(crate) fn forall_token(&mut self, name: &str) -> FuncId {
        self.mint(name.to_string(), FuncKind::ForallToken)
    }

    /// Mint the token `f%made` of a function `f` of a recursion cycle. Before any
    /// quantifier is compiled: equal quantifiers share their
    /// [`Calls`](crate::verify::rewrite::Calls), and the first one that is compiled,
    /// maybe an axiom's, sets them.
    pub(crate) fn mint_made_token(&mut self, func: MemberId, name: &str) {
        let id = self.mint(format!("{name}%made"), FuncKind::MadeToken(func));
        self.made_token.insert(func, id);
    }

    /// The token `f%made(args)`: the body or contract being verified makes the call
    /// `f(args)`. It releases the induction hypothesis, so only the walk of that body may
    /// state it. For a call in a quantifier, the walk states
    /// [`Calls::made`](crate::verify::rewrite::Calls), and the instances state `f%made`.
    /// `f%pre` would not do: an axiom states it too, even for the call whose
    /// postcondition is being proven. `None` if `f` is in no recursion cycle or has no
    /// postcondition.
    pub(crate) fn made_token(&self, func: MemberId) -> Option<FuncId> {
        self.made_token.get(&func).copied()
    }

    /// The token `f%open(args)`: a call `f(args)` that is open ([`Opening::Open`]) was made.
    /// It takes the place of `f%pre(args)` in the definition of `f`:
    ///
    /// ```text
    /// f%open(args) ==> f(args) == body,    f%pre(args) ==> post(args, f(args))
    /// ```
    ///
    /// That is sound because `f%open(args)` never holds where the precondition of
    /// `f(args)` was not shown: only [`Self::call_tokens`] hands the token out to be
    /// stated, and always together with `f%pre`, to one instruction that states both of
    /// the same arguments and under the same path condition.
    ///
    /// `None` if `f` has no body or is not [`opaque`](crate::vmir::Function::opaque). A
    /// body then stands behind `f%pre`.
    pub(crate) fn open_token(&self, func: MemberId) -> Option<FuncId> {
        self.open_token.get(&func).copied()
    }

    /// The tokens that a call `func(args)` states, each of `args` and under the path
    /// condition of the call.
    pub(crate) fn call_tokens(
        &mut self,
        func: MemberId,
        name: &str,
        opening: Opening,
    ) -> impl Iterator<Item = FuncId> + use<> {
        let pre = match self.fn_pre_token(func, name) {
            FuncPreToken::PreToken(token) => Some(token),
            FuncPreToken::Unconstrained => None,
        };
        let open = match opening {
            Opening::Open => self.open_token(func),
            Opening::Closed => None,
        };
        pre.into_iter().chain(open)
    }

    /// Mint a skolem function `name` of signature `sig` (see [`FuncKind::Skolem`]).
    fn skolem(&mut self, name: &str, sig: SkolemSig) -> FuncId {
        let id = self.mint(name.to_string(), FuncKind::Skolem(self.skolems.len()));
        self.skolems.push(sig);
        id
    }

    /// Mint a fresh inverse function of a quantified permission, `params ->
    /// ret` (see `heap::quantified_permissions`). A skolem like any other, so
    /// the backends that know skolems need nothing new; fresh per call, since
    /// one inverse belongs to one inhaled chunk set.
    pub(crate) fn qp_inverse(&mut self, params: Vec<Type>, ret: Type) -> FuncId {
        let name = format!("qp_inv#{}", self.skolems.len());
        self.skolem(&name, SkolemSig { params, ret })
    }

    /// Mint the amount function of a chunk set's body over its captures and a
    /// location: what one binding holds there (see `heap::amount`).
    pub(crate) fn qp_amount(&mut self, params: Vec<Type>) -> FuncId {
        let name = format!("qp_amount#{}", self.skolems.len());
        self.skolem(
            &name,
            SkolemSig {
                params,
                ret: Type::Real,
            },
        )
    }

    /// Mint the value-map function of a spread over its holders' arguments
    /// (see `heap::spread`).
    pub(crate) fn spread_map(&mut self, params: Vec<Type>, ret: Type) -> FuncId {
        let name = format!("qp_spread#{}", self.skolems.len());
        self.skolem(&name, SkolemSig { params, ret })
    }

    /// Record the definitions of the spread map `func`, once.
    pub(crate) fn define_spread_map(
        &mut self,
        func: FuncId,
        definitions: Vec<(crate::verify::lang::RecipeId, Vec<usize>)>,
    ) {
        let old = self.spread_maps.insert(func, definitions);
        assert!(old.is_none(), "a spread map is defined once");
    }

    /// What defines the spread map `func` (`heap::spread`), each a quantifier with the
    /// positions of its captures among the arguments. Empty for any other function. It
    /// holds for any arguments, so it is stated wherever a recipe that applies `func` is
    /// built, and no recipe has to carry it.
    pub(crate) fn spread_definitions(
        &self,
        func: FuncId,
    ) -> &[(crate::verify::lang::RecipeId, Vec<usize>)] {
        self.spread_maps.get(&func).map_or(&[], |of| of)
    }

    /// Mint the function that names the locations of a quantified footprint slot
    /// (see `heap::restrict`).
    pub(crate) fn slot_locations(&mut self, params: Vec<Type>, ret: Type) -> FuncId {
        let name = format!("locs#{}", self.skolems.len());
        self.skolem(&name, SkolemSig { params, ret })
    }

    /// The functions that name the value of a quantifier by what it reads (see
    /// `heap::restrict`). One group per `quantifier` and the types of its captures: `temps`,
    /// then for each read what stands for it, a map (`true`) or a value. So what a function
    /// says of its value and what its caller knows is the same.
    /// Only a certificate mints them (`mint`). To any other walk they are `None` if no
    /// certificate states this quantifier: then there is no value to compare it with.
    pub(crate) fn quantifier_name(
        &mut self,
        quantifier: crate::verify::lang::RecipeId,
        temps: Vec<Type>,
        reads: Vec<(LocationKind, bool)>,
        mint: bool,
    ) -> Option<std::rc::Rc<QuantifierName>> {
        let key = (quantifier, temps, reads);
        if let Some(found) = self.quantifier_names.get(&key) {
            return Some(found.clone());
        }
        if !mint {
            return None;
        }
        let (_, temps, reads) = &key;
        let mut func = |name: &str, params: Vec<Type>, ret| {
            let name = format!("{name}#{}", self.skolems.len());
            self.skolem(&name, SkolemSig { params, ret })
        };
        let start = func("captured", temps.clone(), Type::Reads);
        let reads = reads.iter().map(|(kind, is_map)| {
            let addr = Box::new(kind.addr_type());
            let (locations, read) = match is_map {
                true => {
                    let locs = Type::Locations(addr.clone());
                    let locs = func("read_locs", vec![Type::Reads], locs);
                    (Some(locs), Type::ValueMap(addr))
                }
                false => (None, kind.value.clone()),
            };
            let then = func("read", vec![Type::Reads, read], Type::Reads);
            (locations, then)
        });
        let reads = reads.collect();
        let value = func("forall_value", vec![Type::Reads], Type::Bool);
        let name = std::rc::Rc::new(QuantifierName {
            start,
            reads,
            value,
        });
        self.quantifier_names.insert(key, name.clone());
        Some(name)
    }

    /// Mint the fresh wildcard function of a produced quantified permission,
    /// from its location's address type to a permission (see
    /// `heap::Captures::wildcard`).
    pub(crate) fn qp_wildcard(&mut self, loc_ty: Type) -> FuncId {
        let name = format!("qp_wc#{}", self.skolems.len());
        self.skolem(
            &name,
            SkolemSig {
                params: vec![loc_ty],
                ret: Type::Real,
            },
        )
    }

    /// The value-map functions of location kind `kind` (minting them on first
    /// use): the values of a quantified chunk set are one map of type
    /// `ValueMap(Addr<kind>)`, read with `lookup` and written with `store`.
    /// Skolems, so z3 and type inference handle them as any other; their
    /// read-over-write axiom is assumed separately.
    pub(crate) fn value_map(&mut self, kind: &LocationKind) -> ValueFunction {
        if let Some(&f) = self.fn_value_map.get(kind) {
            return f;
        }
        let addr = Type::Addr {
            group: kind.group,
            value: Box::new(kind.value.clone()),
            bound: kind.bound.clone(),
        };
        let map = Type::ValueMap(Box::new(addr.clone()));
        let locs = Type::Locations(Box::new(addr.clone()));
        let name = format!("vmap#g{}", lasso::Key::into_usize(kind.group));
        let f = ValueFunction {
            lookup: self.skolem(
                &format!("{name}.lookup"),
                SkolemSig {
                    params: vec![map.clone(), addr.clone()],
                    ret: kind.value.clone(),
                },
            ),
            store: self.skolem(
                &format!("{name}.store"),
                SkolemSig {
                    params: vec![map.clone(), addr, kind.value.clone()],
                    ret: map.clone(),
                },
            ),
            restrict: self.skolem(
                &format!("{name}.restrict"),
                SkolemSig {
                    params: vec![map.clone(), locs.clone()],
                    ret: map.clone(),
                },
            ),
            covers: self.skolem(
                &format!("{name}.covers"),
                SkolemSig {
                    params: vec![map, locs.clone()],
                    ret: Type::Bool,
                },
            ),
            within: self.skolem(
                &format!("{name}.within"),
                SkolemSig {
                    params: vec![locs.clone(), locs],
                    ret: Type::Bool,
                },
            ),
        };
        self.fn_value_map.insert(kind.clone(), f);
        f
    }

    /// The axioms of `kind`'s value map (see `verify::builtin_axioms::value_map`),
    /// minting its functions and compiling them into the recipe table on first
    /// use.
    pub(crate) fn value_map_axioms(
        &mut self,
        kind: &LocationKind,
    ) -> Vec<(FuncId, crate::verify::lang::RecipeId)> {
        let f = self.value_map(kind);
        self.quant_table
            .write()
            .expect("recipe table lock")
            .value_map_axioms(kind, f)
    }

    /// The parameter and return types of the skolem function of kind
    /// `Skolem(index)`, applied at the type arguments `tys`.
    pub fn skolem_signature(&self, index: usize, tys: &[Type]) -> (Vec<Type>, Type) {
        let sig = &self.skolems[index];
        let params = sig.params.iter().map(|t| t.subst_generics(tys)).collect();
        (params, sig.ret.subst_generics(tys))
    }

    /// The recipes of the built-in axioms of the collection `kind`
    /// (`verify::builtin_axioms`), compiled into the recipe table on the first
    /// call, with the skolem functions their witnesses are terms of.
    pub(crate) fn coll_axioms(
        &mut self,
        kind: crate::vmir::CollKind,
        antecedent_triggers: bool,
    ) -> Vec<crate::verify::lang::RecipeId> {
        let slot = kind as usize;
        if self.coll_skolems[slot].is_none() {
            let s = crate::verify::builtin_axioms::Skolems::mint(kind, |name, sig| {
                self.skolem(name, sig)
            });
            self.coll_skolems[slot] = Some(s);
        }
        let skolems = self.coll_skolems[slot].as_ref().expect("just minted");
        self.quant_table
            .write()
            .expect("recipe table lock")
            .coll_axioms(kind, skolems, antecedent_triggers)
    }

    // ---- Builtin `Option` resolution -------------------------------------
    // `Option[T]` is a builtin parametric type (`vmir::Type::Option`). These are
    // the dedicated way to request its monomorphic instance, rather than open-
    // coding `cons`/`proj`. (`Seq`/`Set`/`Map`/`Multiset` are `Type::Coll`,
    // axiomatized in `verify::builtin_axioms`.)

    /// Constructor id of `Some` (variant 0) of `Option`.
    pub fn option_some(&self) -> FuncId {
        BUILTIN_OPTION_SOME
    }

    /// Constructor id of `None` (variant 1) of `Option`.
    pub fn option_none(&self) -> FuncId {
        BUILTIN_OPTION_NONE
    }

    /// Projection id recovering the `Some` payload of `Option`.
    pub fn option_value(&self) -> FuncId {
        BUILTIN_OPTION_VALUE
    }

    /// The program's interner, with the role of every function known to the
    /// structural rules.
    pub(crate) fn symbols(&self) -> Arc<Symbols> {
        let make = || Arc::new(Symbols::new(self.roles.clone(), self.quant_table.clone()));
        Arc::clone(self.symbols.get_or_init(make))
    }

    /// Whether `f` is a `unique` domain function.
    pub fn is_unique(&self, f: FuncId) -> bool {
        self.unique_fns.contains(&f)
    }

    /// Every `unique` domain function, in id order (so anything built from
    /// them, like a Z3 enumeration's constructors, comes out the same each run).
    pub fn unique_fns(&self) -> Vec<FuncId> {
        let mut fns: Vec<FuncId> = self.unique_fns.iter().copied().collect();
        fns.sort();
        fns
    }

    /// Display name for a minted id (`None` if `f` is not allocator-minted).
    pub fn name(&self, f: FuncId) -> Option<&str> {
        self.names.get(&f).map(String::as_str)
    }

    /// Mint the **concept** of ADT head `head`, displayed as `label`: every
    /// constructor, tester and projection of `adt`, with its [`Role`]. One concept
    /// covers every instantiation; the ground type args are carried by the
    /// application.
    fn mint_adt(&mut self, head: MemberId, label: &str, adt: &crate::vmir::Adt, program: &Program) {
        let (mut ctors, mut testers, mut projections) = (Vec::new(), Vec::new(), Vec::new());
        for (variant, v) in adt.variants.iter().enumerate() {
            // `Adt::Ctor` for a named constructor, `Adt::#i` for an anonymous one
            // (a snapshot's sole constructor).
            let cons_label = match &v.name {
                Some(name) => format!("{label}::{}", program.interner.resolve(name)),
                None => format!("{label}::#{variant}"),
            };
            let is_id = self.mint(
                format!("{cons_label}?"),
                FuncKind::IsVariant { head, variant },
            );
            self.adt_is.insert((head, variant), is_id);
            testers.push(is_id);

            let cons_id = self.mint(cons_label.clone(), FuncKind::Cons { head, variant });
            self.cons.insert((head, variant), cons_id);
            ctors.push(cons_id);

            let accessors = (0..v.field_types.len()).map(|field| {
                let kind = FuncKind::Proj {
                    head,
                    variant,
                    field,
                };
                let proj_id = self.mint(format!("{cons_label}.{field}"), kind);
                self.proj.insert((head, variant, field), proj_id);
                proj_id
            });
            projections.push(accessors.collect());
        }
        add_roles(&mut self.roles, head, &ctors.into(), &testers, &projections);
    }

    fn mint(&mut self, name: String, kind: FuncKind) -> FuncId {
        let id = FuncId(self.next);
        self.next += 1;
        self.names.insert(id, name);
        self.kind.insert(id, kind);
        id
    }

    /// Looks up the function kind
    pub fn kind(&self, f_id: &FuncId) -> FuncKind {
        *self
            .kind
            .get(f_id)
            .unwrap_or_else(|| panic!("unknown FuncId {f_id:?}"))
    }
}

/// Derives the verifier `FuncId` for a plain, declaration-backed function.
pub fn func_id_for_member(member: MemberId) -> FuncId {
    FuncId(usize::from(member))
}

/// Record the roles of an ADT's functions, indexed by variant.
fn add_roles(
    roles: &mut HashMap<FuncId, Role>,
    adt: MemberId,
    ctors: &Arc<[FuncId]>,
    testers: &[FuncId],
    projections: &[Vec<FuncId>],
) {
    for ((&ctor, &tester), fields) in ctors.iter().zip(testers).zip(projections) {
        roles.insert(
            ctor,
            Role::Ctor {
                adt,
                projections: fields.as_slice().into(),
            },
        );
        roles.insert(
            tester,
            Role::Tester {
                adt,
                ctor,
                ctors: Arc::clone(ctors),
            },
        );
        roles.extend(fields.iter().map(|&f| (f, Role::Projection)));
    }
}
