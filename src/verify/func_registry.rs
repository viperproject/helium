//! Verifier-side ADT id allocator.
//!
//! ADT operations (`PureInst::{AdtCons,AdtProj,AdtIs}` and predicate snapshots)
//! are interpreted as `Symbolic::FuncApp`s over **verifier-minted** function ids,
//! distinct from any VMIR declaration id — so no synthetic tester/`@dtor`/
//! constructor declarations exist. Ids are allocated per **concept**
//! `(adt-head)`; minting one mints its whole concept (every constructor, tester
//! and projection) and appends its reduction rules.
//!
//! The e-graph is **polymorphic**, not monomorphized: a generic op gets **one** id
//! per concept, and its ground type arguments ride in the `FuncApp` operator
//! identity (the discriminant, `Symbolic::FuncApp(FuncId, Box<[Type]>, _)`), not as
//! children. Distinctness across instantiations (`Box[Int]` vs `Box[Bool]`) comes
//! from the differing discriminant, so the reductions are instantiation-agnostic.
//!
//! The allocator is owned by `verify::verify` and threaded `&mut` through each
//! (sequential) verification unit, so a concept gets the **same** id wherever it
//! appears — required for a resource certificate's grafted nodes to
//! congruence-match the caller.

use crate::dhash::{HashMap, HashSet};
use std::sync::Arc;

use crate::verify::analysis::ConstFold;
use crate::verify::heap::LocationKind;
use crate::verify::lang::{FuncId, Symbolic};
use crate::verify::rewrite::{accessor_rule, is_rule, proj_rule, variant_narrow_rule};
use crate::vmir::{Declaration, MemberId, Program, Type};

type Rule = egg::Rewrite<Symbolic, ConstFold>;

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
    PreToken(MemberId),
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
/// of map `m`, `store(m, a, v)` is `m` with `a` set to `v`, and
/// `join(c, m1, m2)` is `m1` where `c` holds and `m2` elsewhere (a branch join).
#[derive(Debug, Clone, Copy)]
pub struct ValueFunction {
    pub lookup: FuncId,
    pub store: FuncId,
    pub join: FuncId,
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
    Opaque,
}

impl FuncPreToken {
    /// Whether a function declaration gets no pre-token at all (see
    /// [`FuncPreToken::Opaque`]).
    fn is_opaque(f: &crate::vmir::Function) -> bool {
        f.requires.is_none() && f.ensures.is_none() && f.body.is_none()
    }
}

/// Allocates and names the verifier ids for polymorphic ADT constructors /
/// testers / projections, and accumulates their reduction rules.
pub struct FuncRegistry {
    /// Next func id to mint (starts past every real declaration id, so a minted
    /// id never collides with a plain function reusing its declaration index).
    next: usize,

    /// Returns the kind of function.
    kind: HashMap<FuncId, FuncKind>,

    /// Keyed by **concept**, not by type instantiation: one id per `(head,
    /// variant)` / `(head, variant, field)`. The e-graph is polymorphic —
    /// the ground type args ride in the `FuncApp` discriminant, so a single id
    /// serves every instantiation (distinctness comes from the differing
    /// discriminant, not from per-instance ids or type e-classes).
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
    /// except an opaque one ([`FuncPreToken::Opaque`], entered up front by
    /// [`FuncRegistry::new`]): it is the `forall`-style presence trigger that
    /// gates the definitional body-unfold (`rewrite::function_rule`), and its
    /// *truth*, released at the call under that call's pc, is what lets the
    /// function's facts fire. The one and only precondition token.
    fn_pre_token: HashMap<MemberId, FuncPreToken>,
    /// The value-map functions of each location kind a quantified permission
    /// uses, minted on first use (see [`Self::value_map`]).
    fn_value_map: HashMap<LocationKind, ValueFunction>,
    /// Display names for minted ids (which are outside the interner).
    names: HashMap<FuncId, String>,
    rules: Vec<Rule>,
    /// Per ADT *head* (an `Adt` decl id, or a predicate's own Resource id for its
    /// snapshot ADT — see `Type::Snap`), its per-variant field counts — the shape
    /// needed to mint an instance.
    shapes: HashMap<MemberId, Vec<usize>>,
    /// Base display name per ADT head.
    head_names: HashMap<MemberId, String>,
    /// Per ADT head, the source constructor name of each variant (`None` for a
    /// synthetic variant — e.g. a snapshot's sole constructor). Drives minted-id
    /// names: `Adt::Ctor` when named, `Adt#i` when anonymous.
    variant_names: HashMap<MemberId, Vec<Option<String>>>,
    /// Every minted constructor id, mapped to the ADT head it belongs to. Read by
    /// the `ConstFold` analysis to decide constructor distinctness (two different
    /// constructors of one head, at one instantiation, sharing an e-class ⇒ that
    /// class is contradictory). It must be complete before any e-graph exists,
    /// which is why [`FuncRegistry::new`] mints every head eagerly rather than on
    /// first use.
    ctor_head: HashMap<FuncId, MemberId>,
    /// The ids of every `unique` domain function (`vmir::Function::unique`). Read
    /// by the `ConstFold` analysis to decide unique-constant distinctness (two
    /// different unique constants, or one at two instantiations, sharing an
    /// e-class ⇒ that class is contradictory). Declaration-backed, so complete
    /// from [`FuncRegistry::new`] on.
    unique_fns: HashSet<FuncId>,
    /// The `forall`s **reached so far**, compiled on demand (see
    /// [`crate::verify::quant::intern_forall`]). It lives here because interning a
    /// recipe needs the `FuncId` minting this registry owns. Shared with the single
    /// instantiation rule, which only reads: a recipe is added on the eval walk,
    /// never from inside a rule, and egg sees the resulting e-node on the next
    /// iteration either way.
    quant_table: std::sync::Arc<std::sync::RwLock<crate::verify::quant::RecipeTable>>,
    /// The signature of each skolem function, by its [`FuncKind::Skolem`] index.
    skolems: Vec<SkolemSig>,
    /// Each collection kind's axiom skolem functions, minted with its
    /// recipes, by `CollKind` (`CollKind::ALL` order).
    coll_skolems: [Option<crate::verify::builtin_axioms::Skolems>; 4],
    /// How a snapshot names each quantified footprint slot of a resource,
    /// keyed `(resource, slot)`, decided the first time the slot is framed
    /// (see `heap::restrict`). Here, not per unit: a certificate built in one
    /// unit and a call in another must name the slot with the same function.
    restrictions: HashMap<(MemberId, usize), Restriction>,
    /// The program's axioms, assumed and saturated once, that every unit's
    /// e-graph starts from (`declaration::assume_axioms`). Built by the first
    /// unit; here because the registry is the one piece of state per program
    /// that every unit is handed.
    pub(crate) axiom_base: Option<crate::verify::context::AxiomBase>,
}

/// How a snapshot names a quantified footprint slot's values (see
/// `heap::restrict`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Restriction {
    /// By the map that framed it.
    Bare,
    /// By `func(cs, m)`, the map `m` on the slot's footprint at the captures
    /// `cs` only, which the closed quantifier `def` defines.
    Map {
        func: FuncId,
        def: crate::verify::lang::RecipeId,
    },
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
    /// Build an allocator for `program`: records the shape of every ADT head
    /// (ADT declarations and predicate snapshots, keyed by the predicate's own
    /// Resource id) so instances can be minted on demand. Mints nothing yet.
    pub fn new(program: &Program) -> Self {
        let mut shapes = HashMap::default();
        let mut head_names = HashMap::default();
        let mut variant_names: HashMap<MemberId, Vec<Option<String>>> = HashMap::default();
        let vname = |adt: &crate::vmir::Adt| -> Vec<Option<String>> {
            adt.variants
                .iter()
                .map(|v| v.name.map(|n| program.interner.resolve(&n).to_string()))
                .collect()
        };

        for (id, decl) in program.decls.iter_enumerated() {
            if let Declaration::Adt(adt) = decl {
                shapes.insert(
                    id,
                    adt.variants.iter().map(|v| v.field_types.len()).collect(),
                );
                head_names.insert(id, program.name(id).to_string());
                variant_names.insert(id, vname(adt));
            }
        }
        for (id, decl) in program.decls.iter_enumerated() {
            if let Declaration::Resource(r) = decl
                && let Some(adt) = r.derive_snapshot()
            {
                shapes.insert(
                    id,
                    adt.variants.iter().map(|v| v.field_types.len()).collect(),
                );
                head_names.insert(id, format!("{}@snap", program.name(id)));
                variant_names.insert(id, vname(&adt));
            }
        }

        let mut registry = FuncRegistry {
            next: program.decls.len(),
            shapes,
            head_names,
            variant_names,
            ..Self::empty()
        };
        // Declaration-backed ids are never minted: `func_id_for_member` reuses the
        // member index. Every `Function` (plain, domain, contract) and every
        // `Resource` (its field/predicate location function) can be applied, so
        // each gets its `Decl` kind here.
        for (id, decl) in program.decls.iter_enumerated() {
            if let Declaration::Function(_) | Declaration::Resource(_) = decl {
                registry
                    .kind
                    .insert(func_id_for_member(id), FuncKind::Decl(id));
            }
            if let Declaration::Function(f) = decl
                && f.unique
            {
                assert!(
                    f.params.is_empty() && f.body.is_none(),
                    "unique function `{}` must be a nullary abstract constant",
                    program.name(id)
                );
                registry.unique_fns.insert(func_id_for_member(id));
            }
            // The opaque functions are recorded explicitly now; every other
            // function's `f%pre` is minted lazily by `fn_pre_token`, so the ids
            // of the tokens actually used keep their first-use order.
            if let Declaration::Function(f) = decl
                && FuncPreToken::is_opaque(f)
            {
                registry.fn_pre_token.insert(id, FuncPreToken::Opaque);
            }
        }
        // Mint every head up front. Lazily minting on first use would leave
        // `ctor_head` incomplete for any `ConstFold` built before that use, and
        // the analysis is handed an immutable snapshot of the table.
        let heads: Vec<MemberId> = registry.shapes.keys().copied().collect();
        for head in heads {
            registry.ensure(head);
        }
        registry
    }

    /// The program's compiled `forall`s, filled in **as bodies are walked** —
    /// a recipe exists only once the quantifier that needs it has been reached.
    /// Cheap to clone (`Arc`); the single instantiation rule holds the same handle
    /// and only ever reads through it.
    pub(crate) fn quant_table(
        &self,
    ) -> &std::sync::Arc<std::sync::RwLock<crate::verify::quant::RecipeTable>> {
        &self.quant_table
    }

    /// An allocator with no ADT heads: only the builtin `Option` ids, names and
    /// rules. The base [`FuncRegistry::new`] builds on; also used directly by
    /// tests / programs without ADTs.
    pub fn empty() -> Self {
        let mut names = HashMap::default();
        names.insert(BUILTIN_OPTION_SOME, "Option::Some".to_string());
        names.insert(BUILTIN_OPTION_NONE, "Option::None".to_string());
        names.insert(BUILTIN_OPTION_VALUE, "Option::Some.0".to_string());
        names.insert(BUILTIN_OPTION_IS_SOME, "Option::Some?".to_string());
        names.insert(BUILTIN_OPTION_IS_NONE, "Option::None?".to_string());

        let rules = vec![
            proj_rule(BUILTIN_OPTION_VALUE, BUILTIN_OPTION_SOME, 0),
            accessor_rule(BUILTIN_OPTION_SOME, Box::new([BUILTIN_OPTION_VALUE])),
            variant_narrow_rule(
                BUILTIN_OPTION_HEAD,
                Arc::from([BUILTIN_OPTION_SOME, BUILTIN_OPTION_NONE]),
                Arc::from([BUILTIN_OPTION_IS_SOME, BUILTIN_OPTION_IS_NONE]),
            ),
            is_rule(BUILTIN_OPTION_IS_SOME, BUILTIN_OPTION_SOME, false),
            is_rule(BUILTIN_OPTION_IS_NONE, BUILTIN_OPTION_NONE, false),
        ];
        let mut ctor_head = HashMap::default();
        ctor_head.insert(BUILTIN_OPTION_SOME, BUILTIN_OPTION_HEAD);
        ctor_head.insert(BUILTIN_OPTION_NONE, BUILTIN_OPTION_HEAD);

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
            fn_value_map: Default::default(),
            names,
            rules,
            shapes: HashMap::default(),
            head_names: HashMap::default(),
            variant_names: HashMap::default(),
            ctor_head,
            unique_fns: HashSet::default(),
            quant_table: Default::default(),
            skolems: Vec::new(),
            coll_skolems: [None, None, None, None],
            restrictions: HashMap::default(),
            axiom_base: None,
        }
    }

    /// Constructor id for variant `variant` of `adt` (minting the concept on first
    /// use). Polymorphic — one id for every instantiation; the ground type args
    /// ride in the `FuncApp` discriminant, never key the id.
    pub fn cons(&mut self, adt: MemberId, variant: usize) -> FuncId {
        self.ensure(adt);
        self.cons[&(adt, variant)]
    }

    /// Field-`field` projection id of variant `variant` of `adt`.
    pub fn proj(&mut self, adt: MemberId, variant: usize, field: usize) -> FuncId {
        self.ensure(adt);
        self.proj[&(adt, variant, field)]
    }

    /// Tester id `Adt::Ctor?` of variant `variant` of `adt`: the `Bool`
    /// discriminator a VMIR `AdtIs` / `TrigHead::AdtIs` lowers to.
    pub fn adt_is(&mut self, adt: MemberId, variant: usize) -> FuncId {
        self.ensure(adt);
        self.adt_is[&(adt, variant)]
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
    /// lets [`crate::verify::rewrite::function_rule`] unfold `f(fargs)==body`.
    /// Identical for heap-free and heap-dep functions. A function with no
    /// precondition, no postcondition and no body is [`FuncPreToken::Opaque`]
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

    /// Mint the restriction function of a quantified footprint slot, over its
    /// captures and a map (see `heap::restrict`).
    pub(crate) fn qp_restrict(&mut self, params: Vec<Type>, ret: Type) -> FuncId {
        let name = format!("qp_restrict#{}", self.skolems.len());
        self.skolem(&name, SkolemSig { params, ret })
    }

    /// How snapshots name slot `slot` of `resource`, once decided.
    pub(crate) fn restriction(&self, resource: MemberId, slot: usize) -> Option<Restriction> {
        self.restrictions.get(&(resource, slot)).copied()
    }

    /// Decide how snapshots name slot `slot` of `resource`. Decided once.
    pub(crate) fn set_restriction(&mut self, resource: MemberId, slot: usize, r: Restriction) {
        let old = self.restrictions.insert((resource, slot), r);
        assert!(
            old.is_none(),
            "a footprint slot's restriction is decided once"
        );
    }

    /// The definitions of every restriction function minted so far.
    pub(crate) fn restriction_defs(&self) -> Vec<crate::verify::lang::RecipeId> {
        let mut defs: Vec<_> = self
            .restrictions
            .values()
            .filter_map(|r| match r {
                Restriction::Map { def, .. } => Some(*def),
                Restriction::Bare => None,
            })
            .collect();
        defs.sort();
        defs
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
    /// Skolems, so z3 and `skolem_ret_types` handle them as any other; their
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
            join: self.skolem(
                &format!("{name}.join"),
                SkolemSig {
                    params: vec![Type::Bool, map.clone(), map.clone()],
                    ret: map,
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
    ) -> Vec<crate::verify::lang::RecipeId> {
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

    /// Every skolem function with its return type, when that is ground.
    pub(crate) fn skolem_ret_types(&self) -> Vec<(FuncId, Type)> {
        self.kind
            .iter()
            .filter_map(|(id, k)| match k {
                FuncKind::Skolem(i)
                    if {
                        let mut g = crate::dhash::HashSet::default();
                        self.skolems[*i].ret.collect_generics(&mut g);
                        g.is_empty()
                    } =>
                {
                    Some((*id, self.skolems[*i].ret.clone()))
                }
                _ => None,
            })
            .collect()
    }

    /// The recipes of the built-in axioms of the collection `kind`
    /// (`verify::builtin_axioms`), compiled into the recipe table on the first
    /// call, with the skolem functions their witnesses are terms of.
    pub(crate) fn coll_axioms(
        &mut self,
        kind: crate::vmir::CollKind,
        true_triggers: bool,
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
            .coll_axioms(kind, skolems, true_triggers)
    }

    // ---- Builtin `Option` resolution -------------------------------------
    // `Option[T]` is a builtin parametric type (`vmir::Type::Option`). These are
    // the dedicated way to request its monomorphic instance, rather than open-
    // coding `cons`/`proj`. (`Seq`/`Set`/`Map`/`Multiset` are `Type::Coll`,
    // axiomatized in `verify::builtin_axioms`.)

    /// `Option[elem]` as a vmir type (the builtin parametric `Type::Option`).
    pub fn option_type(&self, elem: Type) -> Type {
        Type::Option(Box::new(elem))
    }

    /// Constructor id of `Some` (variant 0) of `Option`.
    pub fn option_some(&mut self) -> FuncId {
        BUILTIN_OPTION_SOME
    }

    /// Constructor id of `None` (variant 1) of `Option`.
    pub fn option_none(&mut self) -> FuncId {
        BUILTIN_OPTION_NONE
    }

    /// Projection id recovering the `Some` payload of `Option`.
    pub fn option_value(&mut self) -> FuncId {
        BUILTIN_OPTION_VALUE
    }

    /// The reduction rules minted so far, to inject into a context's runner.
    /// An immutable snapshot of the constructor → ADT-head table, for the
    /// `ConstFold` analysis. Complete: `new` mints every head eagerly.
    pub fn ctor_table(&self) -> std::sync::Arc<HashMap<FuncId, MemberId>> {
        std::sync::Arc::new(self.ctor_head.clone())
    }

    /// An immutable snapshot of the `unique` function ids, for the `ConstFold`
    /// analysis. Complete: `new` records every declaration.
    pub fn unique_table(&self) -> std::sync::Arc<HashSet<FuncId>> {
        std::sync::Arc::new(self.unique_fns.clone())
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

    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// Display name for a minted id (`None` if `f` is not allocator-minted).
    pub fn name(&self, f: FuncId) -> Option<&str> {
        self.names.get(&f).map(String::as_str)
    }

    /// Mint the **concept** `adt` (every constructor, tester and projection,
    /// plus their reduction rules) if not already present. One concept covers
    /// every instantiation; the ground type args live in the `FuncApp`
    /// discriminant, so the reductions are instantiation-agnostic.
    ///
    /// Rules per head: `is` per variant (a tester folds to a literal from its
    /// argument's variant set; for a single-variant head it always holds),
    /// `accessor` per variant with fields (every constructor application gets
    /// its projection terms, which also gives injectivity), `proj` per field,
    /// and one `variant-narrow` that narrows a value's variant set from its
    /// decided testers.
    fn ensure(&mut self, adt: MemberId) {
        if self.adt_is.contains_key(&(adt, 0usize)) {
            return;
        }
        let counts = self
            .shapes
            .get(&adt)
            .unwrap_or_else(|| panic!("unknown ADT head {}", adt.0))
            .clone();
        let label = self.label(adt);

        let singleton = counts.len() == 1;
        for (variant, &fields) in counts.iter().enumerate() {
            // `Adt::Ctor` for a named constructor, `Adt::#i` for an anonymous one.
            let cons_label = match self.variant_name(adt, variant) {
                Some(name) => format!("{label}::{name}"),
                None => format!("{label}::#{variant}"),
            };
            let is_id = self.mint(
                format!("{cons_label}?"),
                FuncKind::IsVariant { head: adt, variant },
            );
            self.adt_is.insert((adt, variant), is_id);

            let cons_id = self.mint(cons_label.clone(), FuncKind::Cons { head: adt, variant });
            self.rules.push(is_rule(is_id, cons_id, singleton));
            self.cons.insert((adt, variant), cons_id);
            self.ctor_head.insert(cons_id, adt);

            let mut accessors = Vec::with_capacity(fields);
            for field in 0..fields {
                let proj_id = self.mint(
                    format!("{cons_label}.{field}"),
                    FuncKind::Proj {
                        head: adt,
                        variant,
                        field,
                    },
                );
                self.proj.insert((adt, variant, field), proj_id);
                self.rules.push(proj_rule(proj_id, cons_id, field));
                accessors.push(proj_id);
            }
            if fields > 0 {
                self.rules.push(accessor_rule(cons_id, accessors.into()));
            }
        }

        if !counts.is_empty() {
            let testers: Arc<[FuncId]> =
                (0..counts.len()).map(|v| self.adt_is[&(adt, v)]).collect();
            let ctors: Arc<[FuncId]> = (0..counts.len()).map(|v| self.cons[&(adt, v)]).collect();
            self.rules.push(variant_narrow_rule(adt, ctors, testers));
        }
    }

    /// The source constructor name of `adt`'s `variant`, if any.
    fn variant_name(&self, adt: MemberId, variant: usize) -> Option<&str> {
        self.variant_names
            .get(&adt)
            .and_then(|v| v.get(variant))
            .and_then(|n| n.as_deref())
    }

    fn mint(&mut self, name: String, kind: FuncKind) -> FuncId {
        let id = FuncId(self.next);
        self.next += 1;
        self.names.insert(id, name);
        self.kind.insert(id, kind);
        id
    }

    /// A readable label for the head `adt`, e.g. `Option` or `Box`. One id now
    /// serves every instantiation, so the label carries no type arguments.
    fn label(&self, adt: MemberId) -> String {
        self.head_names
            .get(&adt)
            .cloned()
            .unwrap_or_else(|| format!("d{}", adt.0))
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
