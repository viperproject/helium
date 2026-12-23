//! `TranslationContext` — the read-only state every body-lowering helper
//! (`resource.rs`/`method.rs`/`pure_exp.rs`/`spatial.rs`) consumes. It **owns**
//! its maps (`name_map`, `contracts`, ...), built up progressively by the
//! coordinator (`mod.rs`) folding each `Translator::declare`'s `Meta` as
//! members are declared. A genuinely separate value from `Builder` (the write
//! side), not a borrowed view of it, which is what lets a `Translator::define`
//! take `&TranslationContext` and `&mut impl Definer` in one call without an
//! aliasing conflict.

use crate::config::{Config, TriggerConfig};
use crate::dhash::HashMap;

use lasso::{Rodeo, Spur};

use crate::viper::{Interner, typed};
use crate::vmir;

/// ADT shape metadata recorded in `declare`, consumed when lowering `AdtCons` /
/// `AdtProj` / `AdtIs` use sites.
#[derive(Default)]
pub(crate) struct AdtInfo {
    /// A constructor's `Spur` to `(owning ADT `Spur`, variant index)`.
    pub ctor_variant: HashMap<Spur, (Spur, usize)>,
    /// `(owning ADT, destructor)` `Spur`s to the `(adt id, variant, field)` it
    /// projects. Keyed by the ADT too: different ADTs may share a field name.
    pub dtor_sem: HashMap<(Spur, Spur), (vmir::MemberId, usize, usize)>,
}

/// A domain function's lowered signature, generic over only the domain
/// parameters it mentions (`Generic(0..ty_params)`, in order of first
/// occurrence). Recorded in `meta`; a call site matches it against the actual
/// argument / result types to recover the call's type arguments.
#[derive(Clone)]
pub(crate) struct DomainFnSig {
    pub params: Vec<vmir::Type>,
    pub ret: vmir::Type,
    pub ty_params: usize,
}

/// A member's contract ids (`#requires` / `#ensures`), absent when the member
/// omits that clause or its contract is used in place (`in_place`). For a
/// **method** both are Resource ids. For a **function** they are boolean Function
/// ids, except a heap-dependent function's `requires` (`heap_dep == true`), which
/// is a self-framed Resource id — the footprint whose snapshot the function takes
/// as its trailing parameter.
#[derive(Default)]
pub(crate) struct MethodContracts<'a> {
    pub requires: Option<vmir::MemberId>,
    pub ensures: Option<vmir::MemberId>,
    /// Set only for functions whose `requires` grants permission (`acc`):
    /// call sites pass a `Snap` of the `requires` resource as an extra argument.
    pub heap_dep: bool,
    /// Set for a function with an inhale-exhale pair `[A, B]` in either clause:
    /// `#requires` and `#ensures` then take a trailing `is_caller: Bool` (before
    /// an `#ensures`' snapshot), `true` at a call and `false` in the function's
    /// own body. See `sink::PairSide::Contract`. The function itself takes no
    /// flag: `f(x)` is one term for everyone.
    pub has_pair: bool,
    /// The method itself if its contract has a pair `[A, B]`. Such a contract is
    /// not a resource (`requires` and `ensures` are absent): each use inhales or
    /// exhales the assertion where it stands, as it does a loop invariant. The
    /// two sides are different assertions, and a `perm`, which Viper allows only
    /// in a pair, asks about everything the user holds, while a resource knows
    /// only its own permissions.
    pub in_place: Option<&'a typed::Method>,
    /// A method's result types, in declaration order: a call `x := m(..)`
    /// havocs its targets at these types. Empty for a function.
    pub rets: Vec<vmir::Type>,
}

/// Read-only mid-translation state, owned and progressively folded by the
/// coordinator. Every body-lowering helper takes `&TranslationContext` — none
/// of them touch `Builder`'s write side (`decls`/`vmir_interner`/`decl_names`)
/// directly.
pub(crate) struct TranslationContext<'a> {
    pub interner: &'a Interner,
    /// How quantifier triggers are lowered.
    pub(crate) triggers: &'a TriggerConfig,
    /// Whether an inhaled quantified permission says that it is taken to be injective
    /// (`prover.assume_injectivity_on_inhale`).
    pub(crate) assume_injectivity_on_inhale: bool,
    /// Viper `Spur` names to VMIR `MemberId`s.
    pub name_map: HashMap<Spur, vmir::MemberId>,
    /// A location's `Spur` (field **or** predicate name) to the complete
    /// `Type::Addr` its address function returns — group tag, value type, and
    /// permission bound (`1/1` for a field, unbounded for a predicate). Read by
    /// `resource::lower_resource_addr`, which is thereby the same lookup for
    /// both kinds of location.
    pub addr_types: HashMap<Spur, vmir::Type>,
    /// A **concrete** predicate's `Spur` to its `vmir::Resource` id. An abstract
    /// predicate has no entry: it lowers to a `Function` + `Domain` pair, so a
    /// miss here *is* the "cannot fold an abstract predicate" error, with no
    /// explicit abstractness test anywhere.
    pub pred_resources: HashMap<Spur, vmir::MemberId>,
    /// A method's `Spur` to its contract resource ids.
    pub contracts: HashMap<Spur, MethodContracts<'a>>,
    /// ADT constructor/destructor metadata.
    pub adt: AdtInfo,
    /// Location **group** tags (`Type::Addr.group`) — field/predicate names.
    /// A clone of `Builder`'s `groups` interner, taken once `declare`
    /// finishes (fields/predicates are the only ones that register groups,
    /// all during `declare`; nothing registers one afterwards).
    pub(crate) groups: Rodeo<Spur>,
    /// Type parameters in scope while lowering a domain axiom body (the owning
    /// domain's parameters, in declaration order); empty everywhere else.
    /// Set and cleared by `DomainTranslator::define`.
    pub(crate) decl_generics: Vec<Spur>,
    /// Each domain function's signature, by id. Viper functions and ADT
    /// constructors have no entry.
    pub(crate) domain_fn_sigs: HashMap<vmir::MemberId, DomainFnSig>,
}

impl<'a> TranslationContext<'a> {
    pub(crate) fn new(interner: &'a Interner, config: &'a Config) -> Self {
        Self {
            interner,
            triggers: &config.triggers,
            assume_injectivity_on_inhale: config.prover.assume_injectivity_on_inhale,
            name_map: HashMap::default(),
            addr_types: HashMap::default(),
            pred_resources: HashMap::default(),
            contracts: HashMap::default(),
            adt: AdtInfo::default(),
            groups: Rodeo::new(),
            decl_generics: Vec::new(),
            domain_fn_sigs: HashMap::default(),
        }
    }

    /// The `#requires` contract resource of method `m`, if it has one.
    pub(crate) fn method_requires(&self, m: Spur) -> Option<vmir::MemberId> {
        self.contracts.get(&m).and_then(|c| c.requires)
    }

    /// The `#ensures` contract resource of method `m`, if it has one.
    pub(crate) fn method_ensures(&self, m: Spur) -> Option<vmir::MemberId> {
        self.contracts.get(&m).and_then(|c| c.ensures)
    }

    /// Method `m` if its contract is used in place ([`MethodContracts::in_place`]).
    pub(crate) fn contract_in_place(&self, m: Spur) -> Option<&'a typed::Method> {
        self.contracts.get(&m).and_then(|c| c.in_place)
    }

    /// The `is_caller` argument of the contracts of function `m`, if they take one
    /// (see [`MethodContracts::has_pair`]).
    pub(crate) fn caller_flag(&self, m: Spur, is_caller: bool) -> Option<vmir::Val> {
        let has_pair = self.contracts.get(&m).is_some_and(|c| c.has_pair);
        has_pair.then_some(if is_caller { vmir::TRUE } else { vmir::FALSE })
    }

    /// Lower a type in the current body. Bodies are monomorphic except a domain
    /// axiom, whose owning domain's parameters are in `decl_generics`. For ADT
    /// and domain-function signatures call the free [`super::lower_type`] with
    /// the owning declaration's parameter list instead.
    pub(crate) fn lower_type(&self, ty: &typed::Type) -> vmir::Type {
        super::lower_type(&self.name_map, &self.decl_generics, ty)
    }

    /// The interned group tag for a field/predicate name (registered in the
    /// declare phase).
    pub fn group_tag(&self, name: Spur) -> Spur {
        let s = self.interner.resolve(&name);
        self.groups
            .get(s)
            .unwrap_or_else(|| panic!("group tag `{s}` not registered"))
    }
}
