//! Where a prover query comes from, recorded for the SMT rung (`smt_rung::prove`).
//!
//! An origin has three parts, which together say why a goal had to be proven:
//!
//! - the **unit** being verified (method, function, resource);
//! - the **construct**: the [`Origin`] of the VMIR instruction being walked, which
//!   the translator stamps from the Viper statement or contract part it lowered;
//! - the **obligation**: what the caller of `prove_under_pc` is asking, passed
//!   at every call site ([`Obligation`]).
//!
//! The first two are ambient — the unit drivers and the instruction walk set
//! them here, in a thread-local like the stats sink — because the queries are
//! issued deep inside heap operations that never see the instruction. The third
//! is a parameter of `prove_under_pc`, so no call site can leave it out.
//!
//! Nothing here influences a verdict.

use std::cell::RefCell;

use crate::vmir::Origin;

/// The kind of unit being verified.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum UnitKind {
    Method,
    Function,
    Resource,
}

impl UnitKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            UnitKind::Method => "method",
            UnitKind::Function => "function",
            UnitKind::Resource => "resource",
        }
    }
}

/// What a `prove_under_pc` call asks. Named for the local question, not for the
/// construct that led to it — that is [`Origin`]'s job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Obligation {
    /// An `Assert` instruction's boolean.
    Assert,
    /// A `Refute` instruction's boolean (proven means the refute fails).
    Refute,
    /// The conditions of a consumed resource (a precondition, postcondition or predicate body)
    /// between two of its permissions, checked over the consumed values.
    ResourceBool,
    /// A pure expression's side condition: divisor, map key, sequence index.
    WellDefinedness,
    /// A heap instruction's permission amount is non-negative / positive.
    PermAmount,
    /// A held permission covers the amount demanded (`¬(held < needed)`).
    PermSufficient,
    /// A held permission is positive (framing a read, or a held chunk).
    PermPositive,
    /// A held permission is a full (write) share.
    PermWrite,
    /// The demanded amount is zero here, so nothing need be held.
    PermEmpty,
    /// A chunk holds a positive share before it is consumed from.
    PermHeld,
    /// Nothing is demanded where nothing is held (`¬guard`).
    GuardAbsent,
    /// A chunk's address equals the address looked up (aliasing).
    AliasEq,
    /// A path-condition literal holds under another path condition.
    PcLiteral,
    /// The path is dead (`false` is provable).
    DeadPath,
    /// A quantified-permission scale is exactly `1/1`.
    QpScale,
    /// A quantified permission is non-negative.
    QpNonNegative,
    /// A quantified permission's receiver is injective.
    QpInjective,
    /// Two heap value maps agree at a location (or at every location).
    ValueAgree,
    /// The `HELIUM_CHECK_AMOUNTS` self-check: a set amount equals its ground form.
    AmountCheck,
}

impl Obligation {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Obligation::Assert => "assert",
            Obligation::Refute => "refute",
            Obligation::ResourceBool => "resource_bool",
            Obligation::WellDefinedness => "well_definedness",
            Obligation::PermAmount => "perm_amount",
            Obligation::PermSufficient => "perm_sufficient",
            Obligation::PermPositive => "perm_positive",
            Obligation::PermWrite => "perm_write",
            Obligation::PermEmpty => "perm_empty",
            Obligation::PermHeld => "perm_held",
            Obligation::GuardAbsent => "guard_absent",
            Obligation::AliasEq => "alias_eq",
            Obligation::PcLiteral => "pc_literal",
            Obligation::DeadPath => "dead_path",
            Obligation::QpScale => "qp_scale",
            Obligation::QpNonNegative => "qp_non_negative",
            Obligation::QpInjective => "qp_injective",
            Obligation::ValueAgree => "value_agree",
            Obligation::AmountCheck => "amount_check",
        }
    }
}

/// The ambient part of an origin: where the verifier is. The unit kind and the
/// construct key the stats; the names and the instruction text are only for the
/// query log (`smt_rung::log`), and are rendered only while it is on.
#[derive(Clone, Debug)]
pub(crate) struct Site {
    pub(crate) unit: UnitKind,
    /// The unit's declaration name.
    pub(crate) unit_name: String,
    /// The method block phase being walked (`bb3 join`, `bb3 body`); `None`
    /// outside a method.
    pub(crate) block: Option<String>,
    /// The instruction being walked: its index in the walked list, and its
    /// text as `translate` prints it (only while the query log is on).
    pub(crate) inst: Option<(usize, Option<String>)>,
    pub(crate) construct: Origin,
}

thread_local! {
    /// Thread-local for the same reason the stats sink is: one verification
    /// runs on one thread, and parallel tests must not bleed into each other.
    static SITE: RefCell<Option<Site>> = const { RefCell::new(None) };
}

/// Restores the site it replaced when dropped, so an early `?` return out of a
/// unit leaves no stale unit behind.
pub(crate) struct UnitScope(Option<Site>);

impl Drop for UnitScope {
    fn drop(&mut self) {
        let prev = self.0.take();
        SITE.with(|s| *s.borrow_mut() = prev);
    }
}

/// Enter unit `name`: until the returned scope drops, queries are attributed to
/// it, at construct [`Origin::Body`] until the walk reaches an instruction.
#[must_use]
pub(crate) fn begin_unit(unit: UnitKind, name: &str) -> UnitScope {
    let prev = SITE.with(|s| {
        s.borrow_mut().replace(Site {
            unit,
            unit_name: name.to_string(),
            block: None,
            inst: None,
            construct: Origin::Body,
        })
    });
    UnitScope(prev)
}

/// The method walk entered a block phase. `label` is only rendered while the
/// query log is on.
pub(crate) fn at_block(label: impl FnOnce() -> String) {
    let label = crate::verify::smt_rung::log::enabled().then(label);
    with_site(|site| {
        site.block = label;
        site.inst = None;
        site.construct = Origin::Body;
    });
}

/// The walk reached instruction `idx`, lowered from `construct`. `text` is only
/// rendered while the query log is on.
pub(crate) fn at_inst(construct: Origin, idx: usize, text: impl FnOnce() -> String) {
    let text = crate::verify::smt_rung::log::enabled().then(text);
    with_site(|site| {
        site.construct = construct;
        site.inst = Some((idx, text));
    });
}

fn with_site(f: impl FnOnce(&mut Site)) {
    SITE.with(|s| {
        if let Some(site) = s.borrow_mut().as_mut() {
            f(site);
        }
    });
}

/// The current site, `None` outside any unit.
pub(crate) fn current() -> Option<Site> {
    SITE.with(|s| s.borrow().clone())
}

/// The full origin of a query asking `obligation` here, as stable names:
/// `(unit, construct, obligation)`. Outside any unit (unit tests that drive
/// `prove_under_pc` directly) the unit and construct are `"none"`.
pub(crate) fn key(obligation: Obligation) -> (&'static str, &'static str, &'static str) {
    let (unit, construct) = SITE.with(|s| match s.borrow().as_ref() {
        Some(site) => (site.unit.name(), site.construct.name()),
        None => ("none", "none"),
    });
    (unit, construct, obligation.name())
}
