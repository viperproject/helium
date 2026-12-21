use crate::vmir::display::VmirDisplay;
use crate::vmir::{MemberId, QuantChunks, ResourceCall, Type, Val};
use std::fmt::{self, Display, Formatter};

/// Heap-typed value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HeapVal {
    Empty,
    Temp(usize),
}

/// A permission value: the `p` namespace, VMIR's third kind of operand beside
/// values (`e`) and heaps (`h`).
///
/// A `wildcard` is a symbolic positive-but-unspecified share; it is legal
/// **only** here (never as a first-class [`Val`]), matching Viper. Keeping
/// permissions in their own namespace is what makes "a permission never lands in
/// the e-graph" a property of the *types* rather than of a check.
///
/// Leaves are inline. A plain `acc(x.f, write)` carries its amount here and emits
/// no instruction, so the overwhelmingly common concrete permission costs
/// nothing; only *composition* needs a name, and that is [`PermInst`]. A `Temp`
/// names an earlier `PermInst` in the same block — permissions never cross a
/// block boundary, because a permission has no join (heaps own those).
///
/// Generic over the **amount** operand `A`, with two instantiations:
///
/// - `PermVal<Val>` (the default) — the IR, where an amount is a body temp.
/// - `PermVal<BodyRecipe>` — recipe space (`verify::cert::PermRecipe`), where
///   each amount is a standalone sliced recipe.
///
/// The point of the parameter is that [`PermInst::try_map`] is then **one**
/// function serving both spaces.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PermVal<A = Val> {
    /// A concrete permission amount (`1/1`, `1/2`, a symbolic real, …). This is
    /// the only variant a non-wildcard, unbranched program ever produces, and it
    /// lowers to exactly the same e-graph term as a bare amount always did.
    Amount(A),
    /// Viper's `wildcard`: a positive-but-unspecified share, **picked when the
    /// permission is evaluated** rather than named here. Deliberately carries no
    /// operand — that is what keeps it out of value space.
    Wildcard,
    /// An earlier [`PermInst`] in this block.
    Temp(usize),
}

/// A permission-producing instruction — the definition of a `p` temp.
///
/// Only *conditional composition* needs one: `Ite` carries both
/// `Sink::gate_perm`'s branch gating and the `p > 0 ? wildcard : 0` lowering of
/// function-context permissions (so a dead branch reduces to `0`). Nesting is a
/// chain of `p` temps rather than a boxed expression, so a permission reads like
/// every other VMIR operand.
///
/// Deliberately **not** a [`PureInst`](crate::vmir::PureInst): its result is a
/// `PermVal`, not a `Val`, so nothing can route a permission into a pure term.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PermInst<A = Val> {
    /// `cond ? then : else` over permissions. `cond` is a boolean operand of the
    /// *value* space; the arms are permissions.
    Ite(A, PermVal<A>, PermVal<A>),
}

impl<A> PermVal<A> {
    /// Whether this value is *itself* a `wildcard`. A `Temp` cannot answer on its
    /// own — ask the evaluated `ChunkPerm`'s provenance (`ChunkPerm::has_wild`)
    /// or, statically, scan the defining instructions.
    pub fn is_wildcard(&self) -> bool {
        matches!(self, PermVal::Wildcard)
    }

    /// Rebuild with the amount operand mapped through `f`.
    pub fn try_map<B, E>(&self, f: &mut impl FnMut(&A) -> Result<B, E>) -> Result<PermVal<B>, E> {
        Ok(match self {
            PermVal::Amount(a) => PermVal::Amount(f(a)?),
            PermVal::Wildcard => PermVal::Wildcard,
            PermVal::Temp(i) => PermVal::Temp(*i),
        })
    }
}

impl<A> PermInst<A> {
    /// Whether either arm is a bare `wildcard`.
    pub fn has_wildcard_arm(&self) -> bool {
        match self {
            PermInst::Ite(_, t, e) => t.is_wildcard() || e.is_wildcard(),
        }
    }

    /// Rebuild with every operand (the condition included) mapped through `f`,
    /// preserving the shape. The `Val`-operand form a certificate walk
    /// accumulates becomes a `BodyRecipe`-operand one this way, one `slice` per
    /// operand.
    pub fn try_map<B, E>(&self, f: &mut impl FnMut(&A) -> Result<B, E>) -> Result<PermInst<B>, E> {
        Ok(match self {
            PermInst::Ite(c, t, e) => PermInst::Ite(f(c)?, t.try_map(f)?, e.try_map(f)?),
        })
    }
}

impl PermVal<Val> {
    /// The zero permission (`none`).
    pub fn none() -> Self {
        PermVal::Amount(crate::vmir::none())
    }
    /// The full permission (`write`, `1/1`).
    pub fn write() -> Self {
        PermVal::Amount(crate::vmir::write())
    }
}

impl Display for PermVal<Val> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            PermVal::Amount(v) => write!(f, "{v}"),
            PermVal::Wildcard => write!(f, "wildcard"),
            PermVal::Temp(i) => write!(f, "p{i}"),
        }
    }
}

impl Display for VmirDisplay<'_, &PermInst> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.item {
            PermInst::Ite(c, t, e) => write!(f, "{c} ? {t} : {e}"),
        }
    }
}

/// Exhale binders determine whether the operation consumes the footprint.
/// Dropping an unused heap binder would turn a consume into a frame check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExhaleOutputs {
    /// Consume a two-state resource.
    Heap,
    /// Consume a self-framed resource and capture the values taken.
    HeapAndSnapshot,
    /// Check a function's footprint and capture its values, preserving the heap.
    Snapshot,
}

/// Every heap instruction produces a heap temporary except a frame check.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum HeapInst {
    /// `h := base + <loc> @ <perm> with <bind>`. Adds the single location
    /// chunk at `loc` with permission `perm` to `base`. Pure heap accounting —
    /// no boolean is assumed or asserted (cf. `Inhale`/`Exhale`).
    ///
    /// `bind` says where the chunk's **value** comes from. It is always written
    /// and never defaulted: producing a value is the operation with soundness
    /// consequences, so the dangerous case (`Fresh`) must not be the one a
    /// reader skips.
    Add {
        base: HeapVal,
        loc: Val,
        perm: PermVal,
        bind: Bind,
    },
    /// `h := base - <loc> @ <perm>`. Subtracts the single location chunk at
    /// `loc` with permission `perm` from `base`. Pure heap accounting — no
    /// boolean is assumed or asserted (cf. `Inhale`/`Exhale`).
    Sub {
        base: HeapVal,
        loc: Val,
        perm: PermVal,
        /// Whether the removed value is **requested**. A `Sub` always discovers
        /// what the location held -- it is the one instruction that learns
        /// something the caller did not know -- but only the desugared `unfold`
        /// wants it, as `Option<T>` (`None` iff nothing was removed). Elsewhere
        /// the binder is `_` and no `Val` is pushed, so temp numbering is
        /// unchanged. See also [`ExhaleOutputs`].
        yields_value: bool,
    },

    AddForall {
        base: HeapVal,
        q: Box<QuantChunks>,
        bind: Bind,
    },
    SubForall {
        base: HeapVal,
        q: Box<QuantChunks>,
    },

    /// Add the scaled footprint and assume its condition.
    /// The caller supplies the values through `bind`.
    Inhale {
        base: HeapVal,
        /// Where the produced footprint's values come from. `Fresh` havocs each
        /// slot (a call's post-state); `Bound(s)` recovers them from an in-scope
        /// snapshot as `unwrap(proj_i(s))`, which is what makes a method's entry
        /// heap and the pre-state its `#ensures` reconstructs the *same* terms.
        bind: Bind,
        call: ResourceCall,
        perm: PermVal,
    },
    /// Check the scaled footprint and assert its condition.
    Exhale {
        outputs: ExhaleOutputs,
        base: HeapVal,
        call: ResourceCall,
        perm: PermVal,
    },
    /// Assign a value to a heap location in a given heap.
    /// SIDECOND: the location must have at least `write` permission.
    Assign(HeapVal, Assign),
    /// `h := heap_of R(args), snap` — widen a snapshot value back into a heap:
    /// `h := merge <cond> ? <then_h> : <els_h>` — the block-IR heap join: select
    /// between two predecessor exit heaps under a binary join condition. The
    /// *structural* per-chunk merge (`design/block-vmir/30`) that collapses the
    /// exit permission tower lives in its evaluation. **Not emitted yet** — the
    /// block lowering threads a single linear heap for now; this variant is
    /// declared so the type is stable ahead of the structural-join stage.
    Merge {
        cond: Val,
        then_h: HeapVal,
        els_h: HeapVal,
    },
    /// `h := union <a> <b>` — the **sum** of two heaps held simultaneously, as
    /// opposed to [`HeapInst::Merge`], which *selects* between two alternative
    /// predecessor states. Permissions at a shared location add; values at a
    /// shared location are assumed equal (two chunks of one location cannot
    /// disagree).
    ///
    /// Emitted where a loop is left: the body holds the invariant's footprint and
    /// the head set the rest aside as the frame, so the state after the loop is
    /// their sum. Silicon does the same at a `Kind.Out` edge; our heaps are explicit
    /// values, so the frame is simply named.
    Union {
        a: HeapVal,
        b: HeapVal,
    },
    /// `h := label <base>` — `base` unchanged, named as the heap **of this
    /// block**: emitted at `label L`, so `old[L]` reads a temp defined where `L`
    /// is. A heap temp exists only where its defining block is reached (its
    /// region), and `label L`'s entry heap is usually a predecessor's temp,
    /// defined on a wider region. Read through that temp, `old[L]` would see the
    /// label heap as held on paths that never reached `L`.
    Label {
        base: HeapVal,
    },
}

impl HeapInst {
    /// Whether this instruction occupies a value temporary.
    pub fn yields_val(&self) -> bool {
        matches!(
            self,
            HeapInst::Sub {
                yields_value: true,
                ..
            }
        ) || self.snap_yield().is_some()
    }

    /// The base heap and resource call of a **frame-only** exhale: a
    /// heap-dependent function call's snapshot, the one heap step a quantifier
    /// body may hold.
    pub fn frame_exhale(&self) -> Option<(HeapVal, &ResourceCall)> {
        match self {
            HeapInst::Exhale {
                outputs: ExhaleOutputs::Snapshot,
                base,
                call,
                ..
            } => Some((*base, call)),
            _ => None,
        }
    }

    pub fn produces_heap(&self) -> bool {
        self.frame_exhale().is_none()
    }

    /// A yielding subtraction discovers the optional value at its address.
    /// A snapshot exhale returns the resource's snapshot directly.
    pub fn val_yield(&self, val_ty: impl Fn(&Val) -> Option<Type>) -> Option<Type> {
        match self {
            HeapInst::Sub {
                loc,
                yields_value: true,
                ..
            } => {
                let held = val_ty(loc)?.addr_value()?.clone();
                Some(Type::Option(Box::new(held)))
            }
            HeapInst::Sub { .. } => None,
            _ => self.snap_yield().map(Type::Snap),
        }
    }

    pub fn snap_yield(&self) -> Option<MemberId> {
        match self {
            HeapInst::Exhale {
                outputs: ExhaleOutputs::HeapAndSnapshot | ExhaleOutputs::Snapshot,
                call,
                ..
            } => Some(call.resource),
            _ => None,
        }
    }
}

/// Where a produced chunk's value comes from — the IR half of the verifier's
/// `ValueSource`. Deliberately *not* the same type: `ValueSource` names e-class
/// ids and recipe terms, which the IR does not have.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Bind {
    /// Havoc — surface `with fresh`. An unconstrained fresh value per slot.
    /// Legal only at an instruction in a **method** body: a resource body that
    /// minted a fresh observable value would not be deterministic.
    Fresh,
    /// Bound to an in-scope term — surface `with <val>`.
    Bound(Val),
    /// The **next** slot of the enclosing resource's own footprint — surface
    /// `with self`. Deliberately **unnumbered**: writing `self.2` would
    /// presuppose the slot layout, and the layout is *derived* from the body, so
    /// the body would reference its own derived structure. Unnumbered, the
    /// ordinal is a consequence of position and the circularity is gone.
    SelfSlot,
}

impl Display for Bind {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Bind::Fresh => write!(f, "fresh"),
            Bind::Bound(v) => write!(f, "{v}"),
            Bind::SelfSlot => write!(f, "self"),
        }
    }
}

/// Assign a value to a heap location.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Assign {
    pub loc: Val,
    pub val: Val,
}

// ======================
// DISPLAY INFRASTRUCTURE
// ======================

impl Display for HeapVal {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            HeapVal::Empty => write!(f, "empty"),
            HeapVal::Temp(i) => write!(f, "h{i}"),
        }
    }
}

impl<'a> Display for VmirDisplay<'a, &'a HeapInst> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        // Render `name(arg, ...)` for a resource call.
        let call_head = |f: &mut Formatter<'_>, call: &ResourceCall| -> fmt::Result {
            write!(f, "{}(", self.member(call.resource))?;
            for (i, arg) in call.args.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{arg}")?;
            }
            write!(f, ")")
        };
        // Render `base <kw> call perm` for a resource inhale/exhale.
        let resource_combine = |f: &mut Formatter<'_>,
                                base: &HeapVal,
                                kw: &str,
                                call: &ResourceCall,
                                perm: &PermVal| {
            write!(f, "{base} {kw} ")?;
            call_head(f, call)?;
            write!(f, " @ {perm}")
        };
        match self.item {
            HeapInst::Add {
                base,
                loc,
                perm,
                bind,
            } => write!(f, "{base} + {loc} @ {perm} with {bind}"),
            HeapInst::AddForall { q, bind, base } => {
                write!(f, "{base} + {} with {bind}", self.with(&**q))
            }
            HeapInst::Sub {
                base, loc, perm, ..
            } => write!(f, "{base} - {loc} @ {perm}"),
            HeapInst::Inhale {
                base,
                bind,
                call,
                perm,
            } => {
                resource_combine(f, base, "inhale", call, perm)?;
                write!(f, " with {bind}")
            }
            HeapInst::Exhale {
                base, call, perm, ..
            } => resource_combine(f, base, "exhale", call, perm),
            HeapInst::Assign(base, Assign { loc, val }) => {
                write!(f, "{base} assign {loc} {val}")
            }
            HeapInst::Merge {
                cond,
                then_h,
                els_h,
            } => write!(f, "merge {cond} ? {then_h} : {els_h}"),
            HeapInst::Union { a, b } => write!(f, "union {a} {b}"),
            HeapInst::Label { base } => write!(f, "label {base}"),

            HeapInst::SubForall { base, q } => write!(f, "{base} - {}", self.with(&**q)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vmir::{Bound, PermVal};
    use lasso::Rodeo;

    fn addr_ty(value: Type) -> Type {
        let mut groups: Rodeo<lasso::Spur> = Rodeo::new();
        Type::Addr {
            group: groups.get_or_intern("f"),
            value: Box::new(value),
            bound: Bound::Bounded(num::BigRational::from(num::BigInt::from(1))),
        }
    }

    /// `Sub` yields `Option<T>` for the *held value* type of its location — the
    /// one place presence is discovered rather than supplied.
    #[test]
    fn sub_yields_option_of_the_held_value_type() {
        let inst = HeapInst::Sub {
            base: HeapVal::Empty,
            loc: Val::Temp(0),
            perm: PermVal::write(),
            yields_value: true,
        };
        let got = inst.val_yield(|_| Some(addr_ty(Type::Int)));
        assert_eq!(got, Some(Type::Option(Box::new(Type::Int))));
    }

    /// A predicate location yields `Option<Snap(P)>`, which is what makes the
    /// desugared `unfold` able to hand the snapshot to its paired `inhale`.
    #[test]
    fn sub_on_a_predicate_location_yields_option_of_its_snapshot() {
        let pred = MemberId(7);
        let inst = HeapInst::Sub {
            base: HeapVal::Empty,
            loc: Val::Temp(0),
            perm: PermVal::write(),
            yields_value: true,
        };
        let got = inst.val_yield(|_| Some(addr_ty(Type::Snap(pred))));
        assert_eq!(got, Some(Type::Option(Box::new(Type::Snap(pred)))));
    }

    /// `Add` supplies its value through `bind`, so it discovers nothing and
    /// yields nothing.
    #[test]
    fn add_yields_nothing() {
        let inst = HeapInst::Add {
            base: HeapVal::Empty,
            loc: Val::Temp(0),
            perm: PermVal::write(),
            bind: Bind::Fresh,
        };
        assert_eq!(inst.val_yield(|_| Some(addr_ty(Type::Int))), None);
    }

    /// A bind renders as `with <source>`, and the `Fresh` case is never silent.
    #[test]
    fn bind_display_is_explicit() {
        assert_eq!(Bind::Fresh.to_string(), "fresh");
        assert_eq!(Bind::SelfSlot.to_string(), "self");
        assert_eq!(Bind::Bound(Val::Temp(4)).to_string(), "e4");
    }
}
