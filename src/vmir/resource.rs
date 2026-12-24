use crate::vmir::display::VmirDisplay;
use crate::vmir::{
    Adt, AdtVariant, Bind, Bound, Function, HeapInst, HeapVal, Inst, InstKind, MemberId, Type, Val,
};
use lasso::Spur;
use std::fmt::{self, Display, Formatter};

/// A reusable unit of proof.
///
/// A resource computes a heap delta and assumes conditions, and it **always has
/// a body** — a bodyless Viper predicate is not a resource at all, but the
/// `function` + `domain` pair it implied (see `translate::decl::predicate`). Its
/// address function and snapshot type are not stored — they are mechanically
/// implied by the definition and derived on demand (the `@addr` function via
/// [`Resource::derive_location`]; the snapshot via [`Resource::derive_snapshot`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Resource {
    pub name: Spur,
    pub params: Vec<Type>,
    pub precond: Precond,
    pub amounts: Amounts,
    pub body: ResourceBody,
}

/// What the permission amounts in a body say about the heap of whoever inhales or
/// exhales the resource.
///
/// Both sides are held to it: the body's check concludes nothing from an amount that
/// is not the real one, and [`analyze`](crate::vmir::analyze) rejects a program that
/// uses an `Exact` resource at any other amount.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Amounts {
    /// The stated amounts are held. The resource is inhaled and exhaled only as a
    /// whole (at `write`, or not at all where a branch is not taken), and not in a body
    /// that is `PerShare` itself, where `write` is a whole of an unknown share
    /// ([`Program::amounts`](crate::vmir::Program::amounts)). It is no precondition of
    /// a function: a call does not take it, but only asks for each permission.
    Exact,
    /// The resource can be inhaled and exhaled at any share, so the amounts are per
    /// whole: in a half of it, `acc(x.f)` stands for a half of `x.f`. So the limit of
    /// a location says nothing in the body: `acc(x.f) && acc(y.f)` does not give
    /// `x != y`, since two halves can be at one location. Whoever uses the resource
    /// has the real amounts in its own heap, and the limit holds there.
    PerShare,
}

/// A resource's precondition mode.
///
/// - `SelfFramed`: one-state — the body reads only its own footprint. Predicates,
///   `#requires`, and function preconditions. Snapshottable / foldable.
/// - `Ctx(req, args)`: two-state — the body additionally reads the pre-state of
///   the precondition resource `req` applied to `args`, received as a trailing
///   snapshot parameter `s : Snap(req)` and widened back into a heap by the
///   body's entry `HeapInst::a bound inhale`. `#ensures`. Opaque-only; never
///   snapshotted or folded. (The payload is metadata — the entry bound `inhale`
///   carries the same information explicitly.)
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Precond {
    SelfFramed,
    Ctx(MemberId, Vec<Val>),
}

impl Resource {
    /// Whether the body reads only its own footprint (no ctx/pre-state heap).
    /// Only self-framed resources may be snapshotted / folded / unfolded.
    pub fn is_self_framed(&self) -> bool {
        matches!(self.precond, Precond::SelfFramed)
    }

    /// This resource's `@addr` **function**: `params -> &[group] Snap(id) @ *`.
    /// The address is a generic-`ADDR` application; all location metadata (group
    /// tag, snapshot value, unbounded permission) rides in the return type.
    /// Derived on demand — not emitted as a declaration. `group` is the predicate's
    /// interned group tag (`Program.groups`).
    pub fn derive_location(&self, id: MemberId, group: lasso::Spur) -> Function {
        Function {
            ty_params: 0.into(),
            name: self.name,
            params: self.params.clone().into(),
            ret: Type::addr(group, Type::Snap(id), Bound::Unbounded),
            body: None,
            requires: None,
            ensures: None,
            unique: false,
        }
    }

    /// Derive this resource's snapshot type: a single-constructor [`Adt`] over
    /// the footprint slots, each typed `Option[T]` (a slot is present-or-absent
    /// — `fold` packs `present ? Some(v) : None`).
    ///
    /// `None` for a non self-framed resource (two-state; no foldable snapshot)
    /// — that [`Precond::Ctx`] case is now the *only* reason this returns
    /// `None`. Not stored in the IR — the verifier mints the snapshot's
    /// constructor/projection ids from this.
    ///
    /// Only `with self` binds contribute slots. Track the value type of
    /// each address by temp index. Heap results (including the option from
    /// a scoped unfold) occupy a temp too, but never produce an address.
    pub fn derive_snapshot(&self) -> Option<Adt> {
        if !self.is_self_framed() {
            return None;
        }
        let mut addresses: Vec<_> = self.params.iter().map(Type::addr_value).collect();
        let mut field_types = Vec::new();
        for inst in &self.body.insts {
            match &inst.kind {
                InstKind::Pure(ty, _) => addresses.push(ty.addr_value()),
                InstKind::Heap(hi) if hi.yields_val() => addresses.push(None),
                InstKind::Heap(HeapInst::Add {
                    loc,
                    bind: Bind::SelfSlot,
                    ..
                }) => {
                    let Val::Temp(n) = loc else {
                        unreachable!("a footprint location cannot be a literal")
                    };
                    let value = addresses[*n].expect("a footprint location is an address");
                    field_types.push(Type::Option(Box::new(value.clone())));
                }
                InstKind::Heap(HeapInst::AddForall {
                    q,
                    bind: Bind::SelfSlot,
                    ..
                }) => field_types.push(Type::Option(Box::new(Type::ValueMap(Box::new(
                    q.loc_ty.clone(),
                ))))),
                _ => {}
            }
        }
        Some(Adt {
            name: self.name,
            ty_params: 0.into(),
            // A snapshot's single constructor is synthetic — no source name.
            variants: vec![AdtVariant {
                name: None,
                field_types,
            }],
        })
    }
}

/// The permissions and conditions of a resource, in the order of the assertion.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ResourceBody {
    /// An `assume` states a condition of the resource. An exhale of the resource proves it
    /// before it takes a permission behind it, and an inhale assumes it. The check of the
    /// resource does not take it as a fact, so whatever relies on it needs it as a path
    /// condition.
    pub insts: Vec<Inst>,
    /// The footprint.
    pub res: HeapVal,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ResourceCall {
    pub resource: MemberId,
    /// Call arguments. A two-state resource's pre-state snapshot is an ordinary
    /// trailing argument here (matching its trailing `Snap(req)` param).
    pub args: Vec<Val>,
}

// ======================
// DISPLAY INFRASTRUCTURE
// ======================

impl<'a> Display for VmirDisplay<'a, &'a Resource> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let name = self.interner.resolve(&self.item.name);
        write!(f, "resource {name}(")?;
        for (i, param) in self.item.params.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            // Params occupy `Val::Temp(0..n)`, so label them `e0`, `e1`, … to
            // match the temporaries the body refers to.
            write!(f, "e{i}: {}", self.with(param))?;
        }
        write!(f, ")")?;
        if self.item.amounts == Amounts::PerShare {
            write!(f, " per share")?;
        }

        // Body heaps always count from `h0` (a two-state resource's pre-state is
        // reconstructed by its explicit entry bound `inhale`, which is `h0`
        // itself — no reserved slot).
        let body = &self.item.body;
        writeln!(f, " {{")?;
        write!(
            f,
            "{}",
            self.with((self.item.params.len(), 0usize, 0usize, &body.insts[..]))
        )?;
        writeln!(f, "  result: {}", body.res)?;
        write!(f, "}}")
    }
}

impl<'a> Display for VmirDisplay<'a, &'a ResourceBody> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(f, "{{")?;
        write!(
            f,
            "{}",
            self.with((0usize, 0usize, 0usize, &self.item.insts[..]))
        )?;
        writeln!(f, "  result: {}", self.item.res)?;
        write!(f, "}}")
    }
}
