// The heap's internals: only `interface` is used from outside.
mod agree;
mod algebra;
pub(crate) use algebra::{comparison, prove_not_negative, prove_positive};
mod amount;
mod cond;
mod holder;
mod interface;
mod quantified_permissions;
mod restrict;
mod spread;
mod value;
mod view;

pub(crate) use amount::assume_definition;
pub(crate) use cond::lit_holds_under;
pub(crate) use interface::{
    Access, Captures, ConsumeMode, Framing, HeldRecipe, Loc, QpCheck, QuantSpec, ReadRecipe,
    SetCover, Value,
};
pub(crate) use quantified_permissions::{InverseAxioms, ReadResolver, resolve_reads};
pub(crate) use restrict::{
    CallSnap, Locations, SnapSlot, folded, name_by_reads, relate_call_snapshot, restricted,
    unfolded, within,
};
pub(crate) use spread::SpreadFns;

use crate::dhash::HashMap;
use crate::verify::egraph::Id;
use std::rc::Rc;

use lasso::Spur;

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::error::VerifyError;
use crate::verify::lang::Symbolic;
use crate::vmir::{Bound, Polarity, Type};
use cond::{Cube, Lit};
use holder::{Chunk, QuantChunk, SetBody};

/// What permissions are multiplied by: the amount that a resource is unfolded, inhaled
/// or exhaled at, or a quantified permission's own `wildcard`.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Scale {
    /// A fixed amount: `1/2`, a symbolic `p`.
    Amount(Id),
    /// A `wildcard`, evaluated to a fresh positive amount, or to `1/1` where only some
    /// positive share is asked for and nothing is taken. What it scales is a
    /// `wildcard`, whatever its own amount was.
    Wildcard(Id),
}

impl Scale {
    /// The amount's term (positive, for a `wildcard`).
    pub(crate) fn amount(self) -> Id {
        match self {
            Scale::Amount(id) | Scale::Wildcard(id) => id,
        }
    }

    pub(crate) fn is_wildcard(self) -> bool {
        matches!(self, Scale::Wildcard(_))
    }
}

/// A permission amount, as a term. What it is on which path is in its terms, and is read
/// off them ([`algebra`]'s `bound`). The condition under which its holder is held at all is
/// the holder's presence, kept apart and applied by [`holder::Holder::gate`]: a bare amount
/// is not a holder's permission.
#[derive(Debug, Clone, Copy)]
pub struct ChunkPerm {
    id: Id,
    /// Where this amount **came from** a `wildcard`: demanding it asks for some share there,
    /// not for this amount. The e-graph cannot answer that: congruence puts
    /// wildcard-bearing terms into a literal's class.
    wild: Option<Id>,
}

impl ChunkPerm {
    /// An amount with no `wildcard` in its provenance.
    pub(crate) fn leaf(id: Id) -> Self {
        ChunkPerm { id, wild: None }
    }

    /// A `wildcard`.
    pub(crate) fn wild_leaf(ctx: &mut VerifyContext<'_>, id: Id) -> Self {
        let wild = Some(expr!(ctx, true));
        ChunkPerm { id, wild }
    }

    pub(crate) fn zero(ctx: &mut VerifyContext<'_>) -> Self {
        Self::leaf(expr!(ctx, 0 / 1))
    }

    pub(crate) fn to_id(self) -> Id {
        self.id
    }

    /// `0 < self`, pushed into the choices that it is made of: `b ? 1/2 : none` is held
    /// where `b` holds, and that is the term `b`. A certificate and the snapshot of a call
    /// in a quantifier say it in the same way ([`crate::verify::quant::presence`]), so that
    /// a call is the same term everywhere.
    pub(crate) fn is_held(self, ctx: &mut VerifyContext<'_>) -> Id {
        algebra::is_held(ctx, self.id)
    }

    /// The condition under which this is a `wildcard`, if it is one at all.
    pub(crate) fn wild(self) -> Option<Id> {
        self.wild
    }

    pub(crate) fn scaled(self, ctx: &mut VerifyContext<'_>, scale: Scale) -> Self {
        let by = [scale.amount(), self.id];
        let id = ctx.add(Symbolic::Binary(crate::vmir::BinOp::MulR, by));
        let wild = match scale {
            Scale::Amount(_) => self.wild,
            Scale::Wildcard(_) => Some(self.is_held(ctx)),
        };
        ChunkPerm { id, wild }
    }

    /// `when ? perm : 0`.
    pub(crate) fn gate(ctx: &mut VerifyContext<'_>, when: &[Lit], perm: ChunkPerm) -> Self {
        when.iter().fold(perm, |perm, &(cond, polarity)| {
            let zero = Self::zero(ctx);
            match polarity {
                Polarity::Positive => Self::select(ctx, cond, perm, zero),
                Polarity::Negative => Self::select(ctx, cond, zero, perm),
            }
        })
    }

    /// `cond ? then : els`.
    pub fn select(ctx: &mut VerifyContext<'_>, cond: Id, then: ChunkPerm, els: ChunkPerm) -> Self {
        let id = ctx.add(Symbolic::Ite([cond, then.id, els.id]));
        let wild = (then.wild.is_some() || els.wild.is_some()).then(|| {
            let no = expr!(ctx, false);
            let [then, els] = [then, els].map(|arm| arm.wild.unwrap_or(no));
            ctx.add(Symbolic::Ite([cond, then, els]))
        });
        ChunkPerm { id, wild }
    }
}

/// The **kind** of a heap location: a field/predicate group, the held value
/// type, and the permission bound. This is exactly the content of a location's
/// `Type::Addr` — the chunks of one kind share a group in the heap. Sourced
/// straight from VMIR (the address's `Type::Addr`), never from e-graph inference.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LocationKind {
    pub group: Spur,
    pub value: Type,
    pub bound: Bound,
}

impl LocationKind {
    /// Extract the kind from an address type. `None` for a non-`Addr` type.
    pub fn from_addr_type(ty: &Type) -> Option<Self> {
        match ty {
            Type::Addr {
                group,
                value,
                bound,
            } => Some(Self {
                group: *group,
                value: (**value).clone(),
                bound: bound.clone(),
            }),
            _ => None,
        }
    }

    /// The address type of this kind: [`Self::from_addr_type`]'s inverse.
    pub(crate) fn addr_type(&self) -> Type {
        Type::Addr {
            group: self.group,
            value: Box::new(self.value.clone()),
            bound: self.bound.clone(),
        }
    }
}

/// When something was added to a heap or taken from it: each is newer than all that were
/// minted before it in the same unit. A copy keeps it, so equal stamps name one event. Only a
/// give, a take and a write are events. What is worked out from the entries of a heap, such as
/// one chunk for two, has the time of one of these: with a time of its own it would count as
/// newer than a permission that is just about to come in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Stamp(u32);

impl Stamp {
    pub(crate) fn now(ctx: &mut VerifyContext<'_>) -> Stamp {
        Stamp(ctx.fresh_heap_id())
    }
}

/// Since when all of an amount is held. What was taken later may have been a part of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Since(Stamp);

/// When a value came in. Where something is held at a location, it has the value that came in
/// last.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Valued(Stamp);

/// An exhale that no single chunk gave by itself, under the presence it counts under.
type Take = holder::Holder<Taking>;

#[derive(Debug, Clone)]
struct Taking {
    time: Stamp,
    what: Taken,
}

impl Taking {
    /// Whether this may have taken a part of an amount that is held `since` then.
    fn after(&self, since: Since) -> bool {
        self.time > since.0
    }
}

/// What an exhale took from a location kind.
#[derive(Debug, Clone)]
enum Taken {
    /// `perm` at the location `addr`.
    Single { addr: Id, perm: ChunkPerm },
    /// A quantified permission. If its amount is a `wildcard`, `before` is what was held
    /// then: at each location that is more than was taken.
    Set {
        body: Box<SetBody>,
        before: Option<Box<Heap>>,
    },
}

/// Everything a heap holds at one location kind: what was given, as single chunks and
/// quantified chunk sets, and what was taken.
///
/// **What is held at a location is the sum of what was given there less the sum of what was
/// taken** ([`view`]). Nobody asks from whom something was taken. Only a chunk that covers a
/// take at its own location is reduced by it instead, which is the same sum.
///
/// **The three lists are a possible history of the kind**: with each entry at its time, at
/// every moment and at every location no more was taken so far than was given. (Not always the
/// one that was: an amount that was taken in place, or a set that was dropped with the take
/// that emptied it, never was there.) The reading of values rests on this, so whoever changes
/// an entry has to keep it:
/// - A chunk gives in place only what it still has with all takes since it came counted
///   against it.
/// - A set is dropped with a take only if at each take since it came the others had enough.
/// - A chunk that stands for two is held since the earlier one, and has the value that the
///   location has now, which came in with the newest holder there.
/// - A write is a new value: the chunk that has the whole location gets the newest, or every
///   holder that may be there is told.
///
/// Each part is an `Rc<[..]>` so cloning a heap (frequent — one per instruction) shares
/// them; changing one copies just that slice (copy-on-write).
#[derive(Debug, Clone)]
struct Group {
    /// Identity is the chunk's `addr` e-class: at most one chunk per address.
    points: Rc<[Chunk]>,
    sets: Rc<[QuantChunk]>,
    takes: Rc<[Take]>,
}

impl Group {
    fn empty() -> Self {
        Group {
            points: Rc::from([]),
            sets: Rc::from([]),
            takes: Rc::from([]),
        }
    }

    fn is_empty(&self) -> bool {
        self.points.is_empty() && self.sets.is_empty() && self.takes.is_empty()
    }
}

/// Symbolic heap: holders partitioned by [`LocationKind`], one [`Group`] per
/// kind. The outer `im::HashMap` is structurally shared.
///
/// Every holder's reachability is its own presence cube (see
/// [`holder::Holder`]), relative to the heap's [`Heap::region`]: where the heap
/// exists. Every use goes through [`Heap::at`], which proves the use's path
/// condition establishes that region.
#[derive(Debug, Clone)]
pub struct Heap {
    /// Unseeded hasher: iteration order (and so the order join/consume code mints
    /// terms in) must be a function of the heap alone, not of the process.
    groups: im::HashMap<LocationKind, Group, rustc_hash::FxBuildHasher>,

    /// Where this heap exists: the cube of the block it was built in (empty in
    /// a body without blocks, and for the empty heap, which is the same
    /// everywhere), or the whole path condition of the `unfolding` that opened
    /// it. Every presence is relative to it: a holder is held on
    /// `region ∧ presence`. Derived heaps (a produce, a consume, a write)
    /// inherit it; the walk rehomes a heap to where it is used ([`Heap::at`])
    /// before building on it, so a result's region is that of the use.
    ///
    /// **The presence and the amount of a holder say on which paths of the region it is
    /// held.** What follows from them (`algebra::produce::with_room_for`) is stated for the
    /// whole region, and not under the path condition of the statement that brings the
    /// permission in. If that condition says more than the region, the amount has it, too
    /// (`Sink::gate_perm`), or the heap is used only there and has it in its region (the one
    /// inside of an `unfolding`). An amount that forgets it excludes permissions on paths on
    /// which it is not held, which is unsound.
    region: Cube,
}

impl Heap {
    /// The empty heap. Its region is empty: holding nothing, it is the same
    /// heap wherever it is used.
    pub fn empty() -> Self {
        Self {
            groups: im::HashMap::default(),
            region: Cube::empty(),
        }
    }

    /// The empty heap of the region `region`: the start of a heap built for a
    /// block, such as a join's merge.
    fn empty_in(region: &[Lit]) -> Self {
        Self {
            region: Cube::from(region),
            ..Self::empty()
        }
    }

    /// This heap used under the path condition `pc`, with `pc` as its region.
    ///
    /// A heap exists only where its region was reached, so using it is
    /// well-defined only where `pc` establishes that region (Silicon's "did not
    /// reach labelled state"): a use from a block the heap's block dominates
    /// always does; an `old[L]` read whose label `L` does not dominate it must
    /// prove it. Then `pc` implies the old region, so every presence means the
    /// same relative to it.
    ///
    /// The reach condition belongs to the *use*, not to the heap's contents:
    /// emptying the heap off its region instead would reject only the reads
    /// that need a chunk (a value), and let those an empty heap satisfies
    /// (`perm(x.f) == none`) hold vacuously.
    pub(crate) fn at(&self, ctx: &mut VerifyContext<'_>, pc: &[Lit]) -> Result<Heap, VerifyError> {
        if !self.region.holds_under(ctx, pc, Effort::Obligation) {
            return Err(VerifyError::SideCondition(
                "label may not have been reached",
            ));
        }
        Ok(Heap {
            region: Cube::from(pc),
            ..self.clone()
        })
    }

    /// The path condition a use of this heap under `pc` stands for: the heap's
    /// region, the paths it exists on, and `pc`, region first (the ambient cube
    /// before the delta, as for any instruction's effective pc). An instruction
    /// passes its own pc, which inside a block is only the delta past the
    /// block's cube; everything the heap proves or states is relative to the
    /// effective pc instead, so that no fact about this heap holds on a path
    /// where it does not exist.
    pub(crate) fn effective_pc(&self, ctx: &VerifyContext<'_>, pc: &[Lit]) -> Vec<Lit> {
        // Disjoint: the use is unreachable, and the conjunction says so.
        cond::meet(ctx, &self.region, pc)
            .unwrap_or_else(|| self.region.iter().chain(pc).copied().collect())
    }

    fn group(&self, kind: &LocationKind) -> Option<&Group> {
        self.groups.get(kind)
    }

    /// This heap with `kind`'s group replaced by `f` of it (dropped when it
    /// comes back empty).
    fn with_group(&self, kind: &LocationKind, f: impl FnOnce(Group) -> Group) -> Self {
        let group = f(self.group(kind).cloned().unwrap_or_else(Group::empty));
        let groups = if group.is_empty() {
            self.groups.without(kind)
        } else {
            self.groups.update(kind.clone(), group)
        };
        Self {
            groups,
            region: self.region.clone(),
        }
    }

    /// The single chunks of one location kind (empty slice if none held).
    fn chunks_of(&self, kind: &LocationKind) -> &[Chunk] {
        self.group(kind).map_or(&[], |g| &g.points[..])
    }

    /// The chunk sets of one location kind (empty slice if none held).
    fn qp_chunks_of(&self, kind: &LocationKind) -> &[QuantChunk] {
        self.group(kind).map_or(&[], |g| &g.sets[..])
    }

    /// What was taken of one location kind.
    fn takes_of(&self, kind: &LocationKind) -> &[Take] {
        self.group(kind).map_or(&[], |g| &g.takes[..])
    }

    /// Record `take` of `kind`. It was shown that so much is held.
    fn with_take(&self, kind: &LocationKind, take: Take) -> Self {
        self.with_group(kind, |g| Group {
            takes: g.takes.iter().cloned().chain([take]).collect(),
            ..g
        })
    }

    /// The chunk held at `addr` within `kind`'s group (exact e-class match).
    fn chunk(&self, kind: &LocationKind, addr: Id) -> Option<&Chunk> {
        self.chunks_of(kind).iter().find(|c| c.addr == addr)
    }

    /// The first two chunks of `kind` whose addresses are one e-class now.
    fn aliased(&self, ctx: &VerifyContext<'_>, kind: &LocationKind) -> Option<(Chunk, Chunk)> {
        let mut at = HashMap::default();
        self.chunks_of(kind).iter().find_map(|c| {
            let first = at.insert(ctx.egraph.find(c.addr), c)?;
            Some((first.clone(), c.clone()))
        })
    }

    /// Insert `chunk` into `kind`'s group, replacing any chunk already at the
    /// same `addr` (one chunk per address). States nothing about the others: a chunk that
    /// is new or holds more goes through `algebra::produce::with_room_for`.
    fn with_chunk(&self, kind: &LocationKind, chunk: Chunk) -> Self {
        self.with_group(kind, |g| {
            let mut v = g.points.to_vec();
            match v.iter_mut().find(|c| c.addr == chunk.addr) {
                Some(slot) => *slot = chunk,
                None => v.push(chunk),
            }
            Group {
                points: v.into(),
                ..g
            }
        })
    }

    /// Drop the chunk at `addr` in `kind`'s group.
    fn without_chunk(&self, kind: &LocationKind, addr: Id) -> Self {
        if self.group(kind).is_none() {
            return self.clone();
        }
        self.with_group(kind, |g| Group {
            points: g
                .points
                .iter()
                .filter(|c| c.addr != addr)
                .cloned()
                .collect(),
            ..g
        })
    }

    /// Replace the `i`-th chunk set of `kind` (as in [`Self::qp_chunks_of`]) by one that
    /// holds no more.
    fn with_qp_chunk_replaced(&self, kind: &LocationKind, i: usize, set: QuantChunk) -> Self {
        self.with_group(kind, |g| {
            let mut v = g.sets.to_vec();
            v[i] = set;
            Group {
                sets: v.into(),
                ..g
            }
        })
    }

    /// What was there of `kind` once something was taken at `time`, or less: what came in later
    /// is left out, also with an earlier amount that it was added to.
    fn until(&self, kind: &LocationKind, time: Stamp) -> Self {
        self.with_group(kind, |g| Group {
            points: (g.points.iter().filter(|c| c.valued().0 <= time).cloned()).collect(),
            sets: (g.sets.iter().filter(|s| s.valued().0 <= time).cloned()).collect(),
            takes: (g.takes.iter().filter(|t| t.time <= time).cloned()).collect(),
        })
    }

    /// Drop the `i`-th chunk set of `kind`.
    fn with_qp_chunk_removed(&self, kind: &LocationKind, i: usize) -> Self {
        self.with_group(kind, |g| {
            let mut v = g.sets.to_vec();
            v.remove(i);
            Group {
                sets: v.into(),
                ..g
            }
        })
    }

    /// Add the chunk set `set` to `kind`'s group. States nothing about the single chunks:
    /// a set that is new goes through `algebra::produce::with_room_for_set`.
    fn with_qp_chunk(&self, kind: &LocationKind, set: QuantChunk) -> Self {
        self.with_group(kind, |g| {
            let mut v = g.sets.to_vec();
            v.push(set);
            Group {
                sets: v.into(),
                ..g
            }
        })
    }

    /// Every single chunk in the heap, paired with its location kind.
    pub fn entries(&self) -> impl Iterator<Item = (&LocationKind, &Chunk)> {
        self.groups
            .iter()
            .flat_map(|(k, g)| g.points.iter().map(move |c| (k, c)))
    }

    /// The location kinds the heap holds anything of.
    fn kinds(&self) -> impl Iterator<Item = &LocationKind> {
        self.groups.keys()
    }

    /// The chunk at `addr` within `kind`'s group, matched by **canonical**
    /// e-class (`ctx.egraph.find`) so an address that only aliases the stored
    /// key under the currently-assumed context still resolves. Used where chunks
    /// are paired by identity (the join merge, the consolidating lookup).
    ///
    /// The group must be consolidated against the current graph
    /// (`algebra::consolidate_kind`): with two chunks in the class, the first
    /// alone is not what the heap holds there, so this panics.
    fn chunk_canon(
        &self,
        ctx: &VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Option<&Chunk> {
        let canon = ctx.egraph.find(addr);
        let mut at = self
            .chunks_of(kind)
            .iter()
            .filter(|c| ctx.egraph.find(c.addr) == canon);
        let found = at.next();
        assert!(
            at.next().is_none(),
            "two chunks of one kind at one address class: the group was not consolidated"
        );
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two heaps built by the same insertions iterate their groups in the same
    /// order. With a per-map random seed they did not, even within one process.
    #[test]
    fn group_iteration_order_is_deterministic() {
        let mut rodeo = lasso::Rodeo::default();
        let kinds: Vec<LocationKind> = (0..32)
            .map(|i| LocationKind {
                group: rodeo.get_or_intern(format!("g{i}")),
                value: Type::Int,
                bound: Bound::Unbounded,
            })
            .collect();
        let build = || {
            kinds.iter().enumerate().fold(Heap::empty(), |h, (i, k)| {
                let id = Id::from(i);
                h.with_chunk(k, Chunk::new(id, id, id))
            })
        };
        let order = |h: &Heap| h.kinds().cloned().collect::<Vec<_>>();
        assert_eq!(order(&build()), order(&build()));
    }

    /// A value read takes its chunk from the demanded kind only. Two kinds at one
    /// address class cannot arise from Viper on main (each group has its own
    /// address head and nothing unions address classes), so the collision is built
    /// directly: a field `f` and a predicate `P` whose addresses are made equal.
    #[test]
    fn chunk_canon_is_kind_scoped() {
        let mut rodeo = lasso::Rodeo::default();
        let mut kind = |name: &str| LocationKind {
            group: rodeo.get_or_intern(name),
            value: Type::Int,
            bound: Bound::Unbounded,
        };
        let (field, pred, other) = (kind("f"), kind("P"), kind("g"));
        let interner = lasso::Rodeo::new();
        let mut ctx = crate::verify::test_support::fresh_ctx(&interner);
        let fresh =
            |ctx: &mut VerifyContext<'_>, i| ctx.add(crate::verify::lang::Symbolic::Fresh(i));
        let (a_f, a_p) = (fresh(&mut ctx, 0), fresh(&mut ctx, 1));
        let (v_f, v_p, one) = (fresh(&mut ctx, 2), fresh(&mut ctx, 3), fresh(&mut ctx, 4));
        let h = Heap::empty()
            .with_chunk(&pred, Chunk::new(a_p, one, v_p))
            .with_chunk(&field, Chunk::new(a_f, one, v_f));
        ctx.union(a_f, a_p);
        ctx.egraph.rebuild();

        let value_of =
            |k: &LocationKind, addr| h.chunk_canon(&ctx, k, addr).map(|c| c.stored_value());
        assert_eq!(value_of(&field, a_p), Some(v_f));
        assert_eq!(value_of(&pred, a_f), Some(v_p));
        assert_eq!(value_of(&other, a_f), None);
    }
}
