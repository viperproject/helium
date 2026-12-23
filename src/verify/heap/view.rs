//! A heap as seen from one state: [`View`] binds a heap to the path condition
//! of the instruction that reads it, and answers who holds a location there
//! ([`Shares`]) and what follows from that: the total permission, the one value
//! the holders agree on.
//!
//! Every read of a location goes through [`View::shares`], single chunks and
//! chunk sets alike. Each [`Share`] is already gated by everything that
//! conditions it (the holder's presence, the address gate, a set's domain and
//! what was taken from it), so a share's amount can be summed and proven about
//! as it stands.
//!
//! Every take of a single location goes through [`Shares::take`]: the consume
//! ladder only decides *which* shares to take from (the chunk on ground, the
//! chunks the pc makes alias, every chunk that may alias, the chunk sets), and
//! the proof and the debit are the same for all of them.
//!
//! # A value only comes out of shares
//!
//! A holder's value is the location's only where the holder holds a positive
//! share of it: a chunk drained to zero on some of its paths (a debit gated by
//! where it sits leaves `1 - (b ? 1 : 0)`) stays in the heap with the value it
//! had. So no value is read off a holder directly. [`Shares::value`]
//! resolves the location's value from the shares it was asked of, each value
//! counting only where its share is positive, and [`Shares::take`] hands back
//! the value of what it took, resolved the same way; a consume is never handed a
//! value to bind. A [`Shares`] also carries the pc of the [`View`] it came from,
//! and every fact it states is stated under that pc: the holders exist only on
//! paths where it holds.

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::egraph::Id;
use crate::verify::error::VerifyError;
use crate::verify::heap::agree::assume_agree;
use crate::verify::heap::algebra::{
    Demand, PermSum, WildcardAsks, chunk_share_at, chunk_under_pc, deciding_factor,
    demands_nothing, gate_amount_by_pc, known_positive as amount_known_positive, perm_sub,
    perm_sub_aligned, prove_perm_positive, prove_sufficient, prove_sufficient_aligned,
};
use crate::verify::heap::cond::{Cube, Lit, meet};
use crate::verify::heap::interface::{ReadRecipe, Value};
use crate::verify::heap::quantified_permissions::qp_perm_at;
use crate::verify::heap::value::Map;
use crate::verify::heap::{Chunk, ChunkPerm, Heap, LocationKind, QuantChunk, Shape, Taken};
use crate::verify::lang::Symbolic;
use crate::vmir::{BinOp, Literal, Polarity, Type, Val};

/// A heap bound to the path condition of the state it is read in. Built by
/// [`Heap::view`]; every question about who holds a location is asked of one,
/// so the pc an answer is valid under travels with the heap it is about.
pub(super) struct View<'a> {
    heap: &'a Heap,
    pc: &'a [Lit],
}

impl Heap {
    /// This heap as read under `pc`.
    pub(super) fn view<'a>(&'a self, pc: &'a [Lit]) -> View<'a> {
        View { heap: self, pc }
    }
}

/// Where a [`Share`]'s holder sits in its heap: a single chunk by its address
/// (its identity in the group), a chunk set by its index in `qp_chunks_of(kind)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum HolderAt {
    Chunk(Id),
    Set(usize),
}

/// What one holder holds at an address (see [`View::shares`]).
#[derive(Clone)]
pub(super) struct Share {
    /// Its amount at the address, gated by everything that conditions it: what
    /// it contributes to the location's total.
    pub(super) perm: ChunkPerm,
    /// The condition under which this holder sits at the address: empty when it
    /// does outright, else an address equality, its presence, or the pc it
    /// aliases under. A debit from it and an agreement with it hold only there.
    when: Cube,
    pub(super) value: Id,
    /// What is already settled about `perm` being positive here, so that
    /// [`Share::positive`] does not ask again (see [`Positivity`]).
    positivity: Positivity,
    source: ShareSource,
    pub(super) at: HolderAt,
}

/// Whether a [`Share`]'s amount is positive under the pc of its [`Shares`],
/// as far as it is known.
///
/// A failed positivity question is not recorded: [`View::shares`] only probes
/// its sole chunk (e-graph tiers, no Z3), so a miss there says nothing about
/// what Z3 would answer, and a repeat of a failed Z3 query is answered by the
/// prover's own negative memo.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Positivity {
    /// Not known: [`Share::positive`] proves it.
    Open,
    /// Known positive: the sole chunk a read resolved to, or the one holder a
    /// take of a positive amount proved covers it.
    Proven,
}

/// The holder behind a [`Share`], with its recipe provenance (certificate walks).
#[derive(Clone)]
enum ShareSource {
    /// A single chunk, as it is debited; the recipe is its value's own.
    Chunk(Chunk),
    /// A quantified chunk set; the recipe is its map's (the value is
    /// `lookup(map, addr)`).
    Set(Option<Val>),
}

/// Everything a heap holds at one address, in heap order (single chunks first),
/// as seen under one pc.
pub(super) struct Shares {
    kind: LocationKind,
    shares: Vec<Share>,
    /// The pc of the [`View`] these came from: the paths on which these holders
    /// exist. Every fact stated about them is guarded by it.
    pc: Vec<Lit>,
    /// The shares are exactly one single chunk that *is* the location under the
    /// pc and is known to hold a positive share of it, and no chunk set of its
    /// kind is held (other single chunks of the kind may be: a location that
    /// one chunk holds a positive share of outright is not held by another
    /// beyond the bound, see the non-aliasing axiom). Its value is the
    /// location's, with no agreement to state.
    sole: bool,
}

impl Shares {
    pub(super) fn kind(&self) -> &LocationKind {
        &self.kind
    }

    pub(super) fn pc(&self) -> &[Lit] {
        &self.pc
    }
}

impl<'a> View<'a> {
    /// Who may hold `addr` (of `kind`) here.
    ///
    /// When the kind has no chunk sets and one single chunk sits at the address
    /// under the pc ([`chunk_under_pc`]: on ground, else in a graph that assumes
    /// the pc) **and holds a positive share there**, that chunk alone: it is the
    /// location. Otherwise every single chunk that may sit there
    /// ([`chunk_share_at`], its aliasing gate folded in) and every chunk set that
    /// can name it ([`qp_perm_at`], its presence folded in, what was exhaled from
    /// it subtracted). A chunk that sits there but may hold nothing is not the
    /// location: its value is stale wherever it is empty, and another holder
    /// (a pc alias) may hold the location there.
    pub(super) fn shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Result<Shares, VerifyError> {
        let heap = self.heap;
        let chunks = heap.chunks_of(kind);
        if heap.qp_chunks_of(kind).is_empty()
            && let Some(c) = chunk_under_pc(ctx, chunks, addr, self.pc)
        {
            // On ground it is the location; otherwise only under the pc.
            let when = if ctx.egraph.find(c.addr) == ctx.egraph.find(addr) {
                Cube::empty()
            } else {
                Cube::from(self.pc)
            };
            let perm = c.gated_perm(ctx);
            // A probe: on `false` every holder below is asked instead, and the
            // ones that need Z3 get it there (`Shares::frames`). Most misses
            // here are a drained chunk whose remainder really is `0` on this
            // path, which Z3 can only answer `unknown` once the program's
            // quantifiers are in.
            if prove_perm_positive(
                ctx,
                &PermSum::of(&perm),
                self.pc,
                Effort::Probe,
                crate::verify::origin::Obligation::PermPositive,
            ) {
                let mut share = chunk_share(c, perm, when);
                share.positivity = Positivity::Proven;
                return Ok(Shares {
                    kind: kind.clone(),
                    shares: vec![share],
                    pc: self.pc.to_vec(),
                    sole: true,
                });
            }
            // Not proven by the probe: the same chunk is among the holders
            // below, its positivity still open, since only the e-graph tiers
            // were asked.
            return self.all_shares(ctx, kind, addr);
        }
        self.all_shares(ctx, kind, addr)
    }

    /// The **Σ-ite summary** of a location: the permission held at `addr`, summed over
    /// *every* chunk of the group, each gated by whether it sits at that address.
    ///
    /// ```text
    /// perm(addr) = Σ_c  ite(c.addr == addr, guard(c) ? c.perm : 0, 0)
    /// ```
    ///
    /// Two gates compose per chunk, and they are different things:
    /// - the **presence guard** (`guard ? perm : 0`, `Holder::gate`) — the
    ///   guard-hoisted merge stores a conditionally-held chunk as a flat cube over a
    ///   guard-free amount, so reading `Chunk.perm` raw reports a conditional footprint
    ///   as fully held;
    /// - the **address gate** (`c.addr == addr`) — whether this chunk is *at* the
    ///   location at all.
    ///
    /// The address gate is resolved by the engine, not by Rust-side `find` at walk
    /// time. That distinction is the point: an inhaled `a == b` merges the two address
    /// classes only once the `eq-true-union` rewrite fires during saturation, so a
    /// walk-time `find` reads the pre-merge graph and silently drops the aliasing chunk.
    /// Leaving the condition in the term lets whatever saturation the obligation runs
    /// settle it.
    ///
    /// Cheap in the common case, because the gate is decided structurally where it can be:
    /// - **ground-equal address** — ungated, contributing exactly the term the old
    ///   ground-match sum built, so the fast path mints no extra nodes;
    /// - **provably distinct** — skipped outright, minting nothing. This prune is what
    ///   keeps the sum from growing the `ite` tower recorded in
    ///   `project_perm_collapse_root_cause`;
    /// - **equal under the chunk's own presence cube** — ungated too, see below;
    /// - **otherwise** — gated, and the cube it was gated by is returned alongside, so a
    ///   consume can gate its debit by the very same condition.
    ///
    /// # The address gate is decided under the chunk's presence cube
    ///
    /// A chunk's address means nothing where the chunk is not held, so the question is
    /// never "is `c.addr == addr` valid?" but "is it valid **wherever `c` exists**?" —
    /// i.e. under `pc ∧ c.guard`. Deciding it on ground instead is what left the `&mut`
    /// reborrow shape unprovable: the arm mints a fresh reference whose pointee equals
    /// the parameter's, so the two `p_C(..)` addresses coincide — but only through a
    /// chain released under the arm's own reach literal, which is exactly the literal
    /// the chunk's guard carries. Ground `find` cannot see it; a probe under the guard
    /// settles it immediately.
    ///
    /// When the probe succeeds the address gate is dropped entirely and the returned
    /// cube is the chunk's **guard**: the contribution is conditional on presence, not
    /// on an equality, and `held` already encodes that condition. One `prove_under_pc`,
    /// paid only by a chunk that missed on ground and was not disproven — the same
    /// budget the disproof check above already spends.
    ///
    /// The shares stay **structural**, so their total ([`Shares::total`]) is too: a
    /// conditionally-present chunk contributes a branch on its presence literal, and
    /// `prove_sufficient` discharges the sum per leaf with that literal in the pc.
    ///
    /// One share per chunk ([`chunk_share_at`]), in group order; its `when` is
    /// the cube its contribution is conditional on, so a take gates its debit by
    /// the very same condition.
    pub(super) fn point_shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Shares {
        let mut shares = Vec::new();
        for c in self.heap.chunks_of(kind) {
            if let Some((perm, when)) = chunk_share_at(ctx, c, addr, self.pc) {
                shares.push(chunk_share(c, perm, when));
            }
        }
        Shares {
            kind: kind.clone(),
            shares,
            pc: self.pc.to_vec(),
            sole: false,
        }
    }

    /// The chunk set `i` of `kind` alone, as a holder of `addr`.
    pub(super) fn set_shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        i: usize,
        addr: Id,
    ) -> Result<Shares, VerifyError> {
        let set = &self.heap.qp_chunks_of(kind)[i];
        Ok(Shares {
            kind: kind.clone(),
            shares: vec![set_amount(ctx, kind, set, i, addr)?],
            pc: self.pc.to_vec(),
            sole: false,
        })
    }

    /// Every holder that may hold `addr` (of `kind`), without the sole-chunk
    /// resolution [`View::shares`] tries first.
    pub(super) fn all_shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Result<Shares, VerifyError> {
        let mut shares = self.point_shares(ctx, kind, addr);
        for (i, set) in self.heap.qp_chunks_of(kind).iter().enumerate() {
            shares.shares.push(set_amount(ctx, kind, set, i, addr)?);
        }
        Ok(shares)
    }
}

fn chunk_share(c: &Chunk, perm: ChunkPerm, when: Cube) -> Share {
    Share {
        perm,
        when,
        value: c.stored_value(),
        positivity: Positivity::Open,
        source: ShareSource::Chunk(c.clone()),
        at: HolderAt::Chunk(c.addr),
    }
}

/// What the chunk set `set` (number `i`) holds at `addr`: its amount there and
/// `lookup(map, addr)`. What its map is tied to (the sets it agrees with, a
/// restored map's definition) is stated once, quantified, where it arises
/// (`heap::amount`), not per address here.
fn set_amount(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    set: &QuantChunk,
    i: usize,
    addr: Id,
) -> Result<Share, VerifyError> {
    let value = Map(kind).read_at(ctx, set.value_map.id, addr);
    let perm = qp_perm_at(ctx, set, addr)?;
    let p = perm.to_id(ctx);
    crate::verify::heap::amount::check(ctx, kind, set, addr, p);
    Ok(Share {
        perm,
        when: Cube::empty(),
        value,
        positivity: Positivity::Open,
        source: ShareSource::Set(set.value_map.recipe.clone()),
        at: HolderAt::Set(i),
    })
}

impl Shares {
    /// The single chunk `c`, the location itself on ground (normalized for the
    /// consume, see `Chunk::normalized_for`).
    pub(super) fn exact(
        ctx: &VerifyContext<'_>,
        kind: &LocationKind,
        c: &Chunk,
        pc: &[Lit],
    ) -> Shares {
        let perm = c.perm_under(ctx, pc);
        Shares {
            kind: kind.clone(),
            shares: vec![chunk_share(c, perm, Cube::empty())],
            pc: pc.to_vec(),
            sole: false,
        }
    }

    /// The chunks `members`, each the location only where `pc` holds (invariant
    /// 7: aliasing a path condition implies). Each counts what it holds under
    /// `pc`; the pc gate on the amount is left to the proof, which runs under it.
    pub(super) fn pc_aliased(
        ctx: &VerifyContext<'_>,
        kind: &LocationKind,
        members: &[Chunk],
        pc: &[Lit],
    ) -> Shares {
        let when = Cube::from(pc);
        let shares = members
            .iter()
            .map(|c| {
                let perm = c.perm_under(ctx, pc);
                chunk_share(c, perm, when.clone())
            })
            .collect();
        Shares {
            kind: kind.clone(),
            shares,
            pc: pc.to_vec(),
            sole: false,
        }
    }

    pub(super) fn len(&self) -> usize {
        self.shares.len()
    }

    /// Assume that any two of these holders with a positive share agree on the
    /// value, under the pc: a location has one value. What an exhale states
    /// before it takes from one of them, so the value survives in the others
    /// (see `amount::assume_sets_agree` for the quantified counterpart).
    pub(super) fn assume_agreement(&self, ctx: &mut VerifyContext<'_>) {
        assume_pairwise(ctx, &self.shares, &self.pc);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.shares.is_empty()
    }

    /// Take `needed` at `addr` from these holders in `out`, and hand back the
    /// value of what was taken; `Err(InsufficientPermission)` when they are not
    /// shown to hold enough under the pc, and then nothing has been changed.
    ///
    /// - **One holder, outright at the address** — `held ≥ needed` is proven
    ///   aligned with both amounts' branch structure, and exactly `needed` is
    ///   taken. A single chunk's remainder is aligned against the demand's arms
    ///   too, so a guarded consume cancels per arm (`c ? 0 : 1/1`) rather than
    ///   leaving `1/1 - (c ? 1/1 : 0/1)` in every leaf.
    /// - **Otherwise** — the total is proven to cover `needed`, per path (a holder
    ///   present on one arm only contributes a branch on its literal, and each leaf
    ///   is discharged with it in the pc: flattening to one goal was the whole of
    ///   the `&mut`-reborrow incompleteness). The debit is then **distributed**
    ///   greedily, in order: each holder gives `min(it holds, still asked of it)`
    ///   where it is held and sits at the address (its `when`), nothing elsewhere. A
    ///   later holder is asked for less only by what earlier ones give on a path they
    ///   share (their conditions have no literal with opposite signs). So of two
    ///   chunks from the arms of one `if`, each is asked the whole demand and can be
    ///   emptied. No holder is merged — where `when` fails the locations are
    ///   distinct. Distributing (rather than parking the debit on one holder)
    ///   drives every holder to its true remainder, so a later consume needs no
    ///   second alias probe.
    ///
    /// The value is [`Shares::value`] of these holders, resolved *before* the
    /// debit: each holder's value counts only where its share is positive, under
    /// the pc. A holder that sits at the address but is empty on this path (a
    /// gated debit's residue) contributes nothing, so its stale value never
    /// becomes the location's. When the one outright holder covers a demand
    /// known positive, its share is known positive too and no proof is spent.
    ///
    /// A single chunk emptied on every branch (const-fold, not a proof: heap
    /// hygiene must stay O(1), and keeping an empty chunk is sound) is dropped;
    /// otherwise it keeps its presence, the remainder taken from its bare amount.
    /// A chunk set records what was taken at `addr` ([`Taken::Single`]).
    pub(super) fn take(
        &self,
        ctx: &mut VerifyContext<'_>,
        out: Heap,
        addr: Id,
        needed: &ChunkPerm,
    ) -> Result<(Heap, Value), VerifyError> {
        self.take_with(ctx, out, addr, needed, Effort::Obligation)
    }

    /// [`Shares::take`], its sufficiency proven with `effort`: a caller with a
    /// fallback for a take that fails probes first.
    pub(super) fn take_with(
        &self,
        ctx: &mut VerifyContext<'_>,
        out: Heap,
        addr: Id,
        needed: &ChunkPerm,
        effort: Effort,
    ) -> Result<(Heap, Value), VerifyError> {
        let kind = &self.kind;
        let pc = &self.pc[..];
        if let [s] = &self.shares[..]
            && s.when.is_empty()
        {
            let hold = match &s.source {
                ShareSource::Chunk(c) => c.perm_under(ctx, pc),
                ShareSource::Set(_) => s.perm.clone(),
            };
            if !prove_sufficient_aligned(
                ctx,
                &PermSum::of(&hold),
                needed,
                WildcardAsks::ItsAmount,
                pc,
                effort,
            ) {
                return Err(VerifyError::InsufficientPermission);
            }
            // `held ≥ needed > 0`: the holder holds a positive share.
            let mut covered = self.clone_shares();
            if demand_positive(ctx, needed) {
                covered.shares[0].positivity = Positivity::Proven;
            }
            let value = covered.resolve(ctx, None);
            let out = match &s.source {
                ShareSource::Chunk(c) => {
                    let rest = c.map_perm(|held| perm_sub_aligned(ctx, held, needed));
                    with_remainder(ctx, out, kind, rest)
                }
                ShareSource::Set(_) => {
                    let what = Taken::Single {
                        addr,
                        perm: needed.clone(),
                    };
                    take_from_set(ctx, out, kind, s.at, what)
                }
            };
            return Ok((out, value));
        }

        let needed = needed.to_id(ctx);
        let total = self.total();
        if !prove_sufficient(ctx, &total, needed, pc, effort) {
            if crate::verify::viz::dump_perm_enabled() {
                let total = total.to_id(ctx);
                eprintln!(
                    "[perm-dump] insufficient in summarized subtract, group {:?}, {} holder(s)\n\
                     total:\n{}needed:\n{}",
                    kind.group,
                    self.shares.len(),
                    crate::verify::viz::dump_term(ctx, total, 64),
                    crate::verify::viz::dump_term(ctx, needed, 64),
                );
            }
            return Err(VerifyError::InsufficientPermission);
        }
        let value = self.resolve(ctx, None);
        let region = out.region.clone();
        let everywhere = Cube::empty();
        // The holders that give, each with where: where it is held and sits at the
        // address. The region holds wherever `out` is read, so its literals are left
        // out. One that is held only where it does not sit at the address gives nothing.
        let givers: Vec<_> = self
            .shares
            .iter()
            .filter_map(|s| {
                let (hold, presence) = match &s.source {
                    ShareSource::Chunk(c) => c.amount_and_presence(),
                    // Everything that conditions a set is inside its amount.
                    ShareSource::Set(_) => (&s.perm, &everywhere),
                };
                let at = Cube::from(s.when.within(ctx, presence)?).without(ctx, &region);
                Some((s, hold, presence, at))
            })
            .collect();
        // What is still asked of each of them.
        let mut asked = vec![needed; givers.len()];
        let mut out = out;
        for (i, (s, hold, presence, at)) in givers.iter().enumerate() {
            let hold = hold.to_id(ctx);
            let ask = asked[i];
            // `min(hold, ask)` — a symbolic hold needs the `ite`; concrete fractions
            // fold it away.
            let give = expr!(ctx, if ({hold} <r {ask}) then {hold} else {ask});
            // The debit counts only where this holder is held, and leaves that
            // condition out: a chunk emptied there is left with `0`, not with
            // `1 - (b ? 1 : 0)`, and is dropped.
            let debit = gate_amount_by_pc(ctx, give, &at.without(ctx, presence));
            // Other holders read the amount on other paths too, so for them it keeps
            // the condition.
            let amount = gate_amount_by_pc(ctx, debit, &presence.without(ctx, &region));
            // Less is asked of every holder that shares a path with this one. This one
            // is among them: nobody reads what is open after the last holder, but with
            // that term Z3 proves the next take in fewer steps. Without it, two takes in
            // a row from 28 chunks that may alias fail.
            for (ask, (.., other)) in asked.iter_mut().zip(&givers).skip(i) {
                if meet(ctx, at, other).is_some() {
                    *ask = ctx.add(Symbolic::Binary(BinOp::SubR, [*ask, amount]));
                }
            }
            out = match &s.source {
                ShareSource::Chunk(c) => {
                    let rest = c.map_perm(|held| perm_sub(ctx, held, debit));
                    with_remainder(ctx, out, kind, rest)
                }
                ShareSource::Set(_) => {
                    let what = Taken::Single {
                        addr,
                        perm: ChunkPerm::leaf(debit),
                    };
                    take_from_set(ctx, out, kind, s.at, what)
                }
            };
        }
        Ok((out, value))
    }

    /// Take `needed` at `addr` from these holders by the rule for its `demand`:
    /// a fixed amount must be covered ([`Shares::take`]), a `wildcard` asks only
    /// for a positive share ([`Shares::take_wildcard`]).
    pub(super) fn take_demand(
        &self,
        ctx: &mut VerifyContext<'_>,
        out: Heap,
        addr: Id,
        needed: &ChunkPerm,
        demand: Demand,
    ) -> Result<(Heap, Value), VerifyError> {
        match demand {
            Demand::Concrete => self.take(ctx, out, addr, needed),
            Demand::Wildcard => self.take_wildcard(ctx, out, addr, needed),
        }
    }

    /// Take a `wildcard` share at `addr` from these holders. The rule is the
    /// one `debit_wildcard` applies to a single chunk, per arm of the demand
    /// ([`wildcard_debit`]): where something is demanded the holders must hold
    /// a positive amount, and a fresh `d` leaves them, `0 < d` and `d < held`
    /// there, so what stays is positive and smaller.
    ///
    /// - **One chunk set** ([`View::set_shares`]), held there outright: `d` is
    ///   recorded as a debit at `addr` ([`Taken::Single`]), which
    ///   [`qp_perm_at`] subtracts from then on.
    /// - **Otherwise**: `held` is their total, and `d` is taken by
    ///   [`Shares::take`], split greedily over them.
    ///
    /// `Err(InsufficientPermission)` when the holders are not shown to hold a
    /// positive amount where one is demanded.
    pub(super) fn take_wildcard(
        &self,
        ctx: &mut VerifyContext<'_>,
        out: Heap,
        addr: Id,
        needed: &ChunkPerm,
    ) -> Result<(Heap, Value), VerifyError> {
        let [
            s @ Share {
                source: ShareSource::Set(_),
                ..
            },
        ] = &self.shares[..]
        else {
            let total = self.total();
            let debit = wildcard_debit(ctx, &total, needed, &mut self.pc.clone())?;
            if matches!(debit, ChunkPerm::Zero) {
                return Ok((out, self.resolve(ctx, None)));
            }
            return self.take(ctx, out, addr, &debit);
        };
        // A set's condition, its address gate and its debits are all inside
        // its amount (`qp_perm_at`), so its share has no `when` today. Checked
        // at run time anyway: a debit taken without its `when` would take
        // where the holder does not sit.
        if !s.when.is_empty() {
            unreachable!("a set is never held conditionally")
        }
        let mut pc = self.pc.clone();
        let debit = wildcard_debit(ctx, &PermSum::of(&s.perm), needed, &mut pc)?;
        if matches!(debit, ChunkPerm::Zero) {
            return Ok((out, self.resolve(ctx, None)));
        }
        let mut covered = self.clone_shares();
        let asked = needed.to_id(ctx);
        if amount_known_positive(ctx, asked, &pc) {
            // Demanded on every path, so the set was shown to hold some there.
            covered.shares[0].positivity = Positivity::Proven;
        }
        let value = covered.resolve(ctx, None);
        let what = Taken::Single { addr, perm: debit };
        Ok((take_from_set(ctx, out, &self.kind, s.at, what), value))
    }

    fn clone_shares(&self) -> Shares {
        Shares {
            kind: self.kind.clone(),
            shares: self.shares.clone(),
            pc: self.pc.clone(),
            sole: self.sole,
        }
    }

    /// [`Shares::value`] for a consume: a fresh value when nothing is known to
    /// hold the location (it states nothing).
    pub(super) fn resolve(
        &self,
        ctx: &mut VerifyContext<'_>,
        read_recipe: Option<&ReadRecipe>,
    ) -> Value {
        self.value(ctx, read_recipe)
            .unwrap_or_else(|| Value::plain(ctx.fresh_symbolic_value(self.kind.value.clone())))
    }

    /// Whether the shares together hold a positive amount under their pc,
    /// reusing what [`View::shares`] decided: a sole chunk was proven positive.
    pub(super) fn frames(&self, ctx: &mut VerifyContext<'_>) -> bool {
        match &self.shares[..] {
            [] => false,
            _ if self.sole => true,
            _ => {
                let total = self.total();
                prove_perm_positive(
                    ctx,
                    &total,
                    &self.pc,
                    Effort::Obligation,
                    crate::verify::origin::Obligation::PermPositive,
                )
            }
        }
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, Share> {
        self.shares.iter()
    }

    /// The sum of the shares: everything held at the address.
    /// Newest chunk first: older ones tend to be drained, and a proof over the sum
    /// stops at the first addend that covers it on every path (`perm::unsettled`).
    pub(super) fn total(&self) -> PermSum {
        PermSum(self.shares.iter().rev().map(|s| s.perm.clone()).collect())
    }

    /// Split `demand` greedily over the shares, in order: each gives
    /// `min(what it holds, what is still needed)`, so the takes sum to the
    /// demand wherever the holders hold enough. One take per share.
    pub(super) fn greedy_takes(&self, ctx: &mut VerifyContext<'_>, demand: Id) -> Vec<Id> {
        let mut remaining = demand;
        self.shares
            .iter()
            .map(|s| {
                let hold = s.perm.to_id(ctx);
                let take = expr!(ctx, if ({hold} <r {remaining}) then {hold} else {remaining});
                remaining = ctx.add(Symbolic::Binary(BinOp::SubR, [remaining, take]));
                take
            })
            .collect()
    }

    /// The value at the address, `None` when nothing holds it. A sole chunk's
    /// value is the location's. Otherwise, outside a certificate walk, it is
    /// [`value_at`]; a certificate names one holder instead: the first known to
    /// hold a positive share, with its recipe (see [`holder_recipe`]), and
    /// `None` too when no holder is known positive there.
    ///
    /// Naming one holder drops what the others hold there; their agreement is
    /// assumed in the walk ([`agree_with_named`]). A graft site re-derives it in
    /// its own heap.
    pub(super) fn value(
        &self,
        ctx: &mut VerifyContext<'_>,
        read_recipe: Option<&ReadRecipe>,
    ) -> Option<Value> {
        let pc_lits = &self.pc[..];
        let holders = &self.shares[..];
        if self.sole {
            let s = &holders[0];
            let ShareSource::Chunk(c) = &s.source else {
                unreachable!("a sole share is a single chunk")
            };
            return Some(Value {
                id: s.value,
                recipe: c.recipe().cloned(),
            });
        }
        if holders.is_empty() {
            return None;
        }
        if ctx.recipe.is_none() {
            return Some(Value::plain(value_at(
                ctx,
                holders,
                &self.kind.value,
                pc_lits,
            )));
        }
        let k = holders
            .iter()
            .position(|h| h.positive(ctx, pc_lits, Effort::Obligation))?;
        let addr_r = read_recipe.and_then(|r| r.addr.as_ref());
        let recipe = holder_recipe(ctx, &self.kind, &holders[k], addr_r);
        agree_with_named(ctx, holders, k, pc_lits);
        Some(Value {
            id: holders[k].value,
            recipe,
        })
    }
}

impl Share {
    /// Whether this share is positive under `pc`: known, or proven per leaf
    /// with `effort`.
    fn positive(&self, ctx: &mut VerifyContext<'_>, pc: &[Lit], effort: Effort) -> bool {
        match self.positivity {
            Positivity::Proven => true,
            Positivity::Open => prove_perm_positive(
                ctx,
                &PermSum::of(&self.perm),
                pc,
                effort,
                crate::verify::origin::Obligation::PermPositive,
            ),
        }
    }
}

/// What a `wildcard` takes from a holder of `held` where a share is demanded: a fresh
/// `d` with `d < held` assumed under `pc`, after proving `0 < held` there.
fn share_debit(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc: &[Lit],
) -> Result<ChunkPerm, VerifyError> {
    if !prove_perm_positive(
        ctx,
        held,
        pc,
        Effort::Obligation,
        crate::verify::origin::Obligation::PermPositive,
    ) {
        return Err(VerifyError::InsufficientPermission);
    }
    let held = held.to_id(ctx);
    let d = ctx.fresh_wildcard();
    let below = expr!(ctx, { d } < r { held });
    ctx.assume_all_guarded([below], pc);
    Ok(ChunkPerm::wild_leaf(d))
}

/// [`share_debit`] where it is open whether a share is demanded: it is where `decides`
/// is positive, and elsewhere `d` is nothing. As in `debit_share_where`, one fresh `d` for
/// both cases: a branch would be copied into what stays, again at each take.
fn share_debit_where(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    decides: Id,
    pc: &[Lit],
) -> Result<ChunkPerm, VerifyError> {
    let pos = expr!(ctx, (0 / 1) < r { decides });
    let mut demanded = pc.to_vec();
    demanded.push((pos, Polarity::Positive));
    if !prove_perm_positive(
        ctx,
        held,
        &demanded,
        Effort::Obligation,
        crate::verify::origin::Obligation::PermPositive,
    ) {
        return Err(VerifyError::InsufficientPermission);
    }
    let held = held.to_id(ctx);
    let d = ctx.fresh_symbolic_value(Type::Real);
    let some = expr!(ctx, (0 / 1) < r { d });
    let less = expr!(ctx, { d } < r { held });
    ctx.assume_all_guarded([some, less], &demanded);
    let nothing = expr!(ctx, { d } == (0 / 1));
    let mut elsewhere = pc.to_vec();
    elsewhere.push((pos, Polarity::Negative));
    ctx.assume_all_guarded([nothing], &elsewhere);
    // These follow by cases on `pos`, which only Z3 splits.
    let not_negative = expr!(ctx, not({ d } < r(0 / 1)));
    let no_more = expr!(ctx, not({ held } < r { d }));
    ctx.assume_all_guarded([not_negative, no_more], pc);
    if amount_known_positive(ctx, held, pc) {
        ctx.assume_all_guarded([less], pc);
    }
    Ok(ChunkPerm::wild_leaf(d))
}

/// What a `wildcard` demand `needed` takes from a holder that holds `held`,
/// walking the demand's branches with their literals pushed onto `pc`: nothing
/// on an arm where the demand is provably not positive; elsewhere a fresh
/// `d` with `d < held` assumed under the arm's pc, after proving `0 < held`
/// there, or where that is open, a `d` that may be nothing
/// ([`share_debit_where`]). The debits keep the demand's branch structure, so a
/// guarded `exhale b ==> acc(x.f, wildcard)` takes only where `b` holds.
fn wildcard_debit(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    needed: &ChunkPerm,
    pc: &mut Vec<Lit>,
) -> Result<ChunkPerm, VerifyError> {
    match needed.shape() {
        Shape::Zero => Ok(ChunkPerm::Zero),
        Shape::Leaf { id, .. } => {
            if amount_known_positive(ctx, id, pc) {
                return share_debit(ctx, held, pc);
            }
            // As in `debit_wildcard_walk`: nothing where nothing is demanded.
            let decides = deciding_factor(ctx, id, pc);
            if demands_nothing(ctx, decides, pc, Effort::Probe) {
                return Ok(ChunkPerm::Zero);
            }
            share_debit_where(ctx, held, decides, pc)
        }
        Shape::Branch { cond, then, els } => {
            pc.push((cond, Polarity::Positive));
            let t = wildcard_debit(ctx, held, &then, pc);
            pc.pop();
            pc.push((cond, Polarity::Negative));
            let e = wildcard_debit(ctx, held, &els, pc);
            pc.pop();
            Ok(ChunkPerm::select(ctx, cond, t?, e?))
        }
    }
}

/// Whether a demand is positive by its own terms (a positive literal amount):
/// then a holder that covers it holds a positive share, with no proof.
fn demand_positive(ctx: &VerifyContext<'_>, needed: &ChunkPerm) -> bool {
    needed.as_leaf().is_some_and(|id| {
        matches!(
            ctx.egraph.known(id).as_ref(),
            Some(Literal::Real(r)) if *r > num::BigRational::from(num::BigInt::from(0))
        )
    })
}

/// `out` with the single chunk `rest` in place of the one at its address, or
/// without it when `rest` holds nothing on any branch.
fn with_remainder(ctx: &VerifyContext<'_>, out: Heap, kind: &LocationKind, rest: Chunk) -> Heap {
    if rest.is_emptied(ctx) {
        out.without_chunk(kind, rest.addr)
    } else {
        out.with_chunk(kind, rest)
    }
}

/// `out` with `what` recorded as taken from its chunk set `at`.
fn take_from_set(
    ctx: &mut VerifyContext<'_>,
    out: Heap,
    kind: &LocationKind,
    at: HolderAt,
    what: Taken,
) -> Heap {
    let HolderAt::Set(i) = at else {
        unreachable!("a chunk set's share sits at a set index")
    };
    let set = out.qp_chunks_of(kind)[i].with_taken(ctx, what);
    out.with_qp_chunk_replaced(kind, i, set)
}

/// The value at a location from its `holders`. A location has one value, so
/// any two holders with a positive share there agree; that is assumed here,
/// under the pc. A holder known positive under the pc therefore names the value
/// by itself. When none is known positive, the value is an `ite` on each holder
/// that may be positive, and fresh where none is.
fn value_at(ctx: &mut VerifyContext<'_>, holders: &[Share], ty: &Type, pc_lits: &[Lit]) -> Id {
    let perms = assume_pairwise(ctx, holders, pc_lits);
    if let Some(h) = known_positive(ctx, holders, pc_lits) {
        return h.value;
    }
    let mut value = ctx.fresh_symbolic_value(ty.clone());
    for (h, &p) in holders.iter().zip(&perms).rev() {
        let positive = expr!(ctx, (0 / 1) < r { p });
        value = ctx.add(Symbolic::Ite([positive, h.value, value]));
    }
    value
}

/// A holder known to hold a positive share under the pc, if there is one.
///
/// The e-graph is asked about every holder before Z3 is asked about any: a location
/// can have many drained holders, positive on no path, and each would cost a query
/// per read. The newest is asked first, since older ones tend to be the drained ones.
///
/// Z3 is still asked when the e-graph knows none: without a named holder the value
/// is an `ite` chain, and later obligations on it can fail
/// (`functions.rs_m_test04_get_t`, a predicate exhale 70 instructions on). There the
/// oldest goes first: in those programs it is the one Z3 proves. The program's
/// quantifiers are left out, whose retry runs to `unknown` on a drained holder.
fn known_positive<'h>(
    ctx: &mut VerifyContext<'_>,
    holders: &'h [Share],
    pc_lits: &[Lit],
) -> Option<&'h Share> {
    let mut known = |h: &&Share, effort| h.positive(ctx, pc_lits, effort);
    let by_probe = holders.iter().rev().find(|h| known(h, Effort::Probe));
    by_probe.or_else(|| holders.iter().find(|h| known(h, Effort::QuantifierFree)))
}

/// For every two `holders`, `pc ∧ 0 < p_i ∧ 0 < p_j ⇒ v_i == v_j`. Returns the
/// holders' amounts as ids, in order.
fn assume_pairwise(ctx: &mut VerifyContext<'_>, holders: &[Share], pc_lits: &[Lit]) -> Vec<Id> {
    let perms: Vec<Id> = holders.iter().map(|h| h.perm.to_id(ctx)).collect();
    let held = perms.iter().map(|&p| expr!(ctx, (0 / 1) < r { p }));
    let held: Vec<Id> = held.collect();
    for i in 0..holders.len() {
        for j in i + 1..holders.len() {
            let (vi, vj) = (holders[i].value, holders[j].value);
            assume_agree(ctx, vi, vj, &[held[j], held[i]], pc_lits);
        }
    }
    perms
}

/// The recipe naming what `h` holds at the address in a certificate walk: a
/// single chunk's own recipe, `lookup(map, addr)` for a chunk set (from its
/// map's recipe and the address recipe `addr_r`). `None` when a part is
/// missing.
fn holder_recipe(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    h: &Share,
    addr_r: Option<&Val>,
) -> Option<Val> {
    match (&h.source, addr_r) {
        (ShareSource::Chunk(c), _) => c.recipe().cloned(),
        (ShareSource::Set(Some(map_r)), Some(addr_r)) => {
            Some(Map(kind).read_recipe(ctx, map_r, addr_r))
        }
        (ShareSource::Set(_), _) => None,
    }
}

/// In a certificate walk, the agreement between the named holder `holders[k]`
/// and every later holder also known to hold a positive share: a location has
/// one value. Assumed here, in the walk's graph, under the pc.
///
/// It is not recorded in the certificate: a graft site holds the same slots in
/// its own heap, which ties their values itself (at a read that meets both, or
/// at an exhale that takes from one, see `Heap::consume`).
fn agree_with_named(ctx: &mut VerifyContext<'_>, holders: &[Share], k: usize, pc_lits: &[Lit]) {
    let vk = holders[k].value;
    for h in &holders[k + 1..] {
        if ctx.egraph.find(vk) == ctx.egraph.find(h.value) {
            continue;
        }
        if !h.positive(ctx, pc_lits, Effort::Obligation) {
            continue;
        }
        // Both are known positive here, so only the pc conditions it.
        assume_agree(ctx, vk, h.value, &[], pc_lits);
    }
}
