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
//! share of it: a chunk drained to zero on some path (a pc-gated debit leaves
//! `1 - (b ? 1 : 0)`, which does not fold away) stays in the heap with the value
//! it had. So no value is read off a holder directly. [`Shares::value`]
//! resolves the location's value from the shares it was asked of, each value
//! counting only where its share is positive, and [`Shares::take`] hands back
//! the value of what it took, resolved the same way; a consume is never handed a
//! value to bind. A [`Shares`] also carries the pc of the [`View`] it came from,
//! and every fact it states is stated under that pc: the holders exist only on
//! paths where it holds.

use crate::verify::context::VerifyContext;
use crate::verify::error::VerifyError;
use crate::verify::heap::agree::assume_agree;
use crate::verify::heap::algebra::{
    chunk_share_at, chunk_under_pc, gate_amount_by_pc, perm_add, perm_sub, perm_sub_aligned,
    prove_perm_positive, prove_sufficient, prove_sufficient_aligned,
};
use crate::verify::heap::cond::{Cube, Lit};
use crate::verify::heap::interface::{ReadRecipe, Value};
use crate::verify::heap::quantified_permissions::qp_perm_at;
use crate::verify::heap::value::Map;
use crate::verify::heap::{
    Chunk, ChunkPerm, Handover, HandoverId, Heap, LocationKind, QuantChunk, Restored, Shape, Taken,
};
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
    Chunk(egg::Id),
    Set(usize),
}

/// What one holder holds at an address (see [`View::shares`]).
#[derive(Clone)]
pub(super) struct Share {
    /// Its amount at the address, gated by everything that conditions it: what
    /// it contributes to the location's total.
    pub(super) perm: ChunkPerm,
    /// What it can give up where it sits at the address: its amount as it
    /// counts under the pc, without the address gate (`when` gates the debit
    /// instead).
    hold: ChunkPerm,
    /// The condition under which this holder sits at the address: empty when it
    /// does outright, else an address equality, its presence, or the pc it
    /// aliases under. A debit from it and an agreement with it hold only there.
    when: Cube,
    pub(super) value: egg::Id,
    /// What is already settled about `perm` being positive here, so that
    /// [`Share::positive`] does not ask again (see [`Positivity`]).
    positivity: Positivity,
    source: ShareSource,
    pub(super) at: HolderAt,
}

/// Whether a [`Share`]'s amount is positive under the pc of its [`Shares`],
/// as far as it has been asked.
///
/// A positivity proof that cannot be discharged by the e-graph falls through to
/// the block scratch and Z3, and only successes are memoized there. A read
/// that tried the sole chunk and failed would otherwise ask the very same
/// question of the same chunk once more in [`Shares::value`] (through the
/// address-gated amount [`chunk_share_at`] builds, which the memo cannot
/// match), paying the whole fallback chain twice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Positivity {
    /// Not asked yet: [`Share::positive`] proves it.
    Open,
    /// Known positive: the sole chunk a read resolved to, or the one holder a
    /// take of a positive amount proved covers it.
    Proven,
    /// Already asked under this pc and not proven. Treated as not positive:
    /// every use of [`Share::positive`] then only gives up on this holder
    /// (another holder names the value, or an agreement is not assumed), which
    /// loses at most completeness, never soundness.
    Unproven,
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
    /// under the pc ([`chunk_under_pc`]: on ground, else in a probe that assumes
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
        addr: egg::Id,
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
            if prove_perm_positive(ctx, &perm, self.pc) {
                let hold = c.perm_under(ctx, self.pc);
                let mut share = chunk_share(c, perm, hold, when);
                share.positivity = Positivity::Proven;
                return Ok(Shares {
                    kind: kind.clone(),
                    shares: vec![share],
                    pc: self.pc.to_vec(),
                    sole: true,
                });
            }
            // Not proven: the same chunk is among the holders below, and its
            // share there is positive exactly where `perm` is. It sits at
            // `addr` under the pc, so the address gate `chunk_share_at` may
            // add holds there. Asking again would repeat the failed proof.
            let at = HolderAt::Chunk(c.addr);
            let mut shares = self.all_shares(ctx, kind, addr)?;
            for s in shares.shares.iter_mut().filter(|s| s.at == at) {
                s.positivity = Positivity::Unproven;
            }
            return Ok(shares);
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
        addr: egg::Id,
    ) -> Shares {
        let mut shares = Vec::new();
        for c in self.heap.chunks_of(kind) {
            if let Some((perm, when)) = chunk_share_at(ctx, c, addr, self.pc) {
                let hold = c.perm_under(ctx, self.pc);
                shares.push(chunk_share(c, perm, hold, when));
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
        addr: egg::Id,
    ) -> Result<Shares, VerifyError> {
        let set = &self.heap.qp_chunks_of(kind)[i];
        Ok(Shares {
            kind: kind.clone(),
            shares: vec![set_share(ctx, kind, set, i, addr)?],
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
        addr: egg::Id,
    ) -> Result<Shares, VerifyError> {
        let mut shares = self.point_shares(ctx, kind, addr);
        for (i, set) in self.heap.qp_chunks_of(kind).iter().enumerate() {
            shares.shares.push(set_share(ctx, kind, set, i, addr)?);
        }
        Ok(shares)
    }

    /// [`View::all_shares`] for a question about **amounts only** (a total, a
    /// greedy split): the sets' values are not defined at `addr`, so no
    /// restored map or handover is assumed. A `Taken::Share` debit evaluates
    /// its heap through this at every lookup; defining values there recursed
    /// through every handover's `from` set and its own debits per lookup.
    pub(super) fn all_amounts(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: egg::Id,
    ) -> Result<Shares, VerifyError> {
        let mut shares = self.point_shares(ctx, kind, addr);
        for (i, set) in self.heap.qp_chunks_of(kind).iter().enumerate() {
            shares.shares.push(set_amount(ctx, kind, set, i, addr)?);
        }
        Ok(shares)
    }
}

fn chunk_share(c: &Chunk, perm: ChunkPerm, hold: ChunkPerm, when: Cube) -> Share {
    Share {
        perm,
        hold,
        when,
        value: c.stored_value(),
        positivity: Positivity::Open,
        source: ShareSource::Chunk(c.clone()),
        at: HolderAt::Chunk(c.addr),
    }
}

/// What the chunk set `set` (number `i`) holds at `addr`: its amount there and
/// `lookup(map, addr)`. Assumes the definitions of its restored maps and its
/// handovers there.
fn set_share(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    set: &QuantChunk,
    i: usize,
    addr: egg::Id,
) -> Result<Share, VerifyError> {
    set_share_seen(
        ctx,
        kind,
        set,
        i,
        addr,
        &mut crate::dhash::HashSet::default(),
    )
}

/// [`set_share`], with the handovers already assumed at `addr` in `seen`: a
/// handover reads its `from` set through this, whose own handovers may share
/// entries with the reader's (copies of one set), so each is assumed once.
fn set_share_seen(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    set: &QuantChunk,
    i: usize,
    addr: egg::Id,
    seen: &mut crate::dhash::HashSet<HandoverId>,
) -> Result<Share, VerifyError> {
    for r in set.restored.iter() {
        define_restored(ctx, kind, r, addr)?;
    }
    for h in set.handovers.iter() {
        define_handover(ctx, kind, h, addr, seen)?;
    }
    set_amount(ctx, kind, set, i, addr)
}

/// What the chunk set `set` (number `i`) holds at `addr`, with its value named
/// `lookup(map, addr)` but not defined there (see [`View::all_amounts`]).
fn set_amount(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    set: &QuantChunk,
    i: usize,
    addr: egg::Id,
) -> Result<Share, VerifyError> {
    let value = Map(kind).read_at(ctx, set.value_map.id, addr);
    let perm = qp_perm_at(ctx, set, addr)?;
    Ok(Share {
        hold: perm.clone(),
        perm,
        when: Cube::empty(),
        value,
        positivity: Positivity::Open,
        source: ShareSource::Set(set.value_map.recipe.clone()),
        at: HolderAt::Set(i),
    })
}

/// Assume what the restored map `rest.map` reads at `addr`, and the agreement
/// of its two maps there under the give-back's pc (see [`Restored`]).
fn define_restored(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    rest: &Restored,
    addr: egg::Id,
) -> Result<(), VerifyError> {
    let region = qp_perm_at(ctx, &rest.region, addr)?.to_id(ctx);
    let kept = qp_perm_at(ctx, &rest.kept, addr)?.to_id(ctx);
    let inside = expr!(ctx, (0 / 1) < r { region });
    let [read, new, old] = [rest.map, rest.new, rest.old].map(|m| Map(kind).read_at(ctx, m, addr));
    let value = ctx.add(Symbolic::Ite([inside, new, old]));
    let fact = expr!(ctx, { read } == { value });
    ctx.assume_guarded(fact, std::iter::empty());
    // Where the set given back to held a share too, the values did not change,
    // on the path that reached the give-back.
    assume_agree(ctx, new, old, &[kept, region], &rest.pc);
    Ok(())
}

/// Assume the handover `h` at `addr` (see [`Handover`]): where `h.from` and
/// `h.kept` both held a positive share just before the exhale, under its pc,
/// `kept`'s map reads `from`'s value. `from` is read as a set of its own, so
/// its restored maps and handovers are defined there too; `kept`'s are a
/// prefix of the reader's, which defines them itself.
fn define_handover(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    h: &Handover,
    addr: egg::Id,
    seen: &mut crate::dhash::HashSet<HandoverId>,
) -> Result<(), VerifyError> {
    if !seen.insert(h.id) {
        return Ok(());
    }
    let from = set_share_seen(ctx, kind, &h.from, 0, addr, seen)?;
    let from_perm = from.perm.to_id(ctx);
    let kept_perm = qp_perm_at(ctx, &h.kept, addr)?.to_id(ctx);
    let kept = Map(kind).read_at(ctx, h.kept.value_map.id, addr);
    assume_agree(ctx, kept, from.value, &[from_perm, kept_perm], &h.pc);
    Ok(())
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
            shares: vec![chunk_share(c, perm.clone(), perm, Cube::empty())],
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
                chunk_share(c, perm.clone(), perm, when.clone())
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
    /// (see [`Handover`] for the quantified counterpart).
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
    /// - **Otherwise** — the total is proven to cover `needed`, per leaf (a holder
    ///   present on one arm only contributes a branch on its literal, and each leaf
    ///   is discharged with it in the pc: flattening to one goal was the whole of
    ///   the `&mut`-reborrow incompleteness). The debit is then **distributed**
    ///   greedily, in order: each holder gives `min(it holds, still needed)` gated
    ///   by its `when`, and the demand is retired by that gated amount, so a
    ///   holder that does not sit at the address gives up nothing and retires
    ///   nothing. No holder is merged — where `when` fails the locations are
    ///   distinct. Distributing (rather than parking the debit on one holder)
    ///   drives every holder to its true remainder, so a later consume needs no
    ///   second alias probe.
    ///
    /// The value is [`Shares::value`] of these holders, resolved *before* the
    /// debit: each holder's value counts only where its share is positive, under
    /// the pc. A holder that sits at the address but is empty on this path (a
    /// pc-gated debit's residue) contributes nothing, so its stale value never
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
        addr: egg::Id,
        needed: &ChunkPerm,
    ) -> Result<(Heap, Value), VerifyError> {
        let kind = &self.kind;
        let pc = &self.pc[..];
        if let [s] = &self.shares[..]
            && s.when.is_empty()
        {
            if !prove_sufficient_aligned(ctx, &s.hold, needed, pc) {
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
        let total = self.total(ctx);
        if !prove_sufficient(ctx, &total, needed, pc) {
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
        let mut out = out;
        let mut remaining = needed;
        for s in &self.shares {
            let hold = s.hold.to_id(ctx);
            // `min(hold, remaining)` — a symbolic hold needs the `ite`; concrete
            // fractions fold it away.
            let take = expr!(ctx, if ({hold} <r {remaining}) then {hold} else {remaining});
            let gated = gate_amount_by_pc(ctx, take, &s.when);
            // Retired by what was actually taken, the **gated** amount: a holder
            // whose `when` fails gives up nothing, and must retire nothing.
            remaining = ctx.add(Symbolic::Binary(BinOp::SubR, [remaining, gated]));
            out = match &s.source {
                ShareSource::Chunk(c) => {
                    let rest = c.map_perm(|held| perm_sub(ctx, held, gated));
                    with_remainder(ctx, out, kind, rest)
                }
                ShareSource::Set(_) => {
                    let what = Taken::Single {
                        addr,
                        perm: ChunkPerm::leaf(gated),
                    };
                    take_from_set(ctx, out, kind, s.at, what)
                }
            };
        }
        Ok((out, value))
    }

    /// Take a `wildcard` share at `addr` from the one chunk set these shares
    /// are ([`View::set_shares`]), held there outright. The rule is the one
    /// `debit_wildcard` applies to a single chunk, per arm of the demand
    /// ([`wildcard_debit`]): where something is demanded the set must hold a
    /// positive amount, and a fresh `d` leaves it, `0 < d` (from its minting)
    /// and `d < held` (assumed there), so what stays is positive and smaller.
    /// It is recorded as a debit at `addr` ([`Taken::Single`]), which
    /// [`qp_perm_at`] subtracts from then on.
    ///
    /// `Err(InsufficientPermission)` when the set is not shown to hold a
    /// positive amount where one is demanded; `Unimplemented` for a share with
    /// a `when` (none today, see below).
    pub(super) fn take_wildcard(
        &self,
        ctx: &mut VerifyContext<'_>,
        out: Heap,
        addr: egg::Id,
        needed: &ChunkPerm,
    ) -> Result<(Heap, Value), VerifyError> {
        let [s] = &self.shares[..] else {
            unreachable!("a wildcard take asks one chunk set at a time")
        };
        debug_assert!(matches!(s.source, ShareSource::Set(_)));
        // A set's condition, its address gate and its debits are all inside
        // its amount (`qp_perm_at`), so its share has no `when` today. Checked
        // at run time anyway: a debit taken without its `when` would take
        // where the holder does not sit.
        if !s.when.is_empty() {
            unreachable!("a set is never held conditionally")
        }
        let mut pc = self.pc.clone();
        let debit = wildcard_debit(ctx, &s.hold, needed, &mut pc)?;
        if matches!(debit, ChunkPerm::Zero) {
            return Ok((out, self.resolve(ctx, None)));
        }
        let mut covered = self.clone_shares();
        if debit.as_leaf().is_some() {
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
    /// reusing what [`View::shares`] decided: a sole chunk was proven positive,
    /// and a lone share whose proof already failed is not asked again (its
    /// address-gated amount is positive exactly where the failed one is).
    pub(super) fn frames(&self, ctx: &mut VerifyContext<'_>) -> bool {
        match &self.shares[..] {
            [] => false,
            _ if self.sole => true,
            [s] if s.positivity == Positivity::Unproven => false,
            _ => {
                let total = self.total(ctx);
                prove_perm_positive(ctx, &total, &self.pc)
            }
        }
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, Share> {
        self.shares.iter()
    }

    /// The sum of the shares: everything held at the address.
    pub(super) fn total(&self, ctx: &mut VerifyContext<'_>) -> ChunkPerm {
        let mut total = ChunkPerm::Zero;
        for s in &self.shares {
            total = perm_add(ctx, &total, &s.perm);
        }
        total
    }

    /// Split `demand` greedily over the shares, in order: each gives
    /// `min(what it holds, what is still needed)`, so the takes sum to the
    /// demand wherever the holders hold enough. One take per share.
    pub(super) fn greedy_takes(
        &self,
        ctx: &mut VerifyContext<'_>,
        demand: egg::Id,
    ) -> Vec<egg::Id> {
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
        let k = holders.iter().position(|h| h.positive(ctx, pc_lits))?;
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
    /// Whether this share is positive under `pc`: known, or proven per leaf;
    /// not asked again when it already failed (see [`Positivity`]).
    fn positive(&self, ctx: &mut VerifyContext<'_>, pc: &[Lit]) -> bool {
        match self.positivity {
            Positivity::Proven => true,
            Positivity::Unproven => false,
            Positivity::Open => prove_perm_positive(ctx, &self.perm, pc),
        }
    }
}

/// What a `wildcard` demand `needed` takes from a holder that holds `held`,
/// walking the demand's branches with their literals pushed onto `pc`: nothing
/// on an arm where the demand is provably not positive; elsewhere a fresh
/// `d` with `d < held` assumed under the arm's pc, after proving `0 < held`
/// there. The debits keep the demand's branch structure, so a guarded
/// `exhale b ==> acc(x.f, wildcard)` takes only where `b` holds.
fn wildcard_debit(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    needed: &ChunkPerm,
    pc: &mut Vec<Lit>,
) -> Result<ChunkPerm, VerifyError> {
    match needed.shape() {
        Shape::Zero => Ok(ChunkPerm::Zero),
        Shape::Leaf { id, .. } => {
            let nonpos = expr!(ctx, not((0 / 1) < r { id }));
            if ctx.prove_under_pc(nonpos, pc) {
                return Ok(ChunkPerm::Zero);
            }
            if !prove_perm_positive(ctx, held, pc) {
                return Err(VerifyError::InsufficientPermission);
            }
            let held = held.to_id(ctx);
            let d = ctx.fresh_wildcard();
            let below = expr!(ctx, { d } < r { held });
            ctx.assume_all_guarded([below], pc);
            Ok(ChunkPerm::wild_leaf(d))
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
            ctx.egraph[ctx.egraph.find(id)].data.known(),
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
/// under the pc. The value is the first holder's whose share is known positive,
/// behind an `ite` on each holder before it that may be positive; fresh when no
/// holder is known positive.
fn value_at(ctx: &mut VerifyContext<'_>, holders: &[Share], ty: &Type, pc_lits: &[Lit]) -> egg::Id {
    let perms = assume_pairwise(ctx, holders, pc_lits);
    let positive: Vec<egg::Id> = perms
        .iter()
        .map(|&p| expr!(ctx, (0 / 1) < r { p }))
        .collect();
    let known = holders.iter().position(|h| h.positive(ctx, pc_lits));
    let (mut value, upto) = match known {
        Some(k) => (holders[k].value, k),
        None => (ctx.fresh_symbolic_value(ty.clone()), holders.len()),
    };
    for i in (0..upto).rev() {
        value = ctx.add(Symbolic::Ite([positive[i], holders[i].value, value]));
    }
    value
}

/// For every two `holders`, `pc ∧ 0 < p_i ∧ 0 < p_j ⇒ v_i == v_j`. Returns the
/// holders' amounts as ids, in order.
fn assume_pairwise(
    ctx: &mut VerifyContext<'_>,
    holders: &[Share],
    pc_lits: &[Lit],
) -> Vec<egg::Id> {
    let perms: Vec<egg::Id> = holders.iter().map(|h| h.perm.to_id(ctx)).collect();
    for i in 0..holders.len() {
        for j in i + 1..holders.len() {
            let (vi, vj) = (holders[i].value, holders[j].value);
            assume_agree(ctx, vi, vj, &[perms[j], perms[i]], pc_lits);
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
        if !h.positive(ctx, pc_lits) {
            continue;
        }
        // Both are known positive here, so only the pc conditions it.
        assume_agree(ctx, vk, h.value, &[], pc_lits);
    }
}
