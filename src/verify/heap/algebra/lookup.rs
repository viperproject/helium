//! Who sits at an address: a chunk's share there, the summary over a group, and the chunks a path condition makes alias it.

use crate::verify::egraph::{FALSE, Id, TRUE};
use crate::verify::{
    context::{Effort, VerifyContext},
    heap::{Chunk, ChunkPerm, Cube},
    lang::Symbolic,
};
use crate::vmir::{Literal, Polarity};

/// What the single chunk `c` contributes at `addr`: its gated amount there and
/// the cube that contribution is conditional on (empty on a ground match, the
/// chunk's guard when the equality holds wherever it is held, else the address
/// equality itself). `None` when it provably contributes nothing (aliasing
/// disproven, or its guard contradicts the pc). One summand of
/// the Σ-ite summary (`View::point_shares`).
pub(in crate::verify::heap) fn chunk_share_at(
    ctx: &mut VerifyContext<'_>,
    c: &Chunk,
    addr: Id,
    pc_lits: &[(Id, Polarity)],
) -> Option<(ChunkPerm, Cube)> {
    let canon = ctx.egraph.find(addr);
    let held = c.gated_perm(ctx);
    // Ground match: no address gate at all (and no `Eq` node minted).
    let share: (ChunkPerm, Cube) = if ctx.egraph.find(c.addr) == canon {
        (held, Cube::empty())
    } else {
        let eq = expr!(ctx, { c.addr } == { addr });
        // Disproven aliasing contributes nothing — skip before minting the gate.
        if ctx.egraph.truth(eq) == Some(false) {
            return None;
        }
        // Equal wherever this chunk is held: no address gate, and the
        // condition on the contribution is the guard `held` already carries.
        let presence = c.presence_within(ctx, pc_lits)?;
        // A probe: on `false` the share is gated by the equality instead.
        if !c.presence().is_empty()
            && ctx.prove_under_pc(
                eq,
                &presence,
                Effort::Probe,
                crate::verify::origin::Obligation::AliasEq,
            )
        {
            (held, c.presence().clone())
        } else {
            // Structural, not folded into the term. Gating the amount as
            // `ite(eq, held, 0)` collapses the whole summary to one flat
            // leaf, and the proof about the sum then has no arms to see:
            // sufficiency has to be shown against
            // `ite(a==c, p, 0) + ite(b==c, q, 0)` with every alias gate
            // still open. Kept as a gate, an arm that covers the demand
            // alone is settled structurally (`perm::unsettled`).
            let cube = vec![(eq, Polarity::Positive)];
            (
                ChunkPerm::select(ctx, eq, held, ChunkPerm::Zero),
                Cube::from(cube),
            )
        }
    };
    Some(share)
}

/// Resolve which of `chunks` sits at address `addr`, consulting aliasing
/// that may only hold under the path condition `pc_lits`.
///
/// Fast path (what normal framing hits): a canonical match in the **live**
/// graph — the address `add`ed for the read is congruent to a held chunk's
/// address. Zero extra cost, no clone.
///
/// Slow path (a miss, and only then): a chunk that aliases `addr` under the path
/// condition ([`pc_alias_partners`]). An assumed `x == y` makes `f(x)` and `f(y)`
/// congruent, so the chunk `acc(x.f)` answers a read of `y.f`, which is what lets a
/// predicate body like `acc(x.f) && x == y && y.f == 10` frame its `y.f` deref.
/// Any of several will do: the caller asks all holders if this one is not positive.
///
/// The returned chunk's `perm`/`value` ids are live-graph ids, so they are valid to
/// discharge obligations over.
pub(in crate::verify::heap) fn chunk_under_pc<'c>(
    ctx: &mut VerifyContext<'_>,
    chunks: &'c [Chunk],
    addr: Id,
    pc_lits: &[(Id, Polarity)],
) -> Option<&'c Chunk> {
    let canon = ctx.egraph.find(addr);
    let on_ground = chunks.iter().find(|c| ctx.egraph.find(c.addr) == canon);
    on_ground.or_else(|| {
        let partners = pc_alias_partners(ctx, chunks, addr, pc_lits);
        chunks.iter().find(|c| partners.contains(&c.addr))
    })
}

/// The chunks that alias `addr` **only under `pc_lits`** — pc-equal but not
/// ground-equal. A take may draw on them (invariant 7), and a read that finds nothing
/// on ground looks among them: at a state where the pc holds they are the *same*
/// location as `addr`, so their fractions add, while on ground they stay distinct and
/// must not be merged. Returns their addresses (stable keys into the heap group),
/// every one of them: a take needs the sum.
pub(super) fn pc_alias_partners(
    ctx: &mut VerifyContext<'_>,
    chunks: &[Chunk],
    addr: Id,
    pc_lits: &[(Id, Polarity)],
) -> Vec<Id> {
    if pc_lits.is_empty() {
        return Vec::new();
    }
    // Inside a method block the answer is already sitting in the block scratch: it is
    // ground with this block's cube assumed, and saturated at most once per change.
    // Reading the coincidence off it costs a `find` per chunk, where the
    // clone+saturate below is a full probe on every call.
    //
    // Only when the instruction's pc *is* the block cube: a wider pc would ask the
    // scratch about literals it never assumed.
    if ctx.cube_matches(pc_lits)
        && let Some(partners) =
            ctx.scratch_alias_partners(addr, &chunks.iter().map(|c| c.addr).collect::<Vec<_>>())
    {
        return partners;
    }
    let ground = ctx.egraph.find(addr);
    let mut probe = ctx.egraph.scratch_clone();
    for (id, pol) in pc_lits {
        let want_true = matches!(pol, Polarity::Positive);
        // Unsatisfiable pc: the take or read is vacuous, so inventing partners would
        // only mask that — leave it to the (vacuous-pc) obligation check.
        if probe.truth(*id) == Some(!want_true) {
            return Vec::new();
        }
        probe.union(*id, if want_true { TRUE } else { FALSE });
    }
    ctx.run_probe(&mut probe);
    let canon = probe.find(addr);
    chunks
        .iter()
        .filter(|c| probe.find(c.addr) == canon && ctx.egraph.find(c.addr) != ground)
        .map(|c| c.addr)
        .collect()
}

/// Gate a permission amount by a path condition: `pc ? amount : 0`. The ground
/// heap records a pc-alias consume as a **guarded** debit (invariant 7) — the
/// full amount comes off the demanded chunk where the pc holds, and nothing comes
/// off where it does not (there the chunks are distinct and nothing was given up).
/// `Shares::take` leaves out the literals that hold wherever the chunk is read.
pub(in crate::verify::heap) fn gate_amount_by_pc(
    ctx: &mut VerifyContext<'_>,
    amount: Id,
    pc_lits: &[(Id, Polarity)],
) -> Id {
    let zero = ctx.add(Symbolic::Lit(Literal::Real(num::BigInt::from(0).into())));
    pc_lits.iter().fold(amount, |acc, (lit, pol)| {
        let arms = if matches!(pol, Polarity::Positive) {
            [*lit, acc, zero]
        } else {
            [*lit, zero, acc]
        };
        ctx.add(Symbolic::Ite(arms))
    })
}
