//! Who sits at an address: where each chunk of a group does, and which one does under a path condition.

use crate::verify::egraph::{EGraph, FALSE, Id, TRUE};
use crate::verify::{
    context::VerifyContext,
    heap::{Chunk, Cube, cond::Lit},
    lang::Symbolic,
};
use crate::vmir::{BinOp, Polarity};

/// Where the single chunk `c`, being held, sits at `addr`, as far as the graph has decided it:
/// everywhere, or where the address equality holds. `None` when it contributes nothing there:
/// it is held elsewhere, or not on the path.
pub(in crate::verify::heap) fn where_at(
    ctx: &mut VerifyContext<'_>,
    c: &Chunk,
    addr: Id,
    pc_lits: &[Lit],
) -> Option<Cube> {
    // Ground match: no address gate at all (and no `Eq` node minted).
    if ctx.egraph.find(c.addr) == ctx.egraph.find(addr) {
        return Some(Cube::empty());
    }
    // Disproven aliasing contributes nothing.
    if known_apart(&ctx.egraph, c.addr, addr) {
        return None;
    }
    let eq = expr!(ctx, { c.addr } == { addr });
    c.presence_within(ctx, pc_lits)?;
    Some(Cube::from(vec![(eq, Polarity::Positive)]))
}

/// Whether the graph knows that two addresses differ. Either order may have been stated, and the
/// rule for the other one not have run yet.
pub(in crate::verify::heap) fn known_apart(graph: &EGraph, a: Id, b: Id) -> bool {
    [[a, b], [b, a]].into_iter().any(|sides| {
        let same = graph.lookup(&Symbolic::Binary(BinOp::Eq, sides));
        same.is_some_and(|same| graph.truth(same) == Some(false))
    })
}

/// Resolve which of `chunks` sits at address `addr`, consulting aliasing
/// that may only hold under the path condition `pc_lits`.
///
/// Fast path (what normal framing hits): a canonical match in the **live**
/// graph — the address `add`ed for the read is congruent to a held chunk's
/// address. Zero extra cost, no clone.
///
/// Slow path (a miss, and only then): clone, assume the path condition, and
/// saturate. An assumed `x == y` merges `x` and `y`, congruence then merges
/// `f(x)` and `f(y)`, so the chunk `acc(x.f)` answers a read of `y.f` — which is
/// what lets a predicate body like `acc(x.f) && x == y && y.f == 10` frame its
/// `y.f` deref.
///
/// The returned chunk's `perm`/`value` ids are live-graph ids (the probe never
/// touches live state), so they are valid to discharge obligations over.
pub(in crate::verify::heap) fn chunk_under_pc<'c>(
    ctx: &mut VerifyContext<'_>,
    chunks: &'c [Chunk],
    addr: Id,
    pc_lits: &[(Id, Polarity)],
) -> Option<&'c Chunk> {
    let canon = ctx.egraph.find(addr);
    if let Some(c) = chunks.iter().find(|c| ctx.egraph.find(c.addr) == canon) {
        return Some(c);
    }
    // No unconditional match. Aliasing under the path condition can only help
    // if there is one; a truly-unheld location stays a miss.
    if pc_lits.is_empty() {
        return None;
    }
    let mut probe = ctx.egraph.scratch_clone();
    for (id, pol) in pc_lits {
        let want_true = matches!(pol, Polarity::Positive);
        // An unsatisfiable path condition makes every read vacuous — leave
        // the resolution to the (vacuous-pc) obligation check, don't invent
        // a chunk here.
        if probe.truth(*id) == Some(!want_true) {
            return None;
        }
        probe.union(*id, if want_true { TRUE } else { FALSE });
    }
    ctx.run_probe(&mut probe);
    let canon = probe.find(addr);
    chunks.iter().find(move |c| probe.find(c.addr) == canon)
}

/// `at ? amount : otherwise`.
pub(in crate::verify::heap) fn amount_where(
    ctx: &mut VerifyContext<'_>,
    at: &[Lit],
    amount: Id,
    otherwise: Id,
) -> Id {
    at.iter().fold(amount, |amount, &(lit, polarity)| {
        let arms = match polarity {
            Polarity::Positive => [lit, amount, otherwise],
            Polarity::Negative => [lit, otherwise, amount],
        };
        ctx.add(Symbolic::Ite(arms))
    })
}
