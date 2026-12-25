//! Consuming a single location. The take itself is `view::Shares::take`.
//!
//! A consume is handed an address and an amount, never a value: it hands back the
//! value of what it took, resolved from the holders there (see
//! `view::Shares::value`). Reading a value before the consume — off whichever
//! chunk happens to match on ground — took it from a chunk that may hold nothing
//! on this path, and binding it to the holders equated a stale value with the
//! location's (`failing/value_from_chunk_without_permission/`).

use super::*;
use crate::verify::egraph::Id;
use crate::verify::{
    context::{Effort, VerifyContext},
    error::VerifyError,
    heap::interface::Value,
    heap::{ChunkPerm, Heap, LocationKind},
    viz::{dump_perm_enabled, dump_term},
};
use crate::vmir::Polarity;

/// What a take at one location asks for.
#[derive(Clone, Copy)]
pub(in crate::verify::heap) struct Demand {
    /// So much has to be held.
    pub(in crate::verify::heap) needed: ChunkPerm,
    /// So much leaves (`Heap::taken_of`).
    pub(in crate::verify::heap) taken: ChunkPerm,
}

/// Take `demand` at `addr` from `heap`: the heap after, and the value of what was taken, which
/// is `value` if that was worked out before.
///
/// The chunk that is at the address, on ground or else on the path, is asked first. If it has
/// enough by itself, it has less after. Else everybody has to have it together, and the take is
/// recorded.
pub(in crate::verify::heap) fn heap_subtract(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    addr: Id,
    demand: Demand,
    value: Option<Value>,
    pc_lits: &[(Id, Polarity)],
) -> Result<(Heap, Value), VerifyError> {
    // Every step pairs `addr` with the group's chunks by class, so it reads the group
    // as consolidated (one chunk per class), not as it came in.
    let (mut held, mut there) = find_chunk_consolidated(ctx, heap, kind, addr, true);
    if there.is_none() {
        // Often nothing is demanded either. That is asked first: the saturation is dear.
        let nobody = held.view(pc_lits).outright(ctx, kind, addr, None);
        if let Some(taken) = nobody.take(ctx, &held, demand, None, Effort::Probe) {
            return Ok(taken);
        }
        // The address of a `&mut` reborrow passed to a call meets the held chunk's only
        // after the full rule set runs.
        ctx.saturate();
        (held, there) = find_chunk_consolidated(ctx, heap, kind, addr, true);
    }
    let heap = &held;
    let view = heap.view(pc_lits);
    // `y == x` on the path is no equality on ground. Elsewhere the chunk gives nothing.
    let there = there.map(|chunk| (chunk, demand)).or_else(|| {
        let chunk = chunk_under_pc(ctx, heap.chunks_of(kind), addr, pc_lits)?;
        let on_path = heap.in_front(ctx, pc_lits, None);
        let taken = ChunkPerm::gate(ctx, &on_path, demand.taken);
        Some((chunk.clone(), Demand { taken, ..demand }))
    });
    if let Some((chunk, demand)) = there {
        let alone = view.outright(ctx, kind, addr, Some(&chunk));
        // Without the quantifiers, since with them Z3 cannot refute that it has enough.
        let effort = Effort::QuantifierFree;
        if let Some(taken) = alone.take(ctx, heap, demand, value.clone(), effort) {
            return Ok(taken);
        }
    }
    let everybody = view.all_shares(ctx, kind, addr);
    let taken = everybody.take(ctx, heap, demand, value, Effort::Obligation);
    taken.ok_or_else(|| {
        trace_miss(ctx, heap, kind, addr, demand.needed);
        VerifyError::InsufficientPermission
    })
}

/// Diagnostic for a take that failed: what was demanded, and every single chunk of its
/// kind. The addresses with `HELIUM_TRACE_MISS`, the amounts too with `HELIUM_DUMP_PERM`.
fn trace_miss(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    addr: Id,
    needed: ChunkPerm,
) {
    let amounts = dump_perm_enabled();
    if !amounts && std::env::var_os("HELIUM_TRACE_MISS").is_none() {
        return;
    }
    let held = heap.chunks_of(kind).iter();
    let held = held.map(|c| ("held", c.addr, c.gated_perm(ctx)));
    let all: Vec<_> = std::iter::once(("demanded", addr, needed))
        .chain(held)
        .collect();
    eprintln!("[miss] group {:?}, {} held", kind.group, all.len() - 1);
    for (what, addr, perm) in all {
        eprintln!("{what} addr:\n{}", dump_term(ctx, addr, 40));
        if amounts {
            let perm = perm.to_id();
            eprintln!("{what} perm:\n{}", dump_term(ctx, perm, 64));
        }
    }
}
