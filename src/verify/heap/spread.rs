//! The value of a quantified permission that no single held set covers, only
//! all holders of its kind together ([`covered_by_sum`]): a **throwaway** value
//! map. It is the value a frame or take of that demand returns and is never
//! stored on a holder, since no single holder holds what it describes.
//!
//! Its values are a definition over the holders it reads,
//!
//! ```text
//! lookup(F(cs), at) == ite(h_1(at), v_1(at),
//!                      ite(h_2(at), v_2(at), … v_n(at)))
//! ```
//!
//! where `cs` lists every holder's arguments, `h_j(at)` says that holder `j`
//! holds something at `at`, and `v_j(at)` is its value there:
//! - a chunk set: `0 <` what it was given ([`amount`](super::amount), presence
//!   included), and `lookup(map_j, at)`;
//! - a single chunk at `a`: `at == a` and [`ChunkPerm::is_held`], and its value.
//!
//! The first of them that was given something names the value. Once something was taken of the
//! kind, the one that came in last is the first: where the location is held, that has its value
//! (`heap::view`). Before that every one has it. The definition is consistent for any
//! arguments, so it belongs to the function
//! ([`FuncRegistry::spread_definitions`]): a certificate only names the map
//! `F(cs)`, and gets the definition where it is used. Presences carry
//! no recipe, so with one of them the map has none. None of them occurs in a
//! certificate walk, which only produces and frames, and where every presence is
//! empty.
//!
//! [`FuncRegistry::spread_definitions`]: crate::verify::func_registry::FuncRegistry::spread_definitions
//! [`ChunkPerm::is_held`]: super::ChunkPerm::is_held
//! [`covered_by_sum`]: super::quantified_permissions::covered_by_sum

use crate::verify::egraph::Id;
use std::rc::Rc;

use crate::dhash::HashMap;
use crate::verify::context::VerifyContext;
use crate::verify::error::VerifyError;
use crate::verify::heap::amount::{
    Builder, E, application, assume_definition, push_recipe, types_of,
};
use crate::verify::heap::cond::Lit;
use crate::verify::heap::interface::Value;
use crate::verify::heap::{Heap, LocationKind, Valued};
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, TermHead};
use crate::vmir::{BinOp, Type, Val};

/// The functions and quantifiers minted for amounts and spread maps: one
/// amount function per set body (keyed by its inverses, which fix it), one map
/// function per holder layout, one recipe per fact shape
/// ([`Builder::assume_forall`]).
#[derive(Default)]
pub(crate) struct SpreadFns {
    pub(super) amounts: HashMap<Rc<[FuncId]>, (FuncId, RecipeId)>,
    maps: HashMap<(LocationKind, Vec<AxiomInst>, Val, Vec<Type>), FuncId>,
    pub(super) facts: HashMap<(Vec<AxiomInst>, Val, Vec<usize>), RecipeId>,
}

/// The value of a demand that all holders of `kind` in `heap` cover together
/// under `pc`. Every holder is described exactly ([`super::amount`]), so there
/// is always one, except for a demand nothing holds any of: it names no
/// location, so its values are never read, and they are a fresh map.
pub(super) fn spread_value(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    pc: &[Lit],
) -> Result<Value, VerifyError> {
    let mut b = Builder::new(kind);
    let mut entries: Vec<(Valued, E, E)> = Vec::new();
    for set in heap.qp_chunks_of(kind) {
        if set.presence_within(ctx, pc).is_none() {
            continue;
        }
        let held = b.set_positive(ctx, set, pc)?;
        let map = b.arg(ctx, set.value_map.id, set.value_map.recipe.clone());
        let value = b.lookup(ctx, map);
        entries.push((set.valued(), held, value));
    }
    for c in heap.chunks_of(kind) {
        // The recipe is that of the bare amount.
        assert!(
            ctx.recipe.is_none() || c.presence().is_empty(),
            "a chunk of a certificate walk is held under a condition"
        );
        let (addr_r, positive_r) = c
            .held_recipe()
            .map(|r| (r.addr.clone(), r.positive.clone()))
            .unzip();
        let positive = c.gated_perm(ctx).is_held(ctx);
        let positive = b.arg(ctx, positive, positive_r);
        let addr = b.arg(ctx, c.addr, addr_r);
        let value = b.arg(ctx, c.value().id, c.recipe().cloned());
        let is_at = Builder::bin(BinOp::Eq, addr, b.at());
        let held = Builder::and(is_at, positive);
        entries.push((c.valued(), held, value));
    }
    if !heap.takes_of(kind).is_empty() {
        entries.sort_by_key(|&(valued, ..)| std::cmp::Reverse(valued));
    }
    let Some((.., last)) = entries.last() else {
        let map_ty = Type::ValueMap(Box::new(kind.addr_type()));
        let rb = ctx.recipe.as_mut();
        let recipe = rb.map(|rb| rb.emit_unspecified(ctx.alloc, map_ty.clone()));
        let id = ctx.fresh_symbolic_value(map_ty);
        return Ok(Value { id, recipe });
    };
    // Where no holder holds `at` the value is never read: the last one's.
    let mut chosen = last.clone();
    for (_, held, v) in entries.into_iter().rev() {
        chosen = Builder::ite(held, v, chosen);
    }

    let args = b.args();
    let params = types_of(ctx, &args);
    let map_fn = map_function(ctx, kind, &b, &chosen, params);
    for (def, of) in ctx.alloc.spread_definitions(map_fn).to_vec() {
        let caps: Vec<Id> = of.iter().map(|&i| args[i]).collect();
        assume_definition(ctx, def, &caps);
    }
    let id = ctx.add(Symbolic::FuncApp(map_fn, Box::new([]), args.into()));
    let recipe = ctx.recipe.as_mut().zip(b.arg_recipes()).map(|(rb, args)| {
        rb.emit(AxiomPure::App {
            func: map_fn,
            type_args: Vec::new(),
            args,
        })
    });
    Ok(Value { id, recipe })
}

/// The map function of a holder layout and its definition (see the module
/// docs), minted on first use. The layout is the definition's steps over the
/// arguments, typed by `params`.
fn map_function(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    b: &Builder,
    chosen: &E,
    params: Vec<Type>,
) -> FuncId {
    let (mut steps, vals) = b.emit(std::slice::from_ref(chosen));
    let chosen = vals[0].clone();
    let key = (
        kind.clone(),
        steps.insts.clone(),
        chosen.clone(),
        params.clone(),
    );
    if let Some(&found) = ctx.alloc.spread_fns.maps.get(&key) {
        return found;
    }
    let n_caps = params.len();
    let loc_ty = kind.addr_type();
    let map_ty = Type::ValueMap(Box::new(loc_ty.clone()));
    let map_fn = ctx.alloc.spread_map(params, map_ty);
    let lookup = ctx.alloc.value_map(kind).lookup;
    let map = steps.push(AxiomPure::App {
        func: map_fn,
        type_args: Vec::new(),
        args: (0..n_caps).map(Val::Temp).collect(),
    });
    let value = steps.push(AxiomPure::App {
        func: lookup,
        type_args: Vec::new(),
        args: vec![map, Val::Temp(n_caps)],
    });
    let res = steps.push(AxiomPure::Binary(BinOp::Eq, value, chosen));
    let trigger = PreparedTerm::App {
        head: TermHead::Func {
            func: lookup,
            type_args: Box::new([]),
        },
        args: vec![
            application(map_fn, (0..n_caps).map(PreparedTerm::Capture)),
            PreparedTerm::Bound(0),
        ],
    };
    let def = push_recipe(ctx, n_caps, &loc_ty, vec![vec![trigger]], steps.insts, res);
    let mut definitions = b.defs().to_vec();
    definitions.push((def, (0..n_caps).collect()));
    ctx.alloc.define_spread_map(map_fn, definitions);
    ctx.alloc.spread_fns.maps.insert(key, map_fn);
    map_fn
}
