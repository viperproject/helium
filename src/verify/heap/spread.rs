//! The value of a quantified permission that no single held set covers, only
//! all holders of its kind together ([`covered_by_sum`]): a **throwaway** value
//! map. It is the value a frame or take of that demand returns and is never
//! stored on a holder, since no single holder holds what it describes.
//!
//! Its values are a definition over the holders it reads,
//!
//! ```text
//! lookup(F(cs), at) == ite(0 < a_1(at), v_1(at),
//!                      ite(0 < a_2(at), v_2(at), … v_n(at)))
//! ```
//!
//! where `cs` lists every holder's arguments, `a_j(at)` is what holder `j`
//! holds at `at` and `v_j(at)` its value there:
//! - a chunk set's exact amount ([`amount`](super::amount), presence and
//!   debits included) and `lookup(map_j, at)`;
//! - a single chunk at `a`, `ite(at == a, p, 0)` and its value.
//!
//! The first holder that holds a positive amount names the value: every one
//! that does holds the location's value. The definition is consistent for any
//! arguments, so a certificate states it too, over its own recipes
//! ([`crate::verify::cert::RecipeBuilder::record_definition`]), and names the
//! map `F(cs)` there. Presences, debits and chunks carry no recipe, so with
//! one of them the map has none. None of them occurs in a certificate walk,
//! which only produces and frames, and where every presence is empty.
//!
//! [`covered_by_sum`]: super::quantified_permissions::covered_by_sum

use crate::verify::egraph::Id;
use std::rc::Rc;

use crate::dhash::HashMap;
use crate::verify::context::VerifyContext;
use crate::verify::error::VerifyError;
use crate::verify::heap::amount::{Builder, E, application, push_recipe, types_of};
use crate::verify::heap::cond::Lit;
use crate::verify::heap::interface::Value;
use crate::verify::heap::{Heap, LocationKind};
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, TermHead};
use crate::vmir::{BinOp, Type, Val};

/// The functions and quantifiers minted for amounts and spread maps: one
/// amount function per set body (keyed by its inverses and wildcard function,
/// which fix it), one map function per holder layout, one recipe per fact
/// shape ([`Builder::assume_forall`]).
#[derive(Default)]
pub(crate) struct SpreadFns {
    pub(super) amounts: HashMap<(Rc<[FuncId]>, Option<FuncId>), (FuncId, RecipeId)>,
    maps: HashMap<(LocationKind, Vec<AxiomInst>, Val, Vec<Type>), (FuncId, RecipeId)>,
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
    let mut entries: Vec<(E, E)> = Vec::new();
    for set in heap.qp_chunks_of(kind) {
        if set.presence_within(ctx, pc).is_none() {
            continue;
        }
        let held = b.set_positive(ctx, set, pc)?;
        let map = b.arg(ctx, set.value_map.id, set.value_map.recipe.clone());
        let value = b.lookup(ctx, map);
        entries.push((held, value));
    }
    for c in heap.chunks_of(kind) {
        let perm = c.gated_perm(ctx).to_id(ctx);
        let perm = b.arg(ctx, perm, None);
        let addr = b.arg(ctx, c.addr, None);
        let value = b.arg(ctx, c.value().id, None);
        let is_at = Builder::bin(BinOp::Eq, addr, b.at());
        let held = Builder::and(is_at, Builder::positive(perm));
        entries.push((held, value));
    }
    let Some((_, last)) = entries.last() else {
        let map_ty = Type::ValueMap(Box::new(kind.addr_type()));
        return Ok(Value::plain(ctx.fresh_symbolic_value(map_ty)));
    };
    // Where no holder holds `at` the value is never read: the last one's.
    let mut chosen = last.clone();
    for (held, v) in entries.into_iter().rev() {
        chosen = Builder::ite(held, v, chosen);
    }

    let args = b.args();
    let params = types_of(ctx, &args).expect("a spread map's arguments have inferable types");
    let (map_fn, map_def) = map_function(ctx, kind, &b, &chosen, params);
    for (def, idx) in b.defs() {
        let caps: Vec<Id> = idx.iter().map(|&i| args[i]).collect();
        crate::verify::heap::amount::assume_definition(ctx, *def, &caps);
    }
    crate::verify::heap::amount::assume_definition(ctx, map_def, &args);
    let id = ctx.add(Symbolic::FuncApp(map_fn, Box::new([]), args.into()));

    let recipe = match (ctx.recipe.is_some(), b.arg_recipes()) {
        (true, Some(arg_r)) => {
            let rb = ctx.recipe.as_mut().expect("in a certificate walk");
            for (def, idx) in b.defs() {
                let caps = idx.iter().map(|&i| arg_r[i].clone()).collect();
                let fact = rb.emit_forall(*def, Vec::new(), caps);
                rb.record_definition(fact);
            }
            let fact = rb.emit_forall(map_def, Vec::new(), arg_r.clone());
            rb.record_definition(fact);
            Some(rb.emit(AxiomPure::App {
                func: map_fn,
                type_args: Vec::new(),
                args: arg_r,
            }))
        }
        _ => None,
    };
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
) -> (FuncId, RecipeId) {
    let (mut steps, vals) = b.emit(std::slice::from_ref(chosen));
    let chosen = vals[0].clone();
    let key = (
        kind.clone(),
        steps.insts.clone(),
        chosen.clone(),
        params.clone(),
    );
    if let Some(&found) = ctx.spread_fns.maps.get(&key) {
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
    let groups = vec![vec![trigger]];
    let def = push_recipe(ctx, n_caps, &loc_ty, groups, steps.insts, res, None);
    ctx.spread_fns.maps.insert(key, (map_fn, def));
    (map_fn, def)
}
