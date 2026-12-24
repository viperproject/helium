//! Lower a Viper `predicate` to its two VMIR declarations.
//!
//! The first is a function from the arguments to the **location**, the same shape a field
//! lowers to. It knows nothing of what is in the predicate. The second depends on whether
//! the predicate has a body:
//!
//! ```text
//! function P(e0: Ref, e1: Int) -> &[P] P#body@snap @ *
//! resource P#body(e0: Ref, e1: Int) { .. }
//!
//! function opaque(e0: Ref, e1: Int) -> &[opaque] opaque#snap @ *
//! domain opaque#snap
//! ```
//!
//! With a body, that is a [`vmir::Resource`], always self-framed. Only an instruction that
//! names it knows what it holds, and it heads the type of its snapshot, the value of the
//! location. Without a body there is nothing to hold, and the value has an opaque sort. So
//! a `fold`, `unfold` or `unfolding` of it is not merely rejected but unrepresentable, see
//! `pure_exp::lower_pred_call`.
//!
//! `#body` and `#snap` are plain interned names, following the `f#requires` / `f#ensures`
//! convention.

use crate::dhash::HashMap;
use crate::message::Message;
use std::marker::PhantomData;

use lasso::Spur;

use crate::translate::{DeclSlot, Declarator, Definer};
use crate::translate::{Declared, Metaed, TranslationContext, spatial};
use crate::viper::typed;
use crate::vmir;

/// The slots a predicate reserves, both in `declare`, because `alloc_slot` ordering fixes
/// `MemberId` order and hence dump order.
struct PredSlots {
    /// The location function, under the bare name.
    loc: DeclSlot<vmir::Function>,
    contents: Contents,
}

enum Contents {
    /// `{name}#body`
    Body(DeclSlot<vmir::Resource>),
    /// `{name}#snap`
    Opaque(DeclSlot<vmir::Domain>),
}

pub(crate) struct PredicateTranslator<'a, P = Declared> {
    src: &'a typed::Predicate,
    silver_name: Spur,
    slots: PredSlots,
    _p: PhantomData<P>,
}

impl<'a> PredicateTranslator<'a, Declared> {
    /// Reserve the predicate's slots (filled by `define`) and publish its address type. The
    /// address is grouped by the predicate name, and its permission cap is unbounded: that
    /// `Bound::Unbounded` is the only thing distinguishing it from a field's `1/1`
    /// downstream.
    pub(crate) fn declare(
        p: &'a typed::Predicate,
        ctx: &mut TranslationContext<'_>,
        d: &mut impl Declarator,
    ) -> Self {
        let name_str = ctx.interner.resolve(&p.name.0).to_owned();
        let group = d.intern_group(&name_str);
        let (loc_id, loc) = d.alloc_slot::<vmir::Function>(&name_str);
        ctx.name_map.insert(p.name.0, loc_id);
        let (contents, value) = if p.body.is_some() {
            let (id, slot) = d.alloc_slot::<vmir::Resource>(&format!("{name_str}#body"));
            // Only this one is foldable; the missing entry for one without a body is what
            // `lower_pred_call` rejects on.
            ctx.pred_resources.insert(p.name.0, id);
            (Contents::Body(slot), vmir::Type::Snap(id))
        } else {
            let (id, slot) = d.alloc_slot::<vmir::Domain>(&format!("{name_str}#snap"));
            (Contents::Opaque(slot), vmir::Type::domain(id))
        };
        ctx.addr_types.insert(
            p.name.0,
            vmir::Type::addr(group, value, vmir::Bound::Unbounded),
        );
        PredicateTranslator {
            src: p,
            silver_name: p.name.0,
            slots: PredSlots { loc, contents },
            _p: PhantomData,
        }
    }

    /// No `name_map`-dependent metadata to publish.
    pub(crate) fn meta(self, _ctx: &mut TranslationContext<'_>) -> PredicateTranslator<'a, Metaed> {
        PredicateTranslator {
            src: self.src,
            silver_name: self.silver_name,
            slots: self.slots,
            _p: PhantomData,
        }
    }
}

impl PredicateTranslator<'_, Metaed> {
    pub(crate) fn define(
        self,
        ctx: &TranslationContext<'_>,
        definer: &mut impl Definer,
    ) -> Result<(), Message> {
        let p = self.src;
        let params: Vec<vmir::Type> = p.params.iter().map(|pp| ctx.lower_type(&pp.ty)).collect();
        let name_str = ctx.interner.resolve(&self.silver_name).to_owned();
        let name = definer.intern_name(&name_str);
        // The predicate's arguments in, its (unbounded) address out.
        let ret = ctx
            .addr_types
            .get(&self.silver_name)
            .expect("declare publishes every predicate's address type")
            .clone();
        definer.define_function(
            self.slots.loc,
            vmir::Function {
                ty_params: 0.into(),
                name,
                params: vmir::Params::injective(params.clone()),
                ret,
                body: None,
                requires: None,
                ensures: None,
                unique: false,
                opaque: false,
            },
        );
        match self.slots.contents {
            Contents::Body(slot) => {
                let body_exp = p
                    .body
                    .as_ref()
                    .expect("declare took this arm only for a predicate with a body");
                // Self-framed: params occupy `Val::Temp(0..n)`, heaps accumulate
                // from `Empty` starting at `HeapVal::Temp(0)`.
                let mut env: HashMap<Spur, vmir::Val> = HashMap::default();
                for (i, param) in p.params.iter().enumerate() {
                    env.insert(param.name.0, vmir::Val::Temp(i));
                }
                // On error the unfilled slot is simply dropped (no cleanup
                // needed) and the whole `Builder` discarded up the stack.
                let body = spatial::lower_spatial_never(
                    ctx,
                    &env,
                    body_exp,
                    params.len(),
                    vmir::HeapVal::Empty,
                    0,
                    // Predicate body: real permissions, not wildcards.
                    false,
                    None,
                )?;
                let name = definer.intern_name(&format!("{name_str}#body"));
                definer.define_resource(
                    slot,
                    vmir::Resource {
                        name,
                        params,
                        precond: vmir::Precond::SelfFramed,
                        amounts: vmir::Amounts::PerShare,
                        body,
                    },
                );
            }
            Contents::Opaque(snap) => {
                let snap_name = definer.intern_name(&format!("{name_str}#snap"));
                definer.define_domain(
                    snap,
                    vmir::Domain {
                        name: snap_name,
                        ty_params: 0.into(),
                    },
                );
            }
        }
        Ok(())
    }
}
