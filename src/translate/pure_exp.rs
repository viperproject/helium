//! Lower `typed::TypedPureExp<Ext>` into VMIR `PureInst` chains.

use crate::dhash::HashMap;
use crate::viper::annotations::InstDepth;

use lasso::Spur;

use crate::translate::sink::{PcKind, Sink};
use crate::translate::{TranslationContext, TranslationError};
use crate::viper::typed;
use crate::vmir::{
    self, CollKind, CollOp, FALSE, HeapInst, HeapVal, Literal, MapOp, MultisetOp, Polarity,
    PureInst, ResourceCall, SeqOp, SetOp, TRUE, Val,
};

/// Earlier heap states an `old(...)` expression can read from, in a method
/// body. `baseline` is the post-requires-inhale heap (target of unlabeled
/// `old`); `labeled` maps each `label L` to the heap captured at that point.
pub(crate) struct OldHeaps<'a> {
    pub baseline: HeapVal,
    pub labeled: &'a HashMap<Spur, HeapVal>,
}

/// Heaps a pure expression reads from. `value` is used by field derefs and
/// heap-dependent functions; `perm` is used by `perm(loc)`. They differ only on
/// `exhale`, where value reads use the pre-exhale heap but `perm` tracks the
/// running (subtracted) heap; elsewhere both are the same heap. `old`, when
/// present, lets `old(...)` reach back to earlier heap states (method bodies
/// only); `None` outside a method body.
#[derive(Clone, Copy)]
pub(crate) struct HeapCtx<'a> {
    pub value: HeapVal,
    pub perm: HeapVal,
    pub old: Option<&'a OldHeaps<'a>>,
    /// Set while lowering a `forall` body (pure or a quantified permission's).
    /// The body keeps the host's heaps: a field read lowers to a `Deref` of an
    /// enclosing heap, and a heap-dependent call to a frame-only `exhale` of it,
    /// which the verifier resolves per binding before the body is compiled into
    /// a recipe (a recipe is rebuilt inside a rewrite rule, which can neither
    /// read the symbolic heap nor discharge an obligation). It gates the
    /// constructs that cannot be resolved that way yet: `unfolding` and `perm`.
    pub in_quantifier: bool,
}

impl<'a> HeapCtx<'a> {
    /// Both reads from `heap`, with `old` reachable (method-body lowering).
    pub(crate) fn same_with_old(heap: HeapVal, old: &'a OldHeaps<'a>) -> Self {
        Self {
            value: heap,
            perm: heap,
            old: Some(old),
            in_quantifier: false,
        }
    }
}

/// Emit a desugared `unfold acc(P(args), pe)`: the slot-level consume that hands
/// back the predicate's snapshot, then the resource-level produce bound to it.
///
/// ```text
/// h1, e1 : Option<Snap(P)> := h0 - acc(P@loc(args), pe)
/// h2                       := h1 inhale P(args) pe with e1
/// ```
///
/// The order is forced by permission accounting, not by the boolean: the
/// predicate chunk must be gone before its body's slots are produced, or a
/// self-referential predicate would briefly hold both. `Sub` and `Add` carry no
/// boolean at all, so the body's facts land only on the resource op -- assumed
/// here, asserted on the `fold` side -- which is why neither ordering can
/// produce a boolean the other instruction was supposed to have justified.
pub(crate) fn emit_unfold_pair(
    b: &TranslationContext<'_>,
    sink: &mut Sink,
    base: HeapVal,
    name: Spur,
    call: ResourceCall,
    perm: vmir::PermVal,
) -> HeapVal {
    // The predicate's address: an ordinary application of its own id, typed
    // `&[group] Snap(P) @ unbounded` (see `resource::lower_resource_addr`).
    let group = b.group_tag(name);
    let addr_ty = vmir::Type::addr(
        group,
        vmir::Type::Snap(call.resource),
        vmir::Bound::Unbounded,
    );
    let addr = sink.emit_pure(
        addr_ty,
        PureInst::FunctionCall(vmir::FunctionCall {
            function: call.resource,
            type_args: Vec::new(),
            args: call.args.clone().into(),
            // A predicate `@addr`, not a Viper `function`: nothing to unfold.
            export: false,
        }),
    );
    let (h_sub, opt) = sink.emit_sub_yielding(base, addr, perm.clone());
    // The seam, named rather than implicit: `Sub` yields `Option<Snap(P)>`
    // because it discovers whether anything was there; the resource produce needs
    // a plain `Snap(P)`.
    let snap = sink.emit_pure(vmir::Type::Snap(call.resource), PureInst::OptionUnwrap(opt));
    sink.emit_resource_inhale(h_sub, call, perm, vmir::Bind::Bound(snap))
}

/// Emit a desugared `fold acc(P(args), pe)`: the resource-level consume that
/// asserts the body and hands back its snapshot, then the slot-level produce
/// bound to it.
///
/// ```text
/// h1, e1 : Snap(P) := h0 exhale P(args) pe
/// h2               := h1 + acc(P@loc(args), pe) with e1
/// ```
///
/// The mirror of [`emit_unfold_pair`], and the ordering is forced the same way:
/// the field chunks must be consumed before the predicate chunk is added, so a
/// self-referential predicate never briefly holds both. No `unwrap` seam here --
/// `Exhale`'s yield and `Add`'s bind are both plain, because a consume of a
/// resource at `perm > 0` cannot come up empty.
pub(crate) fn emit_fold_pair(
    b: &TranslationContext<'_>,
    sink: &mut Sink,
    base: HeapVal,
    name: Spur,
    call: ResourceCall,
    perm: vmir::PermVal,
) -> HeapVal {
    let group = b.group_tag(name);
    let addr_ty = vmir::Type::addr(
        group,
        vmir::Type::Snap(call.resource),
        vmir::Bound::Unbounded,
    );
    let addr = sink.emit_pure(
        addr_ty,
        PureInst::FunctionCall(vmir::FunctionCall {
            function: call.resource,
            type_args: Vec::new(),
            args: call.args.clone().into(),
            // A predicate `@addr`, not a Viper `function`: nothing to unfold.
            export: false,
        }),
    );
    let (h_ex, snap) = sink.emit_resource_exhale(base, call, perm.clone());
    sink.emit_heap_guarded(vmir::HeapInst::Add {
        base: h_ex,
        loc: addr,
        perm,
        bind: vmir::Bind::Bound(snap),
    })
}

/// Lower a predicate-with-perm (`P(args)` + permission) into a self-framed
/// `ResourceCall` plus the permission (a source `wildcard` → [`PermVal::Wildcard`],
/// otherwise the amount through the read-only policy — see [`Sink::perm_amount`];
/// **not** pc-gated — the caller gates). Shared by `unfolding` expressions and
/// method-body `fold`/`unfold` statements.
pub(crate) fn lower_pred_call<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    pwp: &typed::PredicateWithPerm<Ext>,
) -> Result<(ResourceCall, vmir::PermVal), TranslationError> {
    let name = pwp.pred_call.name.0;
    if !b.name_map.contains_key(&name) {
        return Err(TranslationError::UnknownIdent(
            b.interner.resolve(&name).to_string(),
        ));
    }
    // Only a *concrete* predicate has a `Resource` id. An abstract one is a
    // `Function` + `Domain` pair, so the miss here is the whole abstractness
    // test — there is no `ResourceCall` to build.
    let pred_id = *b.pred_resources.get(&name).ok_or_else(|| {
        TranslationError::AbstractPredicateNotFoldable(b.interner.resolve(&name).to_string())
    })?;
    let mut args = Vec::with_capacity(pwp.pred_call.args.len());
    for a in &pwp.pred_call.args {
        args.push(lower(b, env, sink, hctx, a)?);
    }
    let perm = if crate::translate::spatial::is_wildcard(&pwp.perm) {
        vmir::PermVal::Wildcard
    } else {
        let perm_val = lower_perm(b, env, sink, hctx, &pwp.perm)?;
        sink.perm_amount(perm_val)
    };
    let call = ResourceCall {
        resource: pred_id,
        args,
    };
    Ok((call, perm))
}

/// Lower a permission amount. The typechecker makes every amount a `Perm`
/// (`acc(loc, Perm)`, promoting `Int` subterms of `*` and `/`), and the
/// untyped e-graph relies on it: an `Int` amount would meet `Real` operators.
pub(crate) fn lower_perm<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    perm: &typed::TypedPureExp<Ext>,
) -> Result<Val, TranslationError> {
    let ty = b.lower_type(&perm.ty);
    assert!(
        ty == vmir::Type::Real,
        "permission amount typed {ty:?}, not Perm: the typechecker must impose Perm"
    );
    lower(b, env, sink, hctx, perm)
}

/// Evaluate the binding once, before a spatial body can change the heap.
pub(super) fn bind_let<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    binder: typed::Ident,
    value: &typed::TypedPureExp<Ext>,
) -> Result<HashMap<Spur, Val>, TranslationError> {
    let val = lower(b, env, sink, hctx, value)?;
    let mut inner = env.clone();
    inner.insert(binder.0, val);
    Ok(inner)
}

pub(crate) fn lower<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    exp: &typed::TypedPureExp<Ext>,
) -> Result<Val, TranslationError> {
    use typed::PureExpKind as P;
    let ty = b.lower_type(&exp.ty);
    match &*exp.exp {
        P::Ident(id) => env
            .get(&id.0)
            .cloned()
            .ok_or_else(|| TranslationError::UnknownIdent(b.interner.resolve(&id.0).to_string())),
        P::Const(lit) => {
            let lit = lower_literal(lit)?;
            // An Int literal used in a Real (permission) context becomes the
            // equivalent Real literal directly — no `real(..)` cast needed.
            match lit {
                Literal::Int(n) if ty == vmir::Type::Real => {
                    Ok(Val::Literal(Literal::Real(num::BigRational::from(n))))
                }
                _ => Ok(Val::Literal(lit)),
            }
        }
        P::Unary(op, x) => {
            let v = lower(b, env, sink, hctx, x)?;
            match op {
                // !v  =  v ? false : true
                typed::UnOp::Not => Ok(sink.emit_pure(ty, PureInst::Ternary(v, FALSE, TRUE))),
                // -v  =  0 - v
                typed::UnOp::Neg => Ok(sink.emit_pure(
                    ty.clone(),
                    PureInst::Binary(vmir::BinOp::sub(&ty), zero_literal(&ty), v),
                )),
                // A sequence's length, a set's, a map's or a multiset's
                // cardinality.
                typed::UnOp::Cardinality => {
                    let (kind, tys) = coll_tys(b, &x.ty);
                    Ok(sink.emit_pure(ty, PureInst::coll(tys, CollOp::size(kind), vec![v])))
                }
            }
        }
        P::Binary(op, l, r) => lower_binary(b, env, sink, hctx, ty, op, l, r),
        P::Ternary { if_, then, else_ } => {
            let c = lower(b, env, sink, hctx, if_)?;
            let t = sink.with_cond(c.clone(), Polarity::Positive, PcKind::Branch, |sink| {
                lower(b, env, sink, hctx, then)
            })?;
            let e = sink.with_cond(c.clone(), Polarity::Negative, PcKind::Branch, |sink| {
                lower(b, env, sink, hctx, else_)
            })?;
            Ok(sink.emit_pure(ty, PureInst::Ternary(c, t, e)))
        }
        // A domain function call (pure, heap-free). Its type arguments
        // instantiate the domain parameters its signature mentions, recovered
        // from the actual argument / result types.
        P::DomainFunctionCall(call) => {
            let mut args = Vec::with_capacity(call.args.len());
            for a in &call.args {
                args.push(lower(b, env, sink, hctx, a)?);
            }
            let function = *b.name_map.get(&call.name.0).ok_or_else(|| {
                TranslationError::UnknownIdent(b.interner.resolve(&call.name.0).to_string())
            })?;
            let type_args = domain_call_type_args(b, function, &call.args, &ty);
            Ok(sink.emit_pure(
                ty,
                PureInst::FunctionCall(vmir::FunctionCall {
                    function,
                    type_args,
                    args: args.into(),
                    // A domain function: no body recipe, no precondition token.
                    export: false,
                }),
            ))
        }
        // A constructor lowers to the semantic `AdtCons`; its type arguments are
        // its result type (`exp.ty`), the variant index from `ctor_variant`.
        P::AdtConstructor(call) => {
            let mut args = Vec::with_capacity(call.args.len());
            for a in &call.args {
                args.push(lower(b, env, sink, hctx, a)?);
            }
            let &(adt_spur, variant) = b.adt.ctor_variant.get(&call.name.0).ok_or_else(|| {
                TranslationError::UnknownIdent(b.interner.resolve(&call.name.0).to_string())
            })?;
            let adt = b.name_map[&adt_spur];
            let type_args = adt_type_args(b, &exp.ty);
            Ok(sink.emit_pure(
                ty,
                PureInst::AdtCons {
                    adt,
                    type_args,
                    variant,
                    args,
                },
            ))
        }
        P::LetIn { binder, value, exp } => {
            let inner = bind_let(b, env, sink, hctx, *binder, value)?;
            lower(b, &inner, sink, hctx, exp)
        }
        P::AdtDestructor(base, field) => {
            // `e.f` ⇒ `AdtProj{adt, variant, field}(e)`. The verifier's
            // projection reduction folds it when `e` is a known constructor.
            // Type args come from the scrutinee's type (`base.ty`).
            let type_args = adt_type_args(b, &base.ty);
            let base_v = lower(b, env, sink, hctx, base)?;
            let (adt, variant, field) = dtor_projection(b, &base.ty, field)?;
            Ok(sink.emit_pure(
                ty,
                PureInst::AdtProj {
                    adt,
                    type_args,
                    variant,
                    field,
                    base: base_v,
                },
            ))
        }
        P::SeqLit(value) => {
            let Some((CollKind::Seq, [elem_ty])) = ty.as_coll() else {
                panic!("sequence literal of type {ty}");
            };
            let elem_ty = elem_ty.clone();
            let elems = value
                .iter()
                .map(|v| lower(b, env, sink, hctx, v))
                .collect::<Result<Vec<_>, _>>()?;
            // As Silicon does: `Seq(a, b, c)` is `Seq(a) ++ (Seq(b) ++ Seq(c))`.
            let singletons: Vec<Val> = elems
                .into_iter()
                .map(|elem| {
                    let elem_ty = elem_ty.clone();
                    let kind = CollKind::Seq;
                    sink.emit_pure(
                        ty.clone(),
                        PureInst::CollLit {
                            kind,
                            elem_ty,
                            elem,
                        },
                    )
                })
                .collect();
            let concat = singletons.into_iter().rev().reduce(|tail, head| {
                sink.emit_pure(
                    ty.clone(),
                    PureInst::coll([elem_ty.clone()], SeqOp::Concat, vec![head, tail]),
                )
            });
            Ok(concat.unwrap_or_else(|| {
                sink.emit_pure(ty, PureInst::coll([elem_ty], SeqOp::Empty, vec![]))
            }))
        }
        P::SetLit(value) | P::MultisetLit(value) => {
            let Some((kind @ (CollKind::Set | CollKind::Multiset), [elem_ty])) = ty.as_coll()
            else {
                panic!("set or multiset literal of type {ty}");
            };
            let elem_ty = elem_ty.clone();
            let elems = value
                .iter()
                .map(|v| lower(b, env, sink, hctx, v))
                .collect::<Result<Vec<_>, _>>()?;
            // As Silicon does: `Set(a, b, c)` is `Set(a)` with `b`, then `c`,
            // added (`Set_unionone`), and a multiset literal likewise
            // (`Multiset_unionone`).
            let mut elems = elems.into_iter();
            let Some(first) = elems.next() else {
                return Ok(
                    sink.emit_pure(ty, PureInst::coll([elem_ty], CollOp::empty(kind), vec![]))
                );
            };
            let unit = sink.emit_pure(
                ty.clone(),
                PureInst::CollLit {
                    kind,
                    elem_ty: elem_ty.clone(),
                    elem: first,
                },
            );
            Ok(elems.fold(unit, |set, elem| {
                sink.emit_pure(
                    ty.clone(),
                    PureInst::coll([elem_ty.clone()], add_one(kind), vec![set, elem]),
                )
            }))
        }
        P::SeqIndex(seq, op) => {
            use typed::SeqIndexOp as I;
            let elem_ty = seq_elem(b, &seq.ty);
            let s = lower(b, env, sink, hctx, seq)?;
            match op {
                // `s[i]` and `s[i := v]` need `0 <= i < |s|`, checked like a
                // divisor in the current value heap.
                I::Index(i) => {
                    let i = lower(b, env, sink, hctx, i)?;
                    Ok(sink.with_heap(hctx.value, |sink| {
                        sink.emit_pure_guarded(
                            ty,
                            PureInst::coll([elem_ty], SeqOp::Index, vec![s, i]),
                        )
                    }))
                }
                I::Update(i, v) => {
                    let i = lower(b, env, sink, hctx, i)?;
                    let v = lower(b, env, sink, hctx, v)?;
                    Ok(sink.with_heap(hctx.value, |sink| {
                        sink.emit_pure_guarded(
                            ty,
                            PureInst::coll([elem_ty], SeqOp::Update, vec![s, i, v]),
                        )
                    }))
                }
                // Total: Viper clamps the bounds.
                I::Take(n) => {
                    let n = lower(b, env, sink, hctx, n)?;
                    Ok(sink.emit_pure(ty, PureInst::coll([elem_ty], SeqOp::Take, vec![s, n])))
                }
                I::Drop(n) => {
                    let n = lower(b, env, sink, hctx, n)?;
                    Ok(sink.emit_pure(ty, PureInst::coll([elem_ty], SeqOp::Drop, vec![s, n])))
                }
                // `s[a..z]` is `s[..z][a..]`, the same shape as in a trigger.
                I::Slice(a, z) => {
                    let a = lower(b, env, sink, hctx, a)?;
                    let z = lower(b, env, sink, hctx, z)?;
                    let taken = sink.emit_pure(
                        ty.clone(),
                        PureInst::coll([elem_ty.clone()], SeqOp::Take, vec![s, z]),
                    );
                    Ok(sink.emit_pure(ty, PureInst::coll([elem_ty], SeqOp::Drop, vec![taken, a])))
                }
            }
        }
        // As Silicon does: `Map(k1 := v1, k2 := v2)` is `Map()[k1 := v1][k2 := v2]`,
        // so a repeated key keeps its last value.
        P::MapLit(entries) => {
            let (_, tys) = coll_tys(b, &exp.ty);
            let entries = entries
                .iter()
                .map(|(k, v)| Ok((lower(b, env, sink, hctx, k)?, lower(b, env, sink, hctx, v)?)))
                .collect::<Result<Vec<_>, TranslationError>>()?;
            let empty = sink.emit_pure(
                ty.clone(),
                PureInst::coll(tys.clone(), MapOp::Empty, vec![]),
            );
            Ok(entries.into_iter().fold(empty, |m, (k, v)| {
                sink.emit_pure(
                    ty.clone(),
                    PureInst::coll(tys.clone(), MapOp::Update, vec![m, k, v]),
                )
            }))
        }
        P::MapIndex(map, op) => {
            use typed::MapIndexOp as I;
            let (_, tys) = coll_tys(b, &map.ty);
            let m = lower(b, env, sink, hctx, map)?;
            match op {
                // `m[k]` needs `k in m`, checked like a divisor in the current
                // value heap.
                I::Lookup(k) => {
                    let k = lower(b, env, sink, hctx, k)?;
                    Ok(sink.with_heap(hctx.value, |sink| {
                        sink.emit_pure_guarded(ty, PureInst::coll(tys, MapOp::Lookup, vec![m, k]))
                    }))
                }
                // Total: an update adds the key if it is new.
                I::Update(k, v) => {
                    let k = lower(b, env, sink, hctx, k)?;
                    let v = lower(b, env, sink, hctx, v)?;
                    Ok(sink.emit_pure(ty, PureInst::coll(tys, MapOp::Update, vec![m, k, v])))
                }
            }
        }
        P::MapDomain(map) | P::MapRange(map) => {
            let op = if matches!(&*exp.exp, P::MapDomain(_)) {
                MapOp::Domain
            } else {
                MapOp::Range
            };
            let (_, tys) = coll_tys(b, &map.ty);
            let m = lower(b, env, sink, hctx, map)?;
            Ok(sink.emit_pure(ty, PureInst::coll(tys, op, vec![m])))
        }
        P::AdtDiscriminator(base, variant) => {
            // `e.is<Ctor>` ⇒ the `Bool` tester `AdtIs{adt, variant}(e)`. The
            // verifier's `is` reduction folds it to a literal from `e`'s variant
            // set; `variant-narrow` shrinks that set once a tester is decided.
            // Type args come from the scrutinee's type (`base.ty`).
            let type_args = adt_type_args(b, &base.ty);
            let base_v = lower(b, env, sink, hctx, base)?;
            let &(adt_spur, variant) = b.adt.ctor_variant.get(&variant.0).ok_or_else(|| {
                TranslationError::UnknownIdent(b.interner.resolve(&variant.0).to_string())
            })?;
            Ok(sink.emit_pure(
                vmir::Type::Bool,
                PureInst::AdtIs {
                    adt: b.name_map[&adt_spur],
                    type_args,
                    variant,
                    base: base_v,
                },
            ))
        }
        P::Ext(ext) => Ext::lower_ext(b, env, sink, hctx, ty, ext),
    }
}

/// The type arguments of an ADT/domain-typed expression — its head's type
/// parameters at this use site. `Domain(_, args)` → lower each; any other type
/// (a non-generic / non-ADT result) → empty.
/// The `(adt id, variant, field)` that destructor `field` projects on a
/// receiver of type `base_ty`. The receiver's ADT is part of the key: several
/// ADTs may declare a field of the same name.
fn dtor_projection(
    b: &TranslationContext<'_>,
    base_ty: &typed::Type,
    field: &typed::Ident,
) -> Result<(vmir::MemberId, usize, usize), TranslationError> {
    let typed::Type::Domain(adt, _) = base_ty else {
        return Err(TranslationError::UnknownIdent(
            b.interner.resolve(&field.0).to_string(),
        ));
    };
    b.adt
        .dtor_sem
        .get(&(adt.0, field.0))
        .copied()
        .ok_or_else(|| TranslationError::UnknownIdent(b.interner.resolve(&field.0).to_string()))
}

/// The type arguments of a call to `function`: the instantiation of the generic
/// parameters its signature mentions (`Generic(k)` ↦ `k`-th entry), found by
/// matching the signature against the actual argument types and the result type
/// `ret`. Empty for a callee with no recorded domain signature (a Viper
/// function) or a ground signature.
fn domain_call_type_args<Ext>(
    b: &TranslationContext<'_>,
    function: vmir::MemberId,
    args: &[typed::TypedPureExp<Ext>],
    ret: &vmir::Type,
) -> Vec<vmir::Type> {
    let Some(sig) = b.domain_fn_sigs.get(&function) else {
        return Vec::new();
    };
    let mut bound: Vec<Option<vmir::Type>> = vec![None; sig.ty_params];
    for (param, arg) in sig.params.iter().zip(args) {
        assert!(
            param.match_generics(&b.lower_type(&arg.ty), &mut bound),
            "typecheck guarantees domain call arguments match the signature"
        );
    }
    assert!(
        sig.ret.match_generics(ret, &mut bound),
        "typecheck guarantees a domain call's result matches the signature"
    );
    bound
        .into_iter()
        .map(|t| t.expect("every generic of a signature occurs in it, so a call binds it"))
        .collect()
}

fn adt_type_args(b: &TranslationContext<'_>, ty: &typed::Type) -> Vec<vmir::Type> {
    match ty {
        typed::Type::Domain(_, args) => args.iter().map(|t| b.lower_type(t)).collect(),
        _ => Vec::new(),
    }
}

/// The single fold kept during lowering: a division of literals in a `Real`
/// (permission) context becomes one `Real` fraction literal, so `1/2` is a
/// literal rather than a `real(1) / real(2)` division. No other arithmetic is
/// folded — e.g. `1/2 + 1/3` stays a real addition for the e-graph to handle.
fn fold_real_div(op: &typed::BinOp, l: &Literal, r: &Literal, ty: &vmir::Type) -> Option<Literal> {
    use num::BigRational;
    if !matches!(op, typed::BinOp::Div) || *ty != vmir::Type::Real {
        return None;
    }
    let rat = |lit: &Literal| -> Option<BigRational> {
        match lit {
            Literal::Int(n) => Some(BigRational::from(n.clone())),
            Literal::Real(x) => Some(x.clone()),
            _ => None,
        }
    };
    Some(Literal::Real(rat(l)? / rat(r)?))
}

/// Wrap `v` in `real(..)` when an `Int` operand is used where a `Real` is
/// expected, keeping every operation's e-graph operands homogeneous.
fn real_cast_if(sink: &mut Sink, v: Val, operand_ty: &vmir::Type, target_ty: &vmir::Type) -> Val {
    if *target_ty == vmir::Type::Real && *operand_ty == vmir::Type::Int {
        sink.emit_pure(vmir::Type::Real, PureInst::RealCast(v))
    } else {
        v
    }
}

fn lower_binary<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    ty: vmir::Type,
    op: &typed::BinOp,
    l: &typed::TypedPureExp<Ext>,
    r: &typed::TypedPureExp<Ext>,
) -> Result<Val, TranslationError> {
    use typed::BinOp as B;
    use vmir::BinOp as V;
    let lv = lower(b, env, sink, hctx, l)?;
    // Short-circuiting boolean ops only evaluate `r` on the path where `l`
    // takes the guarding value, so `r` is lowered under that guard.
    match op {
        B::And => {
            // l && r  =  l ? r : false
            let rv = sink.with_cond(lv.clone(), Polarity::Positive, PcKind::Branch, |sink| {
                lower(b, env, sink, hctx, r)
            })?;
            return Ok(sink.emit_pure(ty, PureInst::Ternary(lv, rv, FALSE)));
        }
        B::Or => {
            // l || r  =  l ? true : r
            let rv = sink.with_cond(lv.clone(), Polarity::Negative, PcKind::Branch, |sink| {
                lower(b, env, sink, hctx, r)
            })?;
            return Ok(sink.emit_pure(ty, PureInst::Ternary(lv, TRUE, rv)));
        }
        B::Implies => {
            // l ==> r  =  l ? r : true
            let rv = sink.with_cond(lv.clone(), Polarity::Positive, PcKind::Branch, |sink| {
                lower(b, env, sink, hctx, r)
            })?;
            return Ok(sink.emit_pure(ty, PureInst::Ternary(lv, rv, TRUE)));
        }
        _ => {}
    }
    // Strict ops: both operands always evaluate, so `r` is lowered under the
    // outer path condition unchanged.
    let rv = lower(b, env, sink, hctx, r)?;
    // Only fold a literal division in a `Real` context to its fraction (`1/2`);
    // all other literal arithmetic stays symbolic for the e-graph.
    if let (Val::Literal(la), Val::Literal(lb)) = (&lv, &rv) {
        if let Some(folded) = fold_real_div(op, la, lb, &ty) {
            return Ok(Val::Literal(folded));
        }
    }
    // Homogenize: a `Real`-result arithmetic op with an `Int` operand gets that
    // operand wrapped in `real(..)` so the e-graph operands share a type.
    let lty = b.lower_type(&l.ty);
    let lv = real_cast_if(sink, lv, &lty, &ty);
    let rv = real_cast_if(sink, rv, &b.lower_type(&r.ty), &ty);
    // Operand sort for the sort-tagged operators. An arithmetic op's result type
    // *is* its operand sort (that is what the casts above just established), but
    // a comparison produces `Bool`, so its sort comes from an operand instead —
    // either one, since the typechecker equates the two
    // (`viper::typecheck`, `Lt | Le | Gt | Ge` imposes `lk.equate_with(rk)`).
    let cmp = &lty;
    // `l == r`: over collections, the kind's typed equality.
    let eq_of = |lv, rv| match &lty {
        vmir::Type::Coll(kind, tys) => {
            PureInst::coll(tys.clone(), vmir::CollOp::eq(*kind), vec![lv, rv])
        }
        _ => PureInst::Binary(V::Eq, lv, rv),
    };
    Ok(match op {
        B::Plus => sink.emit_pure(ty.clone(), PureInst::Binary(V::add(&ty), lv, rv)),
        B::Minus => sink.emit_pure(ty.clone(), PureInst::Binary(V::sub(&ty), lv, rv)),
        B::Mult => sink.emit_pure(ty.clone(), PureInst::Binary(V::mul(&ty), lv, rv)),
        // The divisor≠0 obligation is checked in the current value heap.
        // `IntDiv` (`\`) collapses into the `Int` VMIR division: `\`'s operands
        // are `Int` by type checking, so it lands on the same variant `/` does
        // over integers.
        B::Div | B::IntDiv => sink.with_heap(hctx.value, |sink| {
            sink.emit_pure_guarded(ty.clone(), PureInst::Binary(V::div(&ty), lv, rv))
        }),
        B::Mod => sink.with_heap(hctx.value, |sink| {
            sink.emit_pure_guarded(ty, PureInst::Binary(V::Mod, lv, rv))
        }),
        B::Eq => sink.emit_pure(ty, eq_of(lv, rv)),
        B::Lt => sink.emit_pure(ty, PureInst::Binary(V::lt(cmp), lv, rv)),
        // Desugarings:
        B::Neq => {
            let eq = sink.emit_pure(vmir::Type::Bool, eq_of(lv, rv));
            sink.emit_pure(ty, PureInst::Ternary(eq, FALSE, TRUE))
        }
        B::Le => {
            // l <= r  <=>  !(r < l)
            let gt = sink.emit_pure(vmir::Type::Bool, PureInst::Binary(V::lt(cmp), rv, lv));
            sink.emit_pure(ty, PureInst::Ternary(gt, FALSE, TRUE))
        }
        B::Gt => sink.emit_pure(ty, PureInst::Binary(V::lt(cmp), rv, lv)),
        B::Ge => {
            // l >= r  <=>  !(l < r)
            let lt = sink.emit_pure(vmir::Type::Bool, PureInst::Binary(V::lt(cmp), lv, rv));
            sink.emit_pure(ty, PureInst::Ternary(lt, FALSE, TRUE))
        }
        B::And | B::Or | B::Implies => unreachable!("handled above"),
        B::Iff => sink.emit_pure(ty, PureInst::Binary(V::Eq, lv, rv)),
        // `ty` is the node's own type: `Seq<T>` for `++`, `Seq<Int>` for `[a..b)`,
        // `Bool` for `in`.
        B::Concat => sink.emit_pure(
            ty,
            PureInst::coll([seq_elem(b, &l.ty)], SeqOp::Concat, vec![lv, rv]),
        ),
        B::Range => sink.emit_pure(
            ty,
            PureInst::coll([vmir::Type::Int], SeqOp::Range, vec![lv, rv]),
        ),
        // `x in c` is `Contains(c, x)`: the collection comes first.
        // For a map, `k in m` is `k in domain(m)`, as in Silicon.
        B::In => match coll_tys(b, &r.ty) {
            (CollKind::Map, tys) => {
                let key_set = vmir::Type::set(tys[0].clone());
                let domain = sink.emit_pure(
                    key_set,
                    PureInst::coll(tys.clone(), MapOp::Domain, vec![rv]),
                );
                sink.emit_pure(
                    ty,
                    PureInst::coll([tys[0].clone()], SetOp::Contains, vec![domain, lv]),
                )
            }
            (kind, tys) => sink.emit_pure(
                ty,
                PureInst::coll(tys, CollOp::contains(kind), vec![rv, lv]),
            ),
        },
        B::Union | B::SetMinus | B::Intersection | B::Subset => {
            let (kind, tys) = coll_tys(b, &l.ty);
            sink.emit_pure(ty, PureInst::coll(tys, set_op(op, kind), vec![lv, rv]))
        }
    })
}

/// Type-appropriate zero used to desugar arithmetic negation `-v` as
/// `Binary(Minus, 0, v)`. Non-numeric types panic; upstream typechecking
/// rejects them before lowering.
pub(crate) fn zero_literal(ty: &vmir::Type) -> Val {
    match ty {
        vmir::Type::Int => Val::Literal(Literal::Int(num::BigInt::from(0))),
        vmir::Type::Real => Val::Literal(Literal::Real(num::BigInt::from(0).into())),
        other => panic!("Neg on non-numeric type {other:?}"),
    }
}

pub(crate) fn lower_literal(lit: &typed::Literal) -> Result<Literal, TranslationError> {
    match lit {
        typed::Literal::Bool(b) => Ok(Literal::Bool(*b)),
        typed::Literal::Int(n) => Ok(Literal::Int(n.clone())),
        typed::Literal::Real(r) => Ok(Literal::Real(r.clone())),
        typed::Literal::Null => Ok(Literal::Null),
        typed::Literal::Wildcard => Err(TranslationError::Unsupported("wildcard literal")),
    }
}

/// Lower a Viper `function` application to a VMIR `FunctionCall` (monomorphic,
/// no `type_args`). Calls are always pure: a **heap-dependent** callee (one
/// whose `requires` grants permission) receives the snapshot of its `#requires`
/// resource — built here by a frame-only `exhale` of its `#requires`, which
/// implicitly checks the precondition (footprint sufficiency + resource bool) —
/// as an extra trailing argument. A **heap-free** callee's precondition is
/// instead asserted as a boolean contract call.
fn lower_func_app<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    ty: vmir::Type,
    call: &typed::Call<Ext>,
) -> Result<Val, TranslationError> {
    let mut args = Vec::with_capacity(call.args.len());
    for a in &call.args {
        args.push(lower(b, env, sink, hctx, a)?);
    }
    let func = *b.name_map.get(&call.name.0).ok_or_else(|| {
        TranslationError::UnknownIdent(b.interner.resolve(&call.name.0).to_string())
    })?;
    let contracts = b.contracts.get(&call.name.0);
    let requires = contracts.and_then(|c| c.requires);
    let heap_dep = contracts.is_some_and(|c| c.heap_dep);
    // Use-side precondition, and the call's actual argument list.
    let mut call_args = args.clone();
    if heap_dep {
        // Narrow the current value heap to the callee's precondition snapshot.
        // `Snap` implicitly asserts the precondition under the running pc.
        let req_id = requires.expect("heap-dep implies a requires");
        // The implicit precondition check: a frame-only exhale of the callee's
        // `#requires` resource, yielding its snapshot but no heap. `1/1`, not
        // `wildcard`: the scale multiplies each footprint slot's own permission,
        // so `1 * p` reproduces the amounts the dedicated `Snap` instruction used.
        // The same inside a quantifier body: the verifier resolves the exhale
        // like a field read, per binding under the body's path condition.
        let s = sink.emit_resource_frame_exhale(
            hctx.value,
            vmir::ResourceCall {
                resource: req_id,
                args: args.clone(),
            },
            vmir::PermVal::write(),
        );
        call_args.push(s);
    } else if let Some(req_id) = requires {
        // Heap-free: assert `f#requires(args)` before the call.
        let check = call_contract(sink, req_id, args.clone());
        sink.emit_assert(check);
    }
    // No use-site `assume f#ensures(..)`: the postcondition is delivered by the
    // verifier as a guarded rewrite keyed on `f` (the pre-token is the passed
    // `assert f#requires(args)` above), so transitive call sites get it too.
    // `emit_call`, not `emit_pure`: the inst must carry its lowering pc so the
    // verifier can assume the callee's `f%pre` token under it (the token's truth
    // is what releases the callee's body equality and postcondition facts).
    // The one call in this file that exports: a genuine value-position use whose
    // result flows onward, so the callee's application really is materialized at
    // a client of the enclosing body and really does need its `%pre` token there.
    // A contract definition (`f#requires` / `f#ensures`) is no exception — it is
    // an ordinary function, and a call in its body is a value position like any
    // other. Without the token the fact the contract carries is stranded: a
    // client of `f` learns `f(3) == g(3)` and cannot unfold `g`.
    //
    // A **method body** is the one place the mark is meaningless: nothing ever
    // replays it, so there is no later site for the token to be re-released at.
    let ret = sink.emit_call(
        ty,
        PureInst::FunctionCall(vmir::FunctionCall {
            function: func,
            type_args: Vec::new(),
            args: call_args.into(),
            export: !sink.in_method_body,
        }),
    );
    Ok(ret)
}

/// Lower a heap-reading node (`e.f`, a `function` call, `unfolding`). Shared by
/// every heap-bearing context's `lower_ext`.
pub(crate) fn lower_heap_node<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    ty: vmir::Type,
    node: &typed::HeapNode<Ext>,
) -> Result<Val, TranslationError> {
    use typed::HeapNode as H;
    match node {
        H::Field(base, id) => {
            let base = lower(b, env, sink, hctx, base)?;
            let addr = crate::translate::resource::field_addr(b, sink, base, id.0)?;
            Ok(sink.emit_pure_guarded(ty, PureInst::Deref(hctx.value, addr)))
        }
        // A heap-dependent Viper `function` — not generic yet, so no type args.
        H::FunctionCall(call) => lower_func_app(b, env, sink, hctx, ty, call),
        H::Unfolding(_, _) if hctx.in_quantifier => Err(TranslationError::Unsupported(
            "`unfolding` inside a quantifier",
        )),
        H::Unfolding(pwp, body) => {
            // `unfolding acc(P(args), perm) in body`: a scoped unfold. Emit an
            // `Unfold`, evaluate `body` against the unfolded heap, then discard it
            // (the surrounding expression keeps reading the original `hctx`).
            let (call, perm) = lower_pred_call(b, env, sink, hctx, pwp)?;
            let h = emit_unfold_pair(b, sink, hctx.value, pwp.pred_call.name.0, call, perm);
            let inner = HeapCtx {
                value: h,
                perm: h,
                ..hctx
            };
            lower(b, env, sink, inner, body)
        }
    }
}

pub(crate) trait PureExt: Sized + Clone + std::fmt::Debug + PartialEq {
    fn lower_ext(
        b: &TranslationContext<'_>,
        env: &HashMap<Spur, Val>,
        sink: &mut Sink,
        hctx: HeapCtx<'_>,
        ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError>;

    /// What a trigger term rooted at this extension node matches on. Typecheck
    /// (`check_triggers`) admits only the [`TrigNode::Call`] shape, and
    /// [`TrigNode::Read`] below a trigger's root.
    fn trig_node(&self) -> TrigNode<'_, Self>;
}

/// The trigger view of an extension node (see [`PureExt::trig_node`]).
pub(crate) enum TrigNode<'a, Ext> {
    /// A Viper `function` application.
    Call(&'a typed::Call<Ext>),
    /// A field read `base.field` below a trigger's root (at the root it is a
    /// [`typed::TriggerTerm::Location`]).
    Read(&'a typed::TypedPureExp<Ext>, Spur),
    /// Anything else; rejected by typecheck.
    NotMatchable,
}

/// [`PureExt::trig_node`] of a heap node.
fn heap_trig_node<Ext>(node: &typed::HeapNode<Ext>) -> TrigNode<'_, Ext> {
    match node {
        typed::HeapNode::FunctionCall(call) => TrigNode::Call(call),
        typed::HeapNode::Field(base, id) => TrigNode::Read(base, id.0),
        typed::HeapNode::Unfolding(..) => TrigNode::NotMatchable,
    }
}

impl PureExt for ! {
    fn lower_ext(
        _b: &TranslationContext<'_>,
        _env: &HashMap<Spur, Val>,
        _sink: &mut Sink,
        _hctx: HeapCtx<'_>,
        _ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError> {
        match *ext {}
    }
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match *self {}
    }
}

impl PureExt for typed::HeapExt {
    fn lower_ext(
        b: &TranslationContext<'_>,
        env: &HashMap<Spur, Val>,
        sink: &mut Sink,
        hctx: HeapCtx<'_>,
        ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError> {
        match ext {
            typed::HeapExt::Heap(node) => lower_heap_node(b, env, sink, hctx, ty, node),
            typed::HeapExt::Forall(q) => lower_forall(b, env, sink, hctx, q),
        }
    }
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            typed::HeapExt::Heap(node) => heap_trig_node(node),
            typed::HeapExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

/// Domain axioms: the only extension is a call to a precondition-free Viper
/// `function` (typecheck-enforced), so `lower_func_app` never touches the
/// (inert `Empty`) heap in `hctx` — no `Snap`, no `requires` assert; only the
/// callee's `#ensures` assume is stitched.
impl PureExt for typed::AxiomExt {
    fn lower_ext(
        b: &TranslationContext<'_>,
        env: &HashMap<Spur, Val>,
        sink: &mut Sink,
        hctx: HeapCtx<'_>,
        ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError> {
        match ext {
            typed::AxiomExt::FunctionCall(call) => lower_func_app(b, env, sink, hctx, ty, call),
            typed::AxiomExt::Forall(q) => lower_forall(b, env, sink, hctx, q),
        }
    }
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            typed::AxiomExt::FunctionCall(call) => TrigNode::Call(call),
            typed::AxiomExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

/// The antecedent conjuncts of a body `a1 && .. && an ==> c`, including the
/// curried `a1 ==> a2 ==> .. ==> c` and any `&&` nesting on the left; empty
/// for a body of another shape. Each comes with the value it must have for the
/// antecedent to hold: `(a, false)` for a conjunct `!a`, `(a, true)` otherwise.
fn antecedent_conjuncts<Ext>(
    body: &typed::TypedPureExp<Ext>,
) -> Vec<(&typed::TypedPureExp<Ext>, bool)> {
    fn conjuncts<'a, Ext>(
        e: &'a typed::TypedPureExp<Ext>,
        out: &mut Vec<(&'a typed::TypedPureExp<Ext>, bool)>,
    ) {
        match e.exp.as_ref() {
            typed::PureExpKind::Binary(typed::BinOp::And, l, r) => {
                conjuncts(l, out);
                conjuncts(r, out);
            }
            typed::PureExpKind::Unary(typed::UnOp::Not, a) => out.push((a, false)),
            _ => out.push((e, true)),
        }
    }
    let mut out = Vec::new();
    let mut e = body;
    while let typed::PureExpKind::Binary(typed::BinOp::Implies, l, r) = e.exp.as_ref() {
        conjuncts(l, &mut out);
        e = r;
    }
    out
}

/// Mark as a **true-trigger** every term of a group that is also an
/// antecedent conjunct of the body (`a1 && .. && an ==> c`), and as a
/// **false-trigger** every term whose negation is one: an instance at a σ
/// where that conjunct is not known to hold is `ite(.., c, true)`, which says
/// nothing yet but adds `c`'s terms for other triggers to match. Matched only
/// where it has the value the antecedent needs, the instance is built once the
/// conjunct holds.
///
/// `triggers` are `q`'s groups as lowered, term for term. A conjunct is
/// compared with the *typed* trigger terms, which typecheck has validated, so
/// only a valid trigger term is ever marked and no conjunct needs lowering. A
/// conjunct that is a term of only some groups leaves the others as they are.
/// Only called when `triggers.antecedent_triggers` is on ([`crate::config`]).
fn mark_antecedent_triggers<Ext: PureExt>(
    triggers: &mut [vmir::QuantTrigger],
    q: &typed::Forall<Ext>,
) {
    let conjuncts = antecedent_conjuncts(&q.body);
    if conjuncts.is_empty() {
        return;
    }
    for (lowered, group) in triggers.iter_mut().zip(&q.triggers) {
        debug_assert_eq!(
            lowered.terms.len(),
            group.len(),
            "a group is lowered term for term"
        );
        for (term, typed_term) in lowered.terms.iter_mut().zip(group) {
            if let typed::TriggerTerm::Exp(e) = typed_term {
                term.must_be = conjuncts
                    .iter()
                    .find(|(conjunct, _)| *conjunct == e)
                    .map(|&(_, value)| value);
            }
        }
    }
}

/// Lower a pure `forall` into an inline [`PureInst::Forall`] step of the
/// enclosing stream. Capture is **implicit**: the body is lowered in an inner sink
/// that continues *this* sink's temp numbering, so a free identifier resolves
/// through the enclosing `env` to the very temp it already has — nothing to
/// collect, nothing to remap.
///
/// The step's own temp `p` is allocated first, since the body is numbered *from*
/// it (`binder_base == p`, see [`vmir::Forall`]): the first binder shadows the
/// `forall`'s own boolean, so the quantifier cannot refer to itself. This sink's
/// counter is left at `p + 1`, so the enclosing stream shadows the body's temps
/// rather than skipping past them; the two scopes never overlap in time, so that
/// is sound and it keeps the verifier's positional value table dense.
///
/// The body reads the host's heaps (`hctx`, with `in_quantifier` set): a field
/// read, `old(..)` or `old[L](..)` lowers to a `Deref` of an enclosing heap,
/// resolved by the verifier.
fn lower_forall<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    sink: &mut Sink,
    hctx: HeapCtx<'_>,
    q: &typed::Forall<Ext>,
) -> Result<Val, TranslationError> {
    let n = q.bound.len();
    let bound: Vec<vmir::Type> = q.bound.iter().map(|bv| b.lower_type(&bv.ty)).collect();

    // The step's temp, then the frame it opens.
    let step = sink.next_val_temp();
    let Val::Temp(p) = step else {
        unreachable!("next_val_temp yields a temp")
    };
    let binder_base = p;

    // The body's environment: the enclosing one, with the binders bound to the
    // frame's leading temps. Shadowing an enclosing name is exactly what `insert`
    // does here, and matches Viper's scoping.
    let mut inner_env = env.clone();
    for (k, bv) in q.bound.iter().enumerate() {
        inner_env.insert(bv.name.0, Val::Temp(binder_base + k));
    }

    // Trigger groups: alternatives, each a conjunctive multi-pattern. Typecheck
    // has already established every group's shape (application-rooted terms over
    // variables/literals/nested applications) and that it covers all binders.
    let mut triggers = Vec::with_capacity(q.triggers.len());
    debug_assert_eq!(
        q.triggers.len(),
        q.depths.len(),
        "a depth for each trigger set"
    );
    for (group, &depth) in q.triggers.iter().zip(&q.depths) {
        let terms = group
            .iter()
            .map(|t| lower_trigger(b, t, &inner_env, hctx.value))
            .collect::<Result<Vec<_>, _>>()?;
        // The front end has its own type: it does not know VMIR.
        let depth = match depth {
            InstDepth::Default => vmir::InstDepth::Default,
            InstDepth::Limit(n) => vmir::InstDepth::Limit(n),
            InstDepth::Unbounded => vmir::InstDepth::Unbounded,
        };
        triggers.push(vmir::QuantTrigger {
            depth,
            ..vmir::QuantTrigger::new(terms)
        });
    }
    if b.triggers.antecedent_triggers {
        mark_antecedent_triggers(&mut triggers, q);
    }

    // Lower the body in an inner sink whose params (everything up to and including
    // the binders) occupy `Val::Temp(0..binder_base + n)`.
    let mut inner = Sink::new(binder_base + n, 0);
    let nested = hctx.in_quantifier;
    let hctx = HeapCtx {
        in_quantifier: true,
        ..hctx
    };
    let res = lower(b, &inner_env, &mut inner, hctx, &q.body)?;
    let body = vmir::FunctionBody {
        insts: inner.insts,
        res,
    };
    let forall = vmir::Forall {
        binder_base,
        ty_binders: 0.into(),
        bound: bound.into(),
        triggers: triggers.into(),
        body,
    };

    // A quantifier inside another one (a body, or a quantified permission's
    // condition) whose own body reads a heap: its reads would be resolved per
    // binding of the enclosing binders, which the verifier does not do. It
    // rejects such a body when it walks it (`eval`, `quant`); naming it here
    // reports the declaration as unsupported instead of as a failed check.
    if nested && (!forall.heap_reads().is_empty() || !forall.heap_calls().is_empty()) {
        return Err(TranslationError::Unsupported(
            "heap read in a nested quantifier",
        ));
    }

    sink.emit_pure_at(&step, vmir::Type::Bool, PureInst::Forall(Box::new(forall)));
    Ok(step)
}

/// Lower one term of a trigger group (see [`typed::TriggerTerm`]). A field
/// read below its root reads `heap`, the heap the quantifier's body reads.
pub(crate) fn lower_trigger<Ext: PureExt>(
    b: &TranslationContext<'_>,
    term: &typed::TriggerTerm<Ext>,
    env: &HashMap<Spur, Val>,
    heap: vmir::HeapVal,
) -> Result<vmir::TrigTerm, TranslationError> {
    match term {
        typed::TriggerTerm::Exp(e) => lower_trig_term(b, e, env, heap),
        typed::TriggerTerm::Location(res) => location_trig_term(b, res, env, heap),
    }
}

/// The pattern of a location's term, `f(e)` of a field or `P(args)` of a
/// predicate: the address call `resource::lower_resource_addr` emits for every
/// read, `acc`, `fold`, `unfold` and `unfolding` of that location.
pub(crate) fn location_trig_term<Ext: PureExt>(
    b: &TranslationContext<'_>,
    res: &typed::ResourceExp<Ext>,
    env: &HashMap<Spur, Val>,
    heap: vmir::HeapVal,
) -> Result<vmir::TrigTerm, TranslationError> {
    let (name, args) = match &*res.0 {
        typed::ResourceExpKind::Field(e, f) => (f.0, std::slice::from_ref(e)),
        typed::ResourceExpKind::PredicateCall(c) => (c.name.0, &c.args[..]),
    };
    loc_trig_term(b, name, args, env, heap)
}

/// The pattern of the location term `name(args)` (see [`location_trig_term`]).
fn loc_trig_term<Ext: PureExt>(
    b: &TranslationContext<'_>,
    name: Spur,
    args: &[typed::TypedPureExp<Ext>],
    env: &HashMap<Spur, Val>,
    heap: vmir::HeapVal,
) -> Result<vmir::TrigTerm, TranslationError> {
    let function = *b
        .name_map
        .get(&name)
        .ok_or_else(|| TranslationError::UnknownIdent(b.interner.resolve(&name).to_string()))?;
    let args = args
        .iter()
        .map(|a| lower_trig_term(b, a, env, heap))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(vmir::TrigTerm::App {
        head: vmir::TrigHead::Loc(function),
        type_args: Vec::new(),
        args: args.into(),
    })
}

/// Lower one trigger term into its VMIR pattern tree. A variable resolves through
/// `env` to the temp it names — a binder or an enclosing value, told apart later
/// by `binder_base` alone; a literal to `Lit`; anything else is an application,
/// lowered to the same head the body's `PureInst` would produce, with its
/// arguments lowered recursively (a trigger may nest arbitrarily). A field read
/// `e.f` is a [`vmir::TrigTerm::Read`] of `heap` at the location `f(e)`, which
/// the verifier resolves as it resolves the body's read of that location.
/// Shapes outside this grammar were rejected at typecheck (`check_triggers`).
pub(crate) fn lower_trig_term<Ext: PureExt>(
    b: &TranslationContext<'_>,
    term: &typed::TypedPureExp<Ext>,
    env: &HashMap<Spur, Val>,
    heap: vmir::HeapVal,
) -> Result<vmir::TrigTerm, TranslationError> {
    use typed::PureExpKind as P;
    let lower_args = |args: &[typed::TypedPureExp<Ext>]| {
        args.iter()
            .map(|a| lower_trig_term(b, a, env, heap))
            .collect::<Result<Vec<_>, _>>()
    };
    // A field read below the root (at the root it is a
    // `TriggerTerm::Location`, see `lower_trigger`).
    if let P::Ext(ext) = term.exp.as_ref()
        && let TrigNode::Read(base, field) = ext.trig_node()
    {
        return Ok(vmir::TrigTerm::Read {
            heap,
            loc: Box::new(loc_trig_term(
                b,
                field,
                std::slice::from_ref(base),
                env,
                heap,
            )?),
        });
    }
    // Otherwise an extension node is a trigger application only as a Viper
    // `function` call (typecheck's `check_triggers`).
    let call = match term.exp.as_ref() {
        P::DomainFunctionCall(call) => Some(call),
        P::Ext(ext) if let TrigNode::Call(call) = ext.trig_node() => Some(call),
        _ => None,
    };

    match term.exp.as_ref() {
        P::Ident(id) => match env.get(&id.0) {
            Some(Val::Temp(k)) => Ok(vmir::TrigTerm::Var(*k)),
            // A trigger variable bound to a literal cannot happen: `env` maps
            // params, locals and binders, all of them temps.
            Some(Val::Literal(lit)) => Ok(vmir::TrigTerm::Lit(lit.clone())),
            None => Err(TranslationError::UnknownIdent(
                b.interner.resolve(&id.0).to_string(),
            )),
        },
        P::Const(lit) => Ok(vmir::TrigTerm::Lit(lower_literal(lit)?)),
        P::DomainFunctionCall(_) | P::Ext(_) if let Some(call) = call => {
            let function = *b.name_map.get(&call.name.0).ok_or_else(|| {
                TranslationError::UnknownIdent(b.interner.resolve(&call.name.0).to_string())
            })?;
            // A Viper function has no `domain_fn_sigs` entry: no type arguments.
            let type_args = domain_call_type_args(b, function, &call.args, &b.lower_type(&term.ty));
            let mut args = lower_args(&call.args)?;
            // A heap-dependent function also takes its precondition's snapshot,
            // which the trigger leaves open: it matches an application at any
            // heap, and the instance builds the call at the quantifier's.
            if b.contracts.get(&call.name.0).is_some_and(|c| c.heap_dep) {
                args.push(vmir::TrigTerm::Wild);
            }
            Ok(vmir::TrigTerm::App {
                head: vmir::TrigHead::Func(function),
                type_args,
                args: args.into(),
            })
        }
        P::AdtConstructor(call) => {
            let &(adt_spur, variant) = b.adt.ctor_variant.get(&call.name.0).ok_or_else(|| {
                TranslationError::UnknownIdent(b.interner.resolve(&call.name.0).to_string())
            })?;
            Ok(vmir::TrigTerm::App {
                head: vmir::TrigHead::AdtCons {
                    adt: b.name_map[&adt_spur],
                    variant,
                },
                type_args: adt_type_args(b, &term.ty),
                args: lower_args(&call.args)?.into(),
            })
        }
        P::AdtDestructor(base, field) => {
            let (adt, variant, field) = dtor_projection(b, &base.ty, field)?;
            Ok(vmir::TrigTerm::App {
                head: vmir::TrigHead::AdtProj {
                    adt,
                    variant,
                    field,
                },
                type_args: adt_type_args(b, &base.ty),
                args: Box::new([lower_trig_term(b, base, env, heap)?]),
            })
        }
        // `{ e.isCons }` triggers on the tester the discriminator lowers to, the
        // same `AdtIs` head a body builds, so it fires only on a test of that
        // variant.
        P::AdtDiscriminator(base, variant) => {
            let &(adt_spur, variant) = b.adt.ctor_variant.get(&variant.0).ok_or_else(|| {
                TranslationError::UnknownIdent(b.interner.resolve(&variant.0).to_string())
            })?;
            Ok(vmir::TrigTerm::App {
                head: vmir::TrigHead::AdtIs {
                    adt: b.name_map[&adt_spur],
                    variant,
                },
                type_args: adt_type_args(b, &base.ty),
                args: Box::new([lower_trig_term(b, base, env, heap)?]),
            })
        }
        // Sequence terms, which typecheck accepts as triggers as Silicon does.
        // Each lowers to the operand order `PureInst::Coll` uses, so the pattern
        // matches what a body builds. That includes a literal's shape: right-nested
        // concatenations of singletons, or `SeqOp::Empty`.
        P::SeqLit(elems) => {
            let elem_ty = seq_elem(b, &term.ty);
            let singletons = lower_args(elems)?
                .into_iter()
                .map(|elem| vmir::TrigTerm::App {
                    head: vmir::TrigHead::CollLit(CollKind::Seq),
                    type_args: vec![elem_ty.clone()],
                    args: Box::new([elem]),
                });
            Ok(singletons
                .rev()
                .reduce(|tail, head| seq_trig(&elem_ty, vmir::SeqOp::Concat, [head, tail]))
                .unwrap_or_else(|| seq_trig(&elem_ty, vmir::SeqOp::Empty, [])))
        }
        // A set or multiset literal, in the body's shape: a singleton with each
        // further element added, or the kind's `Empty`.
        P::SetLit(elems) | P::MultisetLit(elems) => {
            let (kind, tys) = coll_tys(b, &term.ty);
            let mut elems = lower_args(elems)?.into_iter();
            let Some(first) = elems.next() else {
                return Ok(coll_trig(&tys, CollOp::empty(kind), []));
            };
            let unit = vmir::TrigTerm::App {
                head: vmir::TrigHead::CollLit(kind),
                type_args: tys.to_vec(),
                args: Box::new([first]),
            };
            Ok(elems.fold(unit, |set, elem| {
                coll_trig(&tys, add_one(kind), [set, elem])
            }))
        }
        // A map literal, in the body's shape: updates on `MapOp::Empty`.
        P::MapLit(entries) => {
            let (_, tys) = coll_tys(b, &term.ty);
            let mut map = coll_trig(&tys, MapOp::Empty, []);
            for (k, v) in entries {
                let (k, v) = (
                    lower_trig_term(b, k, env, heap)?,
                    lower_trig_term(b, v, env, heap)?,
                );
                map = coll_trig(&tys, MapOp::Update, [map, k, v]);
            }
            Ok(map)
        }
        P::MapIndex(base, op) => {
            use typed::MapIndexOp as I;
            let (_, tys) = coll_tys(b, &base.ty);
            let m = lower_trig_term(b, base, env, heap)?;
            let t = |e| lower_trig_term(b, e, env, heap);
            Ok(match op {
                I::Lookup(k) => coll_trig(&tys, MapOp::Lookup, [m, t(k)?]),
                I::Update(k, v) => coll_trig(&tys, MapOp::Update, [m, t(k)?, t(v)?]),
            })
        }
        P::MapDomain(m) | P::MapRange(m) => {
            let op = if matches!(term.exp.as_ref(), P::MapDomain(_)) {
                MapOp::Domain
            } else {
                MapOp::Range
            };
            let (_, tys) = coll_tys(b, &m.ty);
            Ok(coll_trig(&tys, op, [lower_trig_term(b, m, env, heap)?]))
        }
        P::SeqIndex(base, op) => {
            use typed::SeqIndexOp as I;
            let elem_ty = seq_elem(b, &base.ty);
            let s = lower_trig_term(b, base, env, heap)?;
            let t = |e| lower_trig_term(b, e, env, heap);
            Ok(match op {
                I::Index(i) => seq_trig(&elem_ty, vmir::SeqOp::Index, [s, t(i)?]),
                I::Take(n) => seq_trig(&elem_ty, vmir::SeqOp::Take, [s, t(n)?]),
                I::Drop(n) => seq_trig(&elem_ty, vmir::SeqOp::Drop, [s, t(n)?]),
                I::Update(i, v) => seq_trig(&elem_ty, vmir::SeqOp::Update, [s, t(i)?, t(v)?]),
                // `s[a..b]` is `s[..b][a..]`, as in the body.
                I::Slice(a, z) => {
                    let taken = seq_trig(&elem_ty, vmir::SeqOp::Take, [s, t(z)?]);
                    seq_trig(&elem_ty, vmir::SeqOp::Drop, [taken, t(a)?])
                }
            })
        }
        P::Unary(typed::UnOp::Cardinality, s) => {
            let (kind, tys) = coll_tys(b, &s.ty);
            Ok(coll_trig(
                &tys,
                CollOp::size(kind),
                [lower_trig_term(b, s, env, heap)?],
            ))
        }
        P::Binary(
            op @ (typed::BinOp::Concat
            | typed::BinOp::In
            | typed::BinOp::Range
            | typed::BinOp::Union
            | typed::BinOp::Intersection
            | typed::BinOp::SetMinus
            | typed::BinOp::Subset),
            l,
            r,
        ) => {
            let (l_ty, r_ty) = (&l.ty, &r.ty);
            let l = lower_trig_term(b, l, env, heap)?;
            let r = lower_trig_term(b, r, env, heap)?;
            Ok(match op {
                typed::BinOp::Concat => seq_trig(&seq_elem(b, l_ty), vmir::SeqOp::Concat, [l, r]),
                typed::BinOp::Range => seq_trig(&vmir::Type::Int, vmir::SeqOp::Range, [l, r]),
                // `x in c` is `Contains(c, x)`: the collection comes first.
                // `k in m` is `k in domain(m)`, as in a body.
                typed::BinOp::In => match coll_tys(b, r_ty) {
                    (CollKind::Map, tys) => {
                        let domain = coll_trig(&tys, MapOp::Domain, [r]);
                        coll_trig(&[tys[0].clone()], SetOp::Contains, [domain, l])
                    }
                    (kind, tys) => coll_trig(&tys, CollOp::contains(kind), [r, l]),
                },
                set => {
                    let (kind, tys) = coll_tys(b, l_ty);
                    coll_trig(&tys, set_op(set, kind), [l, r])
                }
            })
        }
        P::Unary(..)
        | P::Binary(..)
        | P::Ternary { .. }
        | P::LetIn { .. }
        | P::DomainFunctionCall(_)
        | P::Ext(_) => {
            unreachable!("typecheck rejects non-matchable trigger subterms")
        }
    }
}

/// A trigger application of the sequence operation `op`, checking its arity
/// as `PureInst::coll` does.
fn seq_trig<const N: usize>(
    elem_ty: &vmir::Type,
    op: vmir::SeqOp,
    args: [vmir::TrigTerm; N],
) -> vmir::TrigTerm {
    coll_trig(std::slice::from_ref(elem_ty), op, args)
}

/// A trigger application of the collection operation `op` on a collection of
/// type arguments `tys`, checking its arity as `PureInst::coll` does.
fn coll_trig<const N: usize>(
    tys: &[vmir::Type],
    op: impl Into<CollOp>,
    args: [vmir::TrigTerm; N],
) -> vmir::TrigTerm {
    let op = op.into();
    assert_eq!(N, op.arity(), "`{op:?}` takes {} operands", op.arity());
    assert_eq!(
        tys.len(),
        op.kind().arity(),
        "`{op:?}` takes {} type arguments",
        op.kind().arity()
    );
    vmir::TrigTerm::App {
        head: vmir::TrigHead::Coll(op),
        type_args: tys.to_vec(),
        args: Box::new(args),
    }
}

/// The operation of a typed set operator on a set or a multiset, `kind`.
fn set_op(op: &typed::BinOp, kind: CollKind) -> CollOp {
    match kind {
        CollKind::Set => match op {
            typed::BinOp::Union => SetOp::Union,
            typed::BinOp::Intersection => SetOp::Intersection,
            typed::BinOp::SetMinus => SetOp::Difference,
            typed::BinOp::Subset => SetOp::Subset,
            other => panic!("`{other:?}` is not a set operator"),
        }
        .into(),
        CollKind::Multiset => match op {
            typed::BinOp::Union => MultisetOp::Union,
            typed::BinOp::Intersection => MultisetOp::Intersection,
            typed::BinOp::SetMinus => MultisetOp::Difference,
            typed::BinOp::Subset => MultisetOp::Subset,
            other => panic!("`{other:?}` is not a set operator"),
        }
        .into(),
        other => panic!("a set operator on a {other:?}"),
    }
}

/// `s union Kind(x)`, how a literal of the set or multiset `kind` adds each
/// element after its first.
fn add_one(kind: CollKind) -> CollOp {
    match kind {
        CollKind::Set => SetOp::Add.into(),
        CollKind::Multiset => MultisetOp::Add.into(),
        other => panic!("a {other:?} literal adds no element"),
    }
}

/// The kind and type arguments of an expression that typecheck has given a
/// sequence, set, map or multiset type.
fn coll_tys(b: &TranslationContext<'_>, ty: &typed::Type) -> (CollKind, Box<[vmir::Type]>) {
    match b.lower_type(ty) {
        vmir::Type::Coll(kind, tys) => (kind, tys),
        other => panic!("a collection operation on a value of type {other}"),
    }
}

/// The element type of an expression that typecheck has given a sequence type.
fn seq_elem(b: &TranslationContext<'_>, ty: &typed::Type) -> vmir::Type {
    match ty {
        typed::Type::Collection(typed::BuiltinCollection::Seq(t)) => b.lower_type(t),
        other => panic!("a sequence operation on a value of type {other:?}"),
    }
}

impl PureExt for typed::MethodEnsuresExt {
    fn lower_ext(
        b: &TranslationContext<'_>,
        env: &HashMap<Spur, Val>,
        sink: &mut Sink,
        hctx: HeapCtx<'_>,
        ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError> {
        match ext {
            typed::MethodEnsuresExt::Heap(node) => lower_heap_node(b, env, sink, hctx, ty, node),
            // old(e): re-read `e` against the method pre-state. For a two-state
            // ensures that heap is the one its entry bound `inhale` reconstructs
            // from the trailing snapshot parameter, supplied as the `old`
            // baseline by `lower_spatial_ensures`. Ensures-`old` is always
            // unlabeled (`old[L]` is a type error). A self-framed ensures has no
            // pre-state (`hctx.old == None`): `old` there needs a `requires` to
            // frame it.
            typed::MethodEnsuresExt::Old(inner) => {
                let old = hctx.old.ok_or(TranslationError::Unsupported(
                    "`old` in method ensures needs a precondition framing it",
                ))?;
                let heap = old.baseline;
                lower(
                    b,
                    env,
                    sink,
                    HeapCtx {
                        value: heap,
                        perm: heap,
                        ..hctx
                    },
                    inner,
                )
            }
            typed::MethodEnsuresExt::Forall(q) => lower_forall(b, env, sink, hctx, q),
        }
    }
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            typed::MethodEnsuresExt::Heap(node) => heap_trig_node(node),
            typed::MethodEnsuresExt::Old(_) | typed::MethodEnsuresExt::Forall(_) => {
                TrigNode::NotMatchable
            }
        }
    }
}

impl PureExt for typed::MethodBodyExt {
    fn lower_ext(
        b: &TranslationContext<'_>,
        env: &HashMap<Spur, Val>,
        sink: &mut Sink,
        hctx: HeapCtx<'_>,
        ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError> {
        match ext {
            typed::MethodBodyExt::Heap(node) => lower_heap_node(b, env, sink, hctx, ty, node),
            // old(e) / old[L](e): re-read `e` against an earlier heap. Unlabeled
            // → the post-requires-inhale baseline; labeled → the heap captured
            // at `label L`. The `old` context is carried along so nested `old`s
            // still resolve.
            typed::MethodBodyExt::Old(label, inner) => {
                let old = hctx
                    .old
                    .ok_or(TranslationError::Unsupported("`old` outside method body"))?;
                let heap = match label {
                    None => old.baseline,
                    Some(l) => *old.labeled.get(l).ok_or_else(|| {
                        TranslationError::UnknownIdent(b.interner.resolve(l).to_string())
                    })?,
                };
                lower(
                    b,
                    env,
                    sink,
                    HeapCtx {
                        value: heap,
                        perm: heap,
                        ..hctx
                    },
                    inner,
                )
            }
            // perm(loc): query the permission held at `loc` in the perm heap.
            typed::MethodBodyExt::Perm(res) => {
                if hctx.in_quantifier {
                    return Err(TranslationError::Unsupported("`perm` inside a quantifier"));
                }
                let addr =
                    crate::translate::resource::lower_resource_addr(b, env, sink, hctx, res)?;
                Ok(sink.emit_pure(ty, PureInst::Perm(hctx.perm, addr)))
            }
            typed::MethodBodyExt::Forall(q) => lower_forall(b, env, sink, hctx, q),
        }
    }
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            typed::MethodBodyExt::Heap(node) => heap_trig_node(node),
            typed::MethodBodyExt::Old(..)
            | typed::MethodBodyExt::Perm(_)
            | typed::MethodBodyExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

impl PureExt for typed::FuncEnsuresExt {
    fn lower_ext(
        b: &TranslationContext<'_>,
        env: &HashMap<Spur, Val>,
        sink: &mut Sink,
        hctx: HeapCtx<'_>,
        ty: vmir::Type,
        ext: &Self,
    ) -> Result<Val, TranslationError> {
        match ext {
            typed::FuncEnsuresExt::Heap(node) => lower_heap_node(b, env, sink, hctx, ty, node),
            // A function is single-state: `old(e)` reads the same (only) heap the
            // postcondition is framed by, so it re-reads `e` against the current
            // context.
            typed::FuncEnsuresExt::Old(inner) => lower(b, env, sink, hctx, inner),
            typed::FuncEnsuresExt::Forall(q) => lower_forall(b, env, sink, hctx, q),
        }
    }
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            typed::FuncEnsuresExt::Heap(node) => heap_trig_node(node),
            typed::FuncEnsuresExt::Old(_) | typed::FuncEnsuresExt::Forall(_) => {
                TrigNode::NotMatchable
            }
        }
    }
}

/// The contract functions to stitch around a function body: `assume
/// requires(params)` at entry, `assert ensures(params, result)` at exit.
/// `requires`/`ensures` are `None` when the function omits that clause; for a
/// heap-dependent function `requires` is `None` (the precondition is assumed
/// implicitly by the entry bound `inhale`) and `ensures` is `None` too (the
/// snapshot-taking exit check is deferred). `params` are the function's
/// parameter `Val`s (`Temp(0..n_params)`).
///
/// There is deliberately **no** use-site `assume ensures(..)`: postconditions
/// are delivered by the verifier as guarded rewrites keyed on the function
/// symbol — see the facts replay in `verify::rewrite`.
pub(crate) struct FnContract {
    pub requires: Option<vmir::MemberId>,
    pub ensures: Option<vmir::MemberId>,
    pub params: Vec<Val>,
    /// The trailing snapshot param of a heap-dependent function, appended to the
    /// exit `assert #ensures(params, result, s)`.
    pub snap: Option<Val>,
}

/// The entry bound `inhale` of a heap-dependent function (or ensures-function)
/// body: reconstruct the precondition heap from the snapshot parameter `snap`
/// of `resource(args)`. The produced heap becomes the body's value/perm heap.
pub(crate) struct SnapEntry {
    pub resource: vmir::MemberId,
    pub args: Vec<Val>,
    pub snap: Val,
}

/// Emit a heap-free boolean contract call `func(args)` and return its `Val`.
///
/// `emit_call`, not `emit_pure`: a contract function is an ordinary function, so
/// the verifier assumes its `%pre` token here, and that token's truth is what
/// releases the callees the contract names. A `g#requires(1)` check under `b`
/// must therefore carry `b` — otherwise the release is unconditional and `g`'s
/// own postcondition leaks onto sibling paths.
fn call_contract(sink: &mut Sink, func: vmir::MemberId, args: Vec<Val>) -> Val {
    sink.emit_call(
        vmir::Type::Bool,
        PureInst::FunctionCall(vmir::FunctionCall {
            function: func,
            type_args: Vec::new(),
            args: args.into(),
            // Obligation position (an entry `assume`, a `g#requires` check, the
            // exit `f#ensures` assert): feeds no result, so no *enclosing* body
            // needs to re-mint this token when it is replayed at its own call
            // sites. The token minted here, at this occurrence, is unaffected.
            export: false,
        }),
    )
}

/// Lower a pure expression into a standalone [`vmir::FunctionBody`] (function
/// body / contract-function definition). `val_base` is the first free pure-temp
/// counter (params, plus `result`/snapshot slots for a postcondition /
/// heap-dependent function, occupy the lower temps); `heap` is the context heap
/// the body reads from (`HeapVal::Empty` for a heap-free body). When `snap_entry` is `Some`, the
/// body opens with its bound `inhale` — reconstructing the precondition heap from
/// the snapshot parameter (implicitly assuming the resource bool) — and that
/// heap replaces `heap` as the body's value/perm heap. When `contract` is
/// `Some`, the body **assumes** `requires(params)` at entry and **asserts**
/// `ensures(params ++ [body_result] ++ [snap])` at exit.
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_function_body<Ext: PureExt>(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    exp: &typed::TypedPureExp<Ext>,
    val_base: usize,
    heap: HeapVal,
    contract: Option<FnContract>,
    snap_entry: Option<SnapEntry>,
) -> Result<vmir::FunctionBody, TranslationError> {
    let mut sink = Sink::new(val_base, 0);
    // Function bodies are read-only: every `unfolding`/`acc` permission is
    // weakened to a wildcard (a function only needs *some* positive share).
    sink.read_only = true;
    // A heap-dependent body reads the heap reconstructed from its snapshot
    // parameter; a heap-free body reads the inert `heap` (`Empty`).
    let heap = match snap_entry {
        Some(SnapEntry {
            resource,
            args,
            snap,
        }) => sink.emit_heap(HeapInst::Inhale {
            base: HeapVal::Empty,
            bind: vmir::Bind::Bound(snap),
            call: vmir::ResourceCall { resource, args },
            // `1/1`, NOT `wildcard`: the scale multiplies each footprint
            // slot's own permission, so `1/1` reproduces the amounts the
            // dedicated instruction used (`1 * p` folds away). A wildcard
            // scale would silently rewrite every slot to `w * p`.
            perm: vmir::PermVal::write(),
        }),
        None => heap,
    };
    let hctx = HeapCtx {
        value: heap,
        perm: heap,
        old: None,
        in_quantifier: false,
    };
    // Entry: assume the precondition. (Heap-dependent bodies skip this — the
    // the bound `inhale` above assumes the requires resource's bool implicitly.)
    if let Some(FnContract {
        requires: Some(req),
        params,
        ..
    }) = &contract
    {
        let check = call_contract(&mut sink, *req, params.clone());
        sink.emit_assume(check);
    }
    let res = lower(b, env, &mut sink, hctx, exp)?;
    // Exit: assert the postcondition — the definition-side check, and (via the
    // verifier's facts export) the source of the post fact replayed at every
    // occurrence of the function. A heap-dependent function's `#ensures` takes
    // the snapshot too (`(params ++ [result, s])`), so it can read the
    // precondition heap.
    if let Some(FnContract {
        ensures: Some(ens),
        params,
        snap,
        ..
    }) = &contract
    {
        let mut args = params.clone();
        args.push(res.clone());
        args.extend(snap.clone());
        sink.set_origin(vmir::Origin::FunctionPost);
        let check = call_contract(&mut sink, *ens, args);
        sink.emit_assert(check);
    }
    Ok(vmir::FunctionBody {
        insts: sink.insts,
        res,
    })
}

/// Lower a domain-axiom body (heap-free, no contract). Any `forall` it contains
/// is an inline [`PureInst::Forall`] step of the returned stream.
pub(crate) fn lower_axiom_body(
    b: &TranslationContext<'_>,
    env: &HashMap<Spur, Val>,
    exp: &typed::TypedPureExp<typed::AxiomExt>,
) -> Result<vmir::FunctionBody, TranslationError> {
    let mut sink = Sink::new(0, 0);
    let hctx = HeapCtx {
        value: HeapVal::Empty,
        perm: HeapVal::Empty,
        old: None,
        in_quantifier: false,
    };
    let res = lower(b, env, &mut sink, hctx, exp)?;
    Ok(vmir::FunctionBody {
        insts: sink.insts,
        res,
    })
}
