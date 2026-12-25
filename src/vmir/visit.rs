use derive_generic_visitor::*;
use lasso::Spur;
use nonmax::NonMaxU32;
use num::BigRational;
use typed_index_collections::TiVec;

use crate::dhash::HashSet;
use crate::position::Position;
use crate::vmir::function::Param;
use crate::vmir::*;

/// The types of VMIR. [`VmirVisitor`] and [`VmirVisitorMut`] go through the fields of each in the
/// order in which they are declared, into the bodies and triggers of quantifiers too. What
/// `override`, `drive`, `override_skip` and `skip` mean is written at
/// [`crate::viper::visit::AstVisitable`].
#[visitable_group(
    visitor(drive(&VmirVisitor), infallible),
    visitor(drive_mut(&mut VmirVisitorMut), infallible),
    override(Adt, Forall, QuantChunks, TrigTerm, Type, Val),
    drive(
        AdtVariant,
        Args,
        Assign,
        Axiom,
        Bind,
        Block,
        ContractArg,
        ContractCall,
        Declaration,
        Domain,
        Function,
        FunctionBody,
        FunctionCall,
        HeapInst,
        Inst,
        InstKind,
        Method,
        Param,
        Params,
        PathConds,
        Precond,
        Preds,
        PureInst,
        QuantBody,
        QuantTrigger,
        Resource,
        ResourceBody,
        ResourceCall,
        TrigHead,
        TriggerTerm,
        for<A: VmirVisitable> PermInst<A>,
        for<A: VmirVisitable> PermVal<A>,
        for<T: VmirVisitable> Box<T>,
        for<T: VmirVisitable> Option<T>,
        for<T: VmirVisitable> Vec<T>,
        for<T: VmirVisitable, U: VmirVisitable> (T, U),
    ),
    override_skip(CollKind, CollOp, MemberId),
    skip(
        Amounts,
        BigRational,
        BinOp,
        BlockId,
        Bound,
        ExhaleOutputs,
        HeapVal,
        InstDepth,
        Literal,
        NonMaxU32,
        Opening,
        Origin,
        Polarity,
        Position,
        Spur,
        TyParams,
        bool,
        usize,
    )
)]
pub trait VmirVisitable {
    /// Calls `f` at every type in this, and at every type that one is made of.
    fn for_each_type(&self, f: impl FnMut(&Type)) {
        #[derive(Visitor)]
        struct Types<F>(F);
        impl<F: FnMut(&Type)> VmirVisitor for Types<F> {
            fn enter_type(&mut self, ty: &Type) {
                self.0(ty)
            }
        }
        self.drive(&mut Types(f))
    }

    /// Calls `f` at every value that this names by its number: also at the variables and steps
    /// of a quantifier in it, not only at what the quantifier captures. Heaps and permissions
    /// have numbers of their own, which are not visited.
    fn for_each_temp(&self, f: impl FnMut(usize)) {
        #[derive(Visitor)]
        struct Temps<F>(F);
        impl<F: FnMut(usize)> VmirVisitor for Temps<F> {
            fn enter_val(&mut self, val: &Val) {
                if let Val::Temp(k) = val {
                    self.0(*k)
                }
            }
            fn enter_trig_term(&mut self, term: &TrigTerm) {
                if let TrigTerm::Var(k) = term {
                    self.0(*k)
                }
            }
            // A type names no value.
            fn visit_type(&mut self, _: &Type) {}
        }
        self.drive(&mut Temps(f))
    }

    /// Collects the `i` of every `Generic(i)` in this.
    fn collect_generics(&self, out: &mut HashSet<usize>) {
        self.for_each_type(|ty| {
            if let Type::Generic(i) = ty {
                out.insert(*i);
            }
        })
    }

    /// This with every `Generic(i)` replaced by `tys[i]`. Panics on a quantifier that binds
    /// types: its `Generic`s are its own, not the ones that are replaced.
    fn subst_generics(&self, tys: &[Type]) -> Self
    where
        Self: Clone,
    {
        #[derive(Visitor)]
        struct Subst<'a>(&'a [Type]);
        impl VmirVisitorMut for Subst<'_> {
            fn visit_type(&mut self, ty: &mut Type) {
                match ty {
                    Type::Generic(i) => *ty = self.0[*i].clone(),
                    _ => self.visit_inner(ty),
                }
            }
            fn enter_forall(&mut self, q: &mut Forall) {
                assert_eq!(
                    q.ty_binders.count(),
                    0,
                    "only a generic axiom's root quantifier binds types"
                );
            }
        }
        let mut out = self.clone();
        out.drive_mut(&mut Subst(tys));
        out
    }
}

// The two containers that `derive_generic_visitor` does not go through by itself.
impl<T: VmirVisitable> VmirVisitable for Box<[T]> {
    fn drive<V: VmirVisitor>(&self, v: &mut V) {
        self.iter().for_each(|x| x.drive(v))
    }
    fn drive_mut<V: VmirVisitorMut>(&mut self, v: &mut V) {
        self.iter_mut().for_each(|x| x.drive_mut(v))
    }
}

impl<K, T: VmirVisitable> VmirVisitable for TiVec<K, T> {
    fn drive<V: VmirVisitor>(&self, v: &mut V) {
        self.iter().for_each(|x| x.drive(v))
    }
    fn drive_mut<V: VmirVisitorMut>(&mut self, v: &mut V) {
        self.iter_mut().for_each(|x| x.drive_mut(v))
    }
}
