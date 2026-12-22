//! The trigger shapes shared by type checking and VMIR translation.

use super::{
    AxiomExt, Call, Forall, FuncEnsuresExt, HeapExt, HeapNode, MethodBodyExt, MethodEnsuresExt,
    PredicateWithPerm, PureExpKind, ResourceExp, TypedPureExp,
};
use lasso::Spur;

/// An extension node, whichever context it is from (see
/// [`TriggerExt::ext_node`]).
pub(crate) enum ExtNode<'a, Ext> {
    /// A Viper `function` application.
    Call(&'a Call<Ext>),
    /// A field read `base.field`.
    Read(&'a TypedPureExp<Ext>, Spur),
    Unfolding(&'a PredicateWithPerm<Ext>, &'a TypedPureExp<Ext>),
    /// `old(e)`, or `old[l](e)` with its label.
    Old(Option<Spur>, &'a TypedPureExp<Ext>),
    Perm(&'a ResourceExp<Ext>),
    Forall(&'a Forall<Ext>),
}

/// The trigger view of an extension node (see [`TriggerExt::trig_node`]).
pub(crate) enum TrigNode<'a, Ext> {
    /// A Viper `function` application.
    Call(&'a Call<Ext>),
    /// An unlabelled `old(f(args))`. Type checking enforces the root-only
    /// restriction and rejects field reads in the arguments.
    OldCall(&'a Call<Ext>),
    /// A field read `base.field` below a trigger's root (at the root it is a
    /// [`super::TriggerTerm::Location`]).
    Read(&'a TypedPureExp<Ext>, Spur),
    /// Anything else; rejected by typecheck.
    NotMatchable,
}

pub(crate) trait TriggerExt: Sized {
    fn ext_node(&self) -> ExtNode<'_, Self>;

    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self.ext_node() {
            ExtNode::Call(call) => TrigNode::Call(call),
            ExtNode::Read(base, field) => TrigNode::Read(base, field),
            ExtNode::Old(None, inner) => old_call(inner),
            ExtNode::Old(Some(_), _)
            | ExtNode::Unfolding(..)
            | ExtNode::Perm(_)
            | ExtNode::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

fn old_call<Ext: TriggerExt>(inner: &TypedPureExp<Ext>) -> TrigNode<'_, Ext> {
    match inner.exp.as_ref() {
        PureExpKind::DomainFunctionCall(call) => TrigNode::OldCall(call),
        PureExpKind::Ext(ext) if let ExtNode::Call(call) = ext.ext_node() => {
            TrigNode::OldCall(call)
        }
        _ => TrigNode::NotMatchable,
    }
}

fn heap_node<Ext>(node: &HeapNode<Ext>) -> ExtNode<'_, Ext> {
    match node {
        HeapNode::FunctionCall(call) => ExtNode::Call(call),
        HeapNode::Field(base, id) => ExtNode::Read(base, id.0),
        HeapNode::Unfolding(pred, body) => ExtNode::Unfolding(pred, body),
    }
}

impl TriggerExt for HeapExt {
    fn ext_node(&self) -> ExtNode<'_, Self> {
        match self {
            HeapExt::Heap(node) => heap_node(node),
            HeapExt::Forall(q) => ExtNode::Forall(q),
        }
    }
}

impl TriggerExt for AxiomExt {
    fn ext_node(&self) -> ExtNode<'_, Self> {
        match self {
            AxiomExt::FunctionCall(call) => ExtNode::Call(call),
            AxiomExt::Forall(q) => ExtNode::Forall(q),
        }
    }
}

impl TriggerExt for MethodEnsuresExt {
    fn ext_node(&self) -> ExtNode<'_, Self> {
        match self {
            MethodEnsuresExt::Heap(node) => heap_node(node),
            MethodEnsuresExt::Old(inner) => ExtNode::Old(None, inner),
            MethodEnsuresExt::Forall(q) => ExtNode::Forall(q),
        }
    }
}

impl TriggerExt for MethodBodyExt {
    fn ext_node(&self) -> ExtNode<'_, Self> {
        match self {
            MethodBodyExt::Heap(node) => heap_node(node),
            MethodBodyExt::Old(label, inner) => ExtNode::Old(*label, inner),
            MethodBodyExt::Perm(res) => ExtNode::Perm(res),
            MethodBodyExt::Forall(q) => ExtNode::Forall(q),
        }
    }
}

impl TriggerExt for FuncEnsuresExt {
    fn ext_node(&self) -> ExtNode<'_, Self> {
        match self {
            FuncEnsuresExt::Heap(node) => heap_node(node),
            FuncEnsuresExt::Old(inner) => ExtNode::Old(None, inner),
            FuncEnsuresExt::Forall(q) => ExtNode::Forall(q),
        }
    }
}
