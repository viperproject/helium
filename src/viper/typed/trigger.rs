//! The trigger shapes shared by type checking and VMIR translation.

use super::{
    AxiomExt, Call, FuncEnsuresExt, HeapExt, HeapNode, MethodBodyExt, MethodEnsuresExt,
    PureExpKind, TypedPureExp,
};
use lasso::Spur;

pub(crate) trait TriggerExt: Sized {
    fn trig_node(&self) -> TrigNode<'_, Self>;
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

/// [`TriggerExt::trig_node`] of a heap node.
fn heap_trig_node<Ext>(node: &HeapNode<Ext>) -> TrigNode<'_, Ext> {
    match node {
        HeapNode::FunctionCall(call) => TrigNode::Call(call),
        HeapNode::Field(base, id) => TrigNode::Read(base, id.0),
        HeapNode::Unfolding(..) => TrigNode::NotMatchable,
    }
}

fn old_call<Ext: TriggerExt>(inner: &TypedPureExp<Ext>) -> TrigNode<'_, Ext> {
    match inner.exp.as_ref() {
        PureExpKind::DomainFunctionCall(call) => TrigNode::OldCall(call),
        PureExpKind::Ext(ext) if let TrigNode::Call(call) = ext.trig_node() => {
            TrigNode::OldCall(call)
        }
        _ => TrigNode::NotMatchable,
    }
}

impl TriggerExt for ! {
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match *self {}
    }
}

impl TriggerExt for HeapExt {
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            HeapExt::Heap(node) => heap_trig_node(node),
            HeapExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

impl TriggerExt for AxiomExt {
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            AxiomExt::FunctionCall(call) => TrigNode::Call(call),
            AxiomExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

impl TriggerExt for MethodEnsuresExt {
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            MethodEnsuresExt::Heap(node) => heap_trig_node(node),
            MethodEnsuresExt::Old(inner) => old_call(inner),
            MethodEnsuresExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}

impl TriggerExt for MethodBodyExt {
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            MethodBodyExt::Heap(node) => heap_trig_node(node),
            MethodBodyExt::Old(None, inner) => old_call(inner),
            MethodBodyExt::Old(Some(_), _) | MethodBodyExt::Perm(_) | MethodBodyExt::Forall(_) => {
                TrigNode::NotMatchable
            }
        }
    }
}

impl TriggerExt for FuncEnsuresExt {
    fn trig_node(&self) -> TrigNode<'_, Self> {
        match self {
            FuncEnsuresExt::Heap(node) => heap_trig_node(node),
            FuncEnsuresExt::Old(inner) => old_call(inner),
            FuncEnsuresExt::Forall(_) => TrigNode::NotMatchable,
        }
    }
}
