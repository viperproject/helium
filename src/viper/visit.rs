use derive_generic_visitor::*;
use lasso::Spur;
use num::{BigInt, BigRational};
use rusttyc::TcKey;

use crate::viper::parsed::ast::*;

/// The types of the AST. [`AstVisitor`] and [`AstVisitorMut`] go through the fields of each in
/// the order in which they are declared: `Drive` and `DriveMut` are derived from the declarations.
/// A node with a field whose type is not listed does not compile.
///
/// - `override`: a visitor can do something at the node: before its fields (`enter_exp`), after
///   them (`exit_exp`), or instead of all this (`visit_exp`, which can still go through all
///   fields by `visit_inner`; `enter_exp` and `exit_exp` are then not called).
/// - `drive`: every visitor just goes through the fields.
/// - `skip`: types from outside of the AST.
/// - `infallible`: the methods return nothing, so a visitor cannot stop early.
#[visitable_group(
    visitor(drive(&AstVisitor), infallible),
    visitor(drive_mut(&mut AstVisitorMut), infallible),
    override(
        AccExp,
        Adt,
        AdtConstructor,
        Annotations,
        AssignLhs,
        AssignRhs,
        BinOp,
        Call,
        ConstKind,
        Declaration,
        Decreases,
        Define,
        Domain,
        DomainElement,
        Exp,
        ExpKind,
        Field,
        Function,
        Ident,
        IdnDecl,
        Import,
        Method,
        Predicate,
        Statement,
        StatementKind,
        StmtBlock,
        Trigger,
    ),
    drive(
        Annotation,
        ArgOrType,
        Axiom,
        Contract,
        DecreasesKind,
        DomainElementKind,
        DomainFunction,
        ExpBlock,
        ExpCallKind,
        ExpOrBlock,
        IdnDeclTyped,
        IndexOp,
        InferenceType,
        Invariant,
        MapEntry,
        Program,
        QuantifierKind,
        ResAccess,
        Signature,
        StarOrNames,
        Type,
        UnOp,
        Variant,
        for<T: AstVisitable> Box<T>,
        for<T: AstVisitable> Option<T>,
        for<T: AstVisitable> Vec<T>,
        for<T: AstVisitable, U: AstVisitable> (T, U),
    ),
    skip(&'static str, BigInt, BigRational, Spur, String, TcKey, bool)
)]
pub trait AstVisitable {}
