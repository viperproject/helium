use derive_generic_visitor::{Drive, DriveMut};
use lasso::Spur;

use crate::position::Position;

mod exp;
mod stmt;

pub use exp::*;
pub use stmt::*;

/// Every node says where it stands: it has a `pos`, or else each of its parts has one, as
/// the two alternatives of an [`ArgOrType`]. What a pass makes takes the position of what it
/// is made from.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Program(pub Vec<Declaration>);

/// One annotation, `@key("value", ..)`: Viper's syntax. The key is an identifier
/// that may contain `.`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Annotation {
    pub pos: Position,
    pub key: String,
    /// The values, without their quotes or the whitespace after the opening
    /// quote.
    pub values: Vec<String>,
}

/// The annotations written before a member, a statement or an expression atom,
/// in source order. The places are Viper's:
///
/// - any member, a function or axiom of a domain, and a constructor of an
///   `adt`;
/// - a statement ([`Statement::annotations`]);
/// - an expression atom: `@a("x") f(y) && g` annotates `f(y)`.
///
/// A node declares them first: a visitor goes through the fields in the order in which they are
/// declared, so it sees them before those inside of the node. The first misused one that it
/// sees is reported.
///
/// The parser keeps them all and gives none a meaning; see
/// [`crate::viper::annotations`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, Drive, DriveMut)]
pub struct Annotations(pub Vec<Annotation>);

impl Annotations {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, key: &str) -> Option<&Annotation> {
        self.0.iter().find(|a| a.key == key)
    }
}

/// A name, where it is declared or used.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Ident {
    pub pos: Position,
    pub name: Name,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum Name {
    Raw(String),
    Interned(Spur),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct IdnDecl(pub Ident);

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum Declaration {
    Import(Import),
    Define(Define),
    Domain(Domain),
    DomainElement(DomainElement),
    Field(Field),
    Function(Function),
    Predicate(Predicate),
    Method(Method),
    Adt(Adt),
    AdtConstructor(AdtConstructor),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct DomainElement {
    pub domain: Ident,
    pub kind: DomainElementKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum DomainElementKind {
    Function(DomainFunction),
    Axiom(Axiom),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Axiom {
    pub annotations: Annotations,
    pub pos: Position,
    pub name: Option<IdnDecl>,
    pub exp: ExpBlock,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Import {
    pub annotations: Annotations,
    pub pos: Position,
    pub path: String,
    pub local: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Define {
    pub annotations: Annotations,
    pub pos: Position,
    pub name: IdnDecl,
    /// `None` if the macro is declared without parentheses. That is not the same as `()`.
    pub args: Option<Vec<IdnDecl>>,
    pub body: ExpOrBlock,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ExpOrBlock {
    Exp(Exp),
    Block(StmtBlock),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct IdnDeclTyped {
    pub pos: Position,
    pub idn: IdnDecl,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ArgOrType {
    Arg(IdnDeclTyped),
    Type(Type),
}

impl ArgOrType {
    pub fn idn(&self) -> Option<&IdnDecl> {
        match self {
            ArgOrType::Arg(id) => Some(&id.idn),
            ArgOrType::Type(_) => None,
        }
    }

    pub fn ty(&self) -> &Type {
        match self {
            ArgOrType::Arg(id) => &id.ty,
            ArgOrType::Type(ty) => ty,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Block<T> {
    pub pos: Position,
    pub body: T,
}

pub type ExpBlock = Block<Exp>;
pub type StmtBlock = Block<Vec<Statement>>;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Field {
    pub annotations: Annotations,
    pub decl: IdnDeclTyped,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Domain {
    pub annotations: Annotations,
    pub pos: Position,
    pub name: IdnDecl,
    pub params: Vec<IdnDecl>,
    pub interpretation: Vec<(Ident, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Function {
    pub annotations: Annotations,
    pub pos: Position,
    pub signature: Signature,
    pub contract: Contract,
    pub body: Option<ExpBlock>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Contract {
    pub precondition: Vec<Clause>,
    pub postcondition: Vec<Clause>,
    pub decreases: Vec<Decreases>,
}

/// `requires exp`, `ensures exp` or `invariant exp`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Clause {
    pub pos: Position,
    pub exp: Exp,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct DomainFunction {
    pub annotations: Annotations,
    pub pos: Position,
    pub unique: bool,
    pub signature: Signature,
    pub interpretation: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Signature {
    pub name: IdnDecl,
    pub args: Vec<ArgOrType>,
    pub ret: Vec<ArgOrType>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Type {
    pub pos: Position,
    pub kind: TypeKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum TypeKind {
    Bool,
    Int,
    Real,
    Ref,
    Domain(Ident, Vec<Type>),
    Seq(Box<Type>),
    Set(Box<Type>),
    /// `Map[K, V]`, key type first.
    Map(Box<Type>, Box<Type>),
    Multiset(Box<Type>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Predicate {
    pub annotations: Annotations,
    pub pos: Position,
    pub signature: Signature,
    pub body: Option<ExpBlock>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Method {
    pub annotations: Annotations,
    pub pos: Position,
    pub signature: Signature,
    pub contract: Contract,
    pub body: Option<StmtBlock>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Adt {
    pub annotations: Annotations,
    pub pos: Position,
    pub name: IdnDecl,
    pub params: Vec<IdnDecl>,
    pub variants: Vec<Variant>,
    pub derives: Vec<String>,
}

/// Duplicated data with `AdtConstructor`
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Variant {
    pub name: IdnDecl,
    pub fields: Vec<ArgOrType>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct AdtConstructor {
    pub annotations: Annotations,
    pub pos: Position,
    pub signature: Signature,
}
