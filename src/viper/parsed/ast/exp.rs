use super::*;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Decreases {
    pub pos: Position,
    pub kind: Option<DecreasesKind>,
    pub guard: Option<Exp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum DecreasesKind {
    Star,
    Underscore,
    Exp(Vec<Exp>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum InferenceType {
    Unknown,
    Infer(rusttyc::TcKey),
    Impure,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Exp {
    /// The annotations written before it (`@key("value") e`).
    pub annotations: Annotations,
    pub pos: Position,
    pub ty: InferenceType,
    pub kind: Box<ExpKind>,
}

impl Exp {
    /// Put `annotations`, written in front of it, on the expression, before its own. An
    /// ascription `(e: T)` only says what type `e` has, so they are on `e`, as in Viper.
    pub fn annotate(&mut self, annotations: Annotations) {
        let mut on = self;
        while let ExpKind::Ascribe(e, _) = &mut *on.kind {
            on = e;
        }
        on.annotations.0.splice(0..0, annotations.0);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ExpKind {
    Const(ConstKind),
    /// x
    Ident(Ident),
    /// result keyword
    Result,
    // old(e) or old[label](e)
    Old(Option<Ident>, Exp),
    // e : Type
    Ascribe(Exp, Type),

    /// op e
    UnOp(UnOp, Exp),
    /// e1 op e2
    BinOp(BinOp, Exp, Exp),
    /// c ? e1 : e2
    Ternary(Exp, Exp, Exp),
    /// let x == (e1) in e2
    LetIn(IdnDecl, Exp, Exp),
    /// e[e1]
    Index(Exp, IndexOp),

    /// acc(e1, 1/1)
    Acc(AccExp),
    /// e.f
    Field(Exp, Ident),

    /// Application of a function, predicate, macro, or adt constructor.
    /// ident(e1, ..., en)
    Call(Call),

    /// `new(f, g)` or `new(*)`. Only an assignment may use it.
    New(StarOrNames),

    /// adt.member
    AdtDestructor(Exp, Ident),
    /// adt.isCons
    AdtDiscriminator(Exp, Ident),

    /// unfolding e in E
    Unfolding(AccExp, Exp),
    /// forall/exists x: T, y: U, ... :: { trigger } e
    Quantifier(QuantifierKind, Vec<IdnDeclTyped>, Vec<Trigger>, Exp),
    /// Quantified permissions. forperm x: T, y: U, ... [Perm] :: e1
    ForPerm(Vec<IdnDeclTyped>, ResAccess, Exp),
    /// e1 --* e2
    MagicWand(Exp, Exp),

    /// A sequence literal: `Seq[T]()`, `Seq()`, `Seq(e1, ..., en)` or
    /// `Seq[T](e1, ..., en)`. The element type is `Some` only when written;
    /// an empty literal without one gets its type from inference.
    SeqLit(Option<Type>, Vec<Exp>),
    /// A set literal: `Set[T]()`, `Set()`, `Set(e1, ..., en)` or
    /// `Set[T](e1, ..., en)`, element type as for [`ExpKind::SeqLit`].
    SetLit(Option<Type>, Vec<Exp>),
    /// A multiset literal: `Multiset[T]()`, `Multiset()`,
    /// `Multiset(e1, ..., en)` or `Multiset[T](e1, ..., en)`, element type as
    /// for [`ExpKind::SeqLit`].
    MultisetLit(Option<Type>, Vec<Exp>),
    /// A map literal: `Map[K, V]()`, `Map()`, `Map(k1 := v1, ..., kn := vn)`
    /// or `Map[K, V](k1 := v1, ...)`. The type is the written `Map[K, V]`
    /// ([`Type::Map`]), `Some` only when written.
    MapLit(Option<Type>, Vec<MapEntry>),
    /// `domain(m)`: the keys of the map `m`, a set.
    MapDomain(Exp),
    /// `range(m)`: the values of the map `m`, a set.
    MapRange(Exp),

    /// A construct the verifier does not implement, parsed only so that the
    /// declaration containing it can be reported as unsupported instead of
    /// taking the whole file down with a parse error. Carries the construct's
    /// name (`Set`, `lhs`, `folding`, ...). Never lowered: typecheck turns it
    /// into `TypeError::Unsupported`.
    Unsupported(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum StarOrNames {
    Star,
    Names(Vec<Ident>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ExpCallKind {
    Function,
    DomainFunction,
    Predicate,
    AdtConstructor,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Call {
    /// `None` until the names are resolved.
    pub kind: Option<ExpCallKind>,
    pub name: Ident,
    pub args: Vec<Exp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ConstKind {
    Bool(bool),
    Int(num::BigInt),
    Real(num::BigRational),
    Null,
    Epsilon,
    Wildcard,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum QuantifierKind {
    Forall,
    Exists,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct AccExp {
    pub pos: Position,
    /// Either a field or a predicate call
    pub loc: Exp,
    /// The permission amount
    pub perm: Exp,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Drive, DriveMut)]
pub enum BinOp {
    Implies,
    Or,
    And,
    Iff,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    Plus,
    Minus,
    Mult,
    Div,
    /// Integer division (`\`). Viper reserves `/` for permission division, so
    /// `Int` division has its own token.
    IntDiv,
    Mod,
    Union,
    SetMinus,
    Intersection,
    Subset,
    Concat,
    Range,
    InhaleExhale,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Drive, DriveMut)]
pub enum UnOp {
    Not,
    Neg,
    Perm,
    /// `|e|`: the length of a sequence (the cardinality of a collection).
    Cardinality,
}

/// One `k := v` of a map literal.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct MapEntry {
    pub pos: Position,
    pub key: Exp,
    pub value: Exp,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Trigger {
    pub pos: Position,
    pub exp: Vec<Exp>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ResAccess {
    Loc(Exp),
    Exp(AccExp),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum IndexOp {
    Index(Exp),
    LowerBound(Exp),
    UpperBound(Exp),
    Range(Exp, Exp),
    Assign(Exp, Exp),
}
