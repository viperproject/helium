use super::*;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Statement {
    /// The annotations written before it (`@key("value") s`).
    pub annotations: Annotations,
    pub kind: StatementKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum StatementKind {
    Assume(Exp),
    Assert(Exp),
    Refute(Exp),
    Inhale(Exp),
    Exhale(Exp),
    Fold(AccExp),
    Unfold(AccExp),
    Goto(Ident),
    Label(IdnDecl, Vec<Invariant>),
    Var(Vec<IdnDeclTyped>, Option<AssignRhs>),
    While(Exp, Vec<Invariant>, Vec<Decreases>, StmtBlock),
    If(Exp, StmtBlock, Option<StmtBlock>),
    Assign(Vec<AssignLhs>, AssignRhs),
    Block(StmtBlock),
    /// A statement the verifier does not implement (`package`, `apply`,
    /// `quasihavoc`, ...), parsed only so the enclosing declaration can be
    /// reported as unsupported. See [`ExpKind::Unsupported`].
    Unsupported(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum AssignLhs {
    Ident(Ident),
    Field(Exp, Ident),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum AssignRhs {
    Exp(Exp),
    /// The call of a method. The parser cannot tell it from an expression, so it
    /// is one until the names are resolved.
    Call(Ident, Vec<Exp>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Invariant(pub Exp);
