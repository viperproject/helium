use lasso::Spur;

use super::*;

impl Exp {
    pub fn unknown(exp: ExpKind) -> Self {
        Self {
            ty: InferenceType::Unknown,
            kind: Box::new(exp),
            annotations: Default::default(),
        }
    }
    pub fn impure(exp: ExpKind) -> Self {
        Self {
            ty: InferenceType::Impure,
            kind: Box::new(exp),
            annotations: Default::default(),
        }
    }
}

impl Ident {
    pub fn id(&self) -> Spur {
        match self {
            Self::Interned(id) => *id,
            _ => panic!("Expected identifier to be interned"),
        }
    }
}

impl ExpKind {
    /// The full permission `write`, which an access gets if the source gives no amount.
    pub fn write() -> Exp {
        Exp::impure(ExpKind::Const(ConstKind::Real(num::BigInt::from(1).into())))
    }
}
