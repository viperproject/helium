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

impl ConstKind {
    pub fn bool(b: bool) -> Self {
        ConstKind::Bool(b)
    }

    pub fn rational(n: isize) -> num::BigRational {
        num::BigInt::from(n).into()
    }

    pub fn none() -> Self {
        ConstKind::Real(ConstKind::rational(0))
    }

    pub fn write() -> Self {
        ConstKind::Real(ConstKind::rational(1))
    }

    pub fn wildcard() -> Self {
        ConstKind::Wildcard
    }
}

impl From<ConstKind> for Exp {
    fn from(value: ConstKind) -> Self {
        Exp::impure(ExpKind::Const(value))
    }
}

impl ExpKind {
    pub fn bool(b: bool) -> Exp {
        ConstKind::bool(b).into()
    }

    pub fn none() -> Exp {
        ConstKind::none().into()
    }

    pub fn write() -> Exp {
        ConstKind::write().into()
    }

    pub fn wildcard() -> Exp {
        ConstKind::wildcard().into()
    }
}

impl Signature {
    pub fn field(f: IdnDeclTyped) -> Self {
        Self {
            name: f.idn,
            args: vec![ArgOrType::Type(Type::Ref)],
            ret: vec![ArgOrType::Type(f.ty)],
        }
    }
}
