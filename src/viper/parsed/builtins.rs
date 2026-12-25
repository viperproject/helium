use lasso::Spur;

use super::*;
use crate::position::Position;

impl Exp {
    pub fn new(pos: Position, kind: ExpKind) -> Self {
        Self {
            annotations: Default::default(),
            pos,
            ty: InferenceType::Unknown,
            kind: Box::new(kind),
        }
    }

    /// The full permission `write`, which the access at `pos` gets if the source gives no
    /// amount.
    pub fn write(pos: Position) -> Self {
        let write = ConstKind::Real(num::BigInt::from(1).into());
        Self {
            ty: InferenceType::Impure,
            ..Self::new(pos, ExpKind::Const(write))
        }
    }
}

impl Ident {
    pub fn id(&self) -> Spur {
        match &self.name {
            Name::Interned(id) => *id,
            Name::Raw(_) => panic!("Expected identifier to be interned"),
        }
    }
}
