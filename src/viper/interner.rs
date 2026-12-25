use crate::viper::{Ident, Name, visit::AstVisitorMut};

pub type Interner = lasso::Rodeo;

#[derive(Debug, Clone, Default)]
pub struct IdentCollector {
    interner: lasso::Rodeo,
}

impl IdentCollector {
    /// `result` is interned up front: a function postcondition binds it as an
    /// ordinary variable (see `typecheck::lower_pure_kind`).
    pub fn finalize(mut self) -> Interner {
        self.interner.get_or_intern_static("result");
        self.interner
    }
}

impl AstVisitorMut for IdentCollector {
    fn enter_ident(&mut self, ident: &mut Ident) {
        if let Name::Raw(raw) = &ident.name {
            let interned = self.interner.get_or_intern(raw);
            ident.name = Name::Interned(interned);
        }
    }
}
