use super::*;

impl Adt {
    pub fn identity(&self) -> Type {
        let named = |name: &IdnDecl, args| Type {
            pos: name.0.pos,
            kind: TypeKind::Domain(name.0.clone(), args),
        };
        let params = self.params.iter().map(|p| named(p, Vec::new()));
        named(&self.name, params.collect())
    }
}

impl AdtConstructor {
    pub fn destructors(&self) -> impl Iterator<Item = &IdnDeclTyped> {
        self.signature.args.iter().map(|arg| {
            let ArgOrType::Arg(arg) = arg else {
                panic!("expected argument, got type");
            };
            arg
        })
    }

    pub fn adt(&self) -> &Ident {
        let TypeKind::Domain(adt, ..) = &self.signature.ret[0].ty().kind else {
            unreachable!()
        };
        adt
    }
}
