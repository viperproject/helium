use super::*;

impl Adt {
    pub fn identity(&self) -> Type {
        Type::Domain(
            self.name.0.clone(),
            self.params
                .iter()
                .map(|p| Type::Domain(p.0.clone(), Vec::new()))
                .collect(),
        )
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
        let Type::Domain(adt, ..) = &self.signature.ret[0].ty() else {
            unreachable!()
        };
        adt
    }
}
