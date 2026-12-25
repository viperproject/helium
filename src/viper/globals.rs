use std::fmt;

use crate::dhash::{HashMap, HashSet};
use crate::message::Message;
use crate::position::Position;

use indexmap::IndexMap;
use lasso::Spur;
use rustc_hash::FxBuildHasher;

use crate::viper::{IdnDecl, interner::Interner, typed::Type, visit::AstVisitor};

#[derive(Debug, Clone)]
pub struct FunctionSig {
    pub params: Vec<Type>,
    pub ret: Type,
}

#[derive(Debug, Clone)]
pub struct MethodSig {
    pub params: Vec<Type>,
    pub rets: Vec<Type>,
}

#[derive(Debug, Clone)]
pub struct PredicateSig {
    pub params: Vec<Type>,
    /// Whether the declaration supplied a body. A bodyless (abstract) predicate
    /// is a bare location: it cannot be folded, unfolded, or used in
    /// `unfolding`, and lowers to a `function` + `domain` pair rather than a
    /// `vmir::Resource`.
    pub has_body: bool,
}

#[derive(Debug, Clone)]
pub struct AdtConstructorSig {
    pub params: Vec<Type>,
    pub ret: Type,
    /// Name `Spur` of the owning ADT.
    pub adt: Spur,
}

/// A destructor (constructor field accessor), e.g. `head` of `Cons`.
#[derive(Debug, Clone)]
pub struct DtorInfo {
    /// Name `Spur` of the owning ADT.
    pub adt: Spur,
    /// The field's type.
    pub ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GlobalKind {
    Field,
    Predicate,
    Function,
    DomainFunction,
    Method,
    Domain,
    Adt,
    AdtConstructor,
    Macro,
    /// The kinds below have no [`GlobalSignature`]: they only take part in
    /// Viper's duplicate-identifier check.
    AdtField,
    Axiom,
    TypeParam,
}

impl fmt::Display for GlobalKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::Field => "field",
            Self::Predicate => "predicate",
            Self::Function => "function",
            Self::DomainFunction => "domain function",
            Self::Method => "method",
            Self::Domain => "domain",
            Self::Adt => "ADT",
            Self::AdtConstructor => "ADT constructor",
            Self::Macro => "macro",
            Self::AdtField => "ADT field",
            Self::Axiom => "axiom",
            Self::TypeParam => "type parameter",
        };
        write!(f, "{}", name)
    }
}

#[derive(Debug, Clone)]
pub enum GlobalSignature {
    Field(Type),
    Predicate(PredicateSig),
    Function(FunctionSig),
    DomainFunction(FunctionSig),
    Method(MethodSig),
    /// A domain, with its type parameters in declaration order.
    Domain(Vec<Spur>),
    /// An ADT, with its type parameters in declaration order.
    Adt(Vec<Spur>),
    AdtConstructor(AdtConstructorSig),
    Macro,
}

impl GlobalSignature {
    pub fn kind(&self) -> GlobalKind {
        match self {
            Self::Field(_) => GlobalKind::Field,
            Self::Predicate(_) => GlobalKind::Predicate,
            Self::Function(_) => GlobalKind::Function,
            Self::DomainFunction(_) => GlobalKind::DomainFunction,
            Self::Method(_) => GlobalKind::Method,
            Self::Domain(_) => GlobalKind::Domain,
            Self::Adt(_) => GlobalKind::Adt,
            Self::AdtConstructor(_) => GlobalKind::AdtConstructor,
            Self::Macro => GlobalKind::Macro,
        }
    }

    pub fn as_method(&self) -> Option<&MethodSig> {
        match self {
            Self::Method(sig) => Some(sig),
            _ => None,
        }
    }

    pub fn as_predicate(&self) -> Option<&PredicateSig> {
        match self {
            Self::Predicate(sig) => Some(sig),
            _ => None,
        }
    }

    pub fn as_field(&self) -> Option<&Type> {
        match self {
            Self::Field(ty) => Some(ty),
            _ => None,
        }
    }

    pub fn as_adt_constructor(&self) -> Option<&AdtConstructorSig> {
        match self {
            Self::AdtConstructor(sig) => Some(sig),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct Globals {
    /// Every global that has a [`GlobalSignature`], by name, in declaration order.
    signatures: IndexMap<Spur, GlobalSignature, FxBuildHasher>,
    /// Destructor (constructor field) name `Spur` → one entry per ADT
    /// declaring it. Lets `e.f` be classified as an ADT destructor. Different
    /// ADTs may share a field name; the receiver's type picks the entry.
    pub dtor_by_name: HashMap<Spur, Vec<DtorInfo>>,
}

impl Globals {
    pub fn resolve(&self, id: Spur) -> Option<&GlobalSignature> {
        self.signatures.get(&id)
    }

    /// The type parameters of the domain or ADT `id`, in declaration order.
    pub fn type_params(&self, id: Spur) -> Option<&[Spur]> {
        match self.resolve(id)? {
            GlobalSignature::Domain(params) | GlobalSignature::Adt(params) => Some(params),
            _ => None,
        }
    }

    /// As [`Self::type_params`], for the owner of a declaration that is being
    /// collected. An owner that is not there has a name that is declared twice,
    /// which is already reported.
    fn owner_params(&self, id: Spur) -> Vec<Spur> {
        self.type_params(id).unwrap_or_default().to_vec()
    }

    /// Every declared field name, in declaration order.
    pub fn field_names(&self) -> impl Iterator<Item = Spur> {
        self.signatures
            .iter()
            .filter(|(_, sig)| sig.as_field().is_some())
            .map(|(&name, _)| name)
    }
}

/// A name that is declared, for the check that none is declared twice.
#[derive(Debug, Clone, Copy)]
struct Declared {
    name: Spur,
    kind: GlobalKind,
    position: Position,
}

impl Declared {
    fn new(name: &IdnDecl, kind: GlobalKind) -> Self {
        Self {
            name: name.0.id(),
            kind,
            position: name.0.pos,
        }
    }
}

#[derive(Debug, Clone)]
pub struct GlobalsCollector<'i> {
    interner: &'i Interner,
    globals: Globals,
    /// Where each name of `globals` is declared.
    positions: HashMap<Spur, Position>,
    /// Named domain axioms. Global identifiers in Viper, unique program-wide.
    axiom_names: HashSet<Spur>,
    /// The names that have no signature: those of axioms, the fields of the ADTs, and
    /// their type parameters. These are scoped to their ADT, but like a local they may
    /// not reuse a global name.
    others: Vec<Declared>,
    errors: Vec<Message>,
}

impl<'i> GlobalsCollector<'i> {
    pub fn new(interner: &'i Interner) -> Self {
        Self {
            interner,
            globals: Globals::default(),
            positions: HashMap::default(),
            axiom_names: HashSet::default(),
            others: Vec::new(),
            errors: Vec::new(),
        }
    }

    pub fn finalize(mut self) -> Result<Globals, Vec<Message>> {
        // The names outside `Globals::signatures` clash with any global declared
        // anywhere in the file, so they can only be checked once all are in.
        let others = std::mem::take(&mut self.others);
        for &this in &others {
            if let Some(first) = self.global(this.name) {
                self.duplicate(this, first);
            } else if this.kind == GlobalKind::Axiom
                && self.globals.dtor_by_name.contains_key(&this.name)
            {
                let field = |o: &&Declared| o.name == this.name && o.kind == GlobalKind::AdtField;
                let field = *others.iter().find(field).expect("it is noted there");
                self.duplicate(this, field);
            }
        }
        if self.errors.is_empty() {
            Ok(self.globals)
        } else {
            Err(self.errors)
        }
    }

    /// The declaration of the global `name`.
    fn global(&self, name: Spur) -> Option<Declared> {
        Some(Declared {
            name,
            kind: self.globals.resolve(name)?.kind(),
            position: self.positions[&name],
        })
    }

    fn duplicate(&mut self, this: Declared, first: Declared) {
        let name = self.interner.resolve(&this.name);
        let error = Message::error(format!("the name `{name}` is declared twice"))
            .at(this.position)
            .label(format!("declared again as {}", this.kind))
            .context(first.position, format!("first declared as {}", first.kind));
        self.errors.push(error);
    }

    /// Notes a name without a signature, an error if it stands `again` in its scope.
    fn register_other(&mut self, name: &IdnDecl, kind: GlobalKind, again: bool) {
        let this = Declared::new(name, kind);
        let same = |o: &&Declared| o.name == this.name && o.kind == kind;
        if again && let Some(&first) = self.others.iter().rfind(same) {
            self.duplicate(this, first);
        }
        self.others.push(this);
    }

    fn register(&mut self, name: &IdnDecl, sig: GlobalSignature) {
        let this = Declared::new(name, sig.kind());
        if let Some(first) = self.global(this.name) {
            self.duplicate(this, first);
        } else {
            self.positions.insert(this.name, this.position);
            self.globals.signatures.insert(this.name, sig);
        }
    }
}

impl AstVisitor for GlobalsCollector<'_> {
    fn visit_field(&mut self, field: &super::Field) {
        self.register(
            &field.decl.idn,
            GlobalSignature::Field(Type::lower(&field.decl.ty, &[])),
        );
    }

    fn visit_predicate(&mut self, pred: &super::Predicate) {
        let sig = PredicateSig {
            params: pred
                .signature
                .args
                .iter()
                .map(|p| Type::lower(p.ty(), &[]))
                .collect(),
            has_body: pred.body.is_some(),
        };
        self.register(&pred.signature.name, GlobalSignature::Predicate(sig));
    }

    fn visit_function(&mut self, func: &super::Function) {
        let sig = FunctionSig {
            params: func
                .signature
                .args
                .iter()
                .map(|p| Type::lower(p.ty(), &[]))
                .collect(),
            ret: Type::lower(func.signature.ret[0].ty(), &[]),
        };
        self.register(&func.signature.name, GlobalSignature::Function(sig));
    }

    fn visit_method(&mut self, method: &super::Method) {
        let sig = MethodSig {
            params: method
                .signature
                .args
                .iter()
                .map(|p| Type::lower(p.ty(), &[]))
                .collect(),
            rets: method
                .signature
                .ret
                .iter()
                .map(|r| Type::lower(r.ty(), &[]))
                .collect(),
        };
        self.register(&method.signature.name, GlobalSignature::Method(sig));
    }

    fn visit_domain(&mut self, domain: &super::Domain) {
        let params = domain.params.iter().map(|p| p.0.id()).collect();
        self.register(&domain.name, GlobalSignature::Domain(params));
    }

    fn visit_adt(&mut self, adt: &super::Adt) {
        let mut seen = HashSet::default();
        for p in &adt.params {
            let again = !seen.insert(p.0.id());
            self.register_other(p, GlobalKind::TypeParam, again);
        }
        let params = adt.params.iter().map(|p| p.0.id()).collect();
        self.register(&adt.name, GlobalSignature::Adt(params));
    }

    fn visit_adt_constructor(&mut self, adt_cons: &super::AdtConstructor) {
        let adt = adt_cons.adt().id();
        // The ADT (registered before its constructors) supplies the set of bound
        // type parameters, so generic field/return types lower to `Generic`.
        let type_params = self.globals.owner_params(adt);
        let sig = AdtConstructorSig {
            params: adt_cons
                .signature
                .args
                .iter()
                .map(|p| Type::lower(p.ty(), &type_params))
                .collect(),
            ret: Type::lower(adt_cons.signature.ret[0].ty(), &type_params),
            adt,
        };
        // Register each field as a destructor. A name repeated within one ADT
        // is a duplicate; one shared with another ADT is legal Viper.
        for field in adt_cons.destructors() {
            let field_spur = field.idn.0.id();
            let owners = self.globals.dtor_by_name.entry(field_spur).or_default();
            let again = owners.iter().any(|d| d.adt == adt);
            if !again {
                owners.push(DtorInfo {
                    adt,
                    ty: Type::lower(&field.ty, &type_params),
                });
            }
            self.register_other(&field.idn, GlobalKind::AdtField, again);
        }
        self.register(
            &adt_cons.signature.name,
            GlobalSignature::AdtConstructor(sig),
        );
    }

    fn visit_domain_element(&mut self, elem: &super::DomainElement) {
        let func = match &elem.kind {
            super::DomainElementKind::Function(func) => func,
            // An axiom is not a callable global, but its name is an identifier.
            super::DomainElementKind::Axiom(ax) => {
                if let Some(name) = &ax.name {
                    let again = !self.axiom_names.insert(name.0.id());
                    self.register_other(name, GlobalKind::Axiom, again);
                }
                return;
            }
        };
        // The owning domain (registered before its elements) supplies the bound
        // type parameters, so generic arg/return types lower to `Generic`.
        let type_params = self.globals.owner_params(elem.domain.id());
        let sig = FunctionSig {
            params: func
                .signature
                .args
                .iter()
                .map(|p| Type::lower(p.ty(), &type_params))
                .collect(),
            ret: Type::lower(func.signature.ret[0].ty(), &type_params),
        };
        self.register(&func.signature.name, GlobalSignature::DomainFunction(sig));
    }

    fn visit_define(&mut self, define: &super::Define) {
        self.register(&define.name, GlobalSignature::Macro);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viper::{
        IdentCollector, viper_parser,
        visit::{AstVisitor, AstVisitorMut},
    };

    fn collect(input: &str) -> Result<Globals, Vec<Message>> {
        let mut program = viper_parser::vpr_program(input).expect("parse failed");
        let mut ident_collector = IdentCollector::default();
        ident_collector.visit(&mut program);
        let interner = ident_collector.finalize();
        let mut collector = GlobalsCollector::new(&interner);
        collector.visit(&program);
        collector.finalize()
    }

    fn assert_duplicate(input: &str, name: &str, this: GlobalKind, first: GlobalKind) {
        let errs = collect(input).expect_err("expected a duplicate identifier");
        let expected = |e: &Message| {
            e.text == format!("the name `{name}` is declared twice")
                && e.place.label == format!("declared again as {this}")
                && e.context[0].label == format!("first declared as {first}")
        };
        assert!(
            errs.iter().any(expected),
            "{input}: unexpected errors {errs:?}"
        );
    }

    #[test]
    fn adt_field_repeated_within_one_adt_is_duplicate() {
        // futures-util: two constructors of one (merged) ADT share a field name,
        // which Silicon reports as a duplicate and, at each use, as ambiguous.
        assert_duplicate(
            "adt s_Projection_dis26 {\n\
             s_Projection_dis26_cons(s_Projection_dis26_0: Int, s_Projection_dis26_1: Bool)\n\
             s_Projection_dis26_cons__a1(s_Projection_dis26_0: Bool)\n}",
            "s_Projection_dis26_0",
            GlobalKind::AdtField,
            GlobalKind::AdtField,
        );
        assert_duplicate(
            "adt A { A1(f: Int, f: Int) }",
            "f",
            GlobalKind::AdtField,
            GlobalKind::AdtField,
        );
    }

    #[test]
    fn adt_field_clashing_with_a_global_is_duplicate() {
        for (src, name, other) in [
            ("adt A { A1(f: Int) }\nfield f: Int", "f", GlobalKind::Field),
            (
                "adt A { A1(f: Int) }\nfunction f(): Int",
                "f",
                GlobalKind::Function,
            ),
            (
                "adt A { A1(f: Int) }\npredicate f(x: Ref)",
                "f",
                GlobalKind::Predicate,
            ),
            (
                "domain D { function f(): Int }\nadt A { A1(f: Int) }",
                "f",
                GlobalKind::DomainFunction,
            ),
            ("adt A { A1(A: Int) }", "A", GlobalKind::Adt),
            ("adt A { f(f: Int) }", "f", GlobalKind::AdtConstructor),
        ] {
            assert_duplicate(src, name, GlobalKind::AdtField, other);
        }
    }

    #[test]
    fn adt_field_shared_between_adts_is_legal() {
        assert!(collect("adt A { A1(f: Int) }\nadt B { B1(f: Bool) }").is_ok());
    }

    #[test]
    fn axiom_names_are_global() {
        assert_duplicate(
            "domain D { function d(): Int  axiom a { d() == 0 } }\n\
             domain E { function e(): Int  axiom a { e() == 0 } }",
            "a",
            GlobalKind::Axiom,
            GlobalKind::Axiom,
        );
        assert_duplicate(
            "function f(): Int\ndomain D { function d(): Int  axiom f { d() == 0 } }",
            "f",
            GlobalKind::Axiom,
            GlobalKind::Function,
        );
        // Unnamed axioms take no name.
        assert!(collect("domain D { function d(): Int  axiom { true } axiom { true } }").is_ok());
    }

    #[test]
    fn adt_type_parameter_clashes_are_duplicates() {
        assert_duplicate(
            "adt A[T, T] { A1(x: T) }",
            "T",
            GlobalKind::TypeParam,
            GlobalKind::TypeParam,
        );
        assert_duplicate(
            "function T(): Int\nadt A[T] { A1(x: T) }",
            "T",
            GlobalKind::TypeParam,
            GlobalKind::Function,
        );
        // Each ADT scopes its own parameters.
        assert!(collect("adt A[T] { A1(x: T) }\nadt B[T] { B1(y: T) }").is_ok());
    }
}
