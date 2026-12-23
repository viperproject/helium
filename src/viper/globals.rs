use std::fmt;

use crate::dhash::{HashMap, HashSet};

use indexmap::IndexMap;
use lasso::Spur;
use rustc_hash::FxBuildHasher;

use crate::viper::{
    IdnDecl,
    interner::Interner,
    typed::{BuiltinCollection, Type},
    walk::AstWalker,
};

/// Rewrite references to a bound type parameter into `Type::Generic`. The parser
/// emits every named type as `Type::Domain(name, args)`, so a type-parameter use
/// like `T` arrives as `Domain(T, [])`. Within a generic domain/ADT, such a
/// nullary domain whose name is one of the declared parameters is actually a
/// type variable; this turns it into `Generic(T)` so type inference can
/// instantiate it. Recurses into type arguments (e.g. `List[T]`).
fn genericize(ty: Type, params: &HashSet<Spur>) -> Type {
    match ty {
        Type::Domain(id, args) if args.is_empty() && params.contains(&id.0) => Type::Generic(id),
        Type::Domain(id, args) => Type::Domain(
            id,
            args.into_iter().map(|a| genericize(a, params)).collect(),
        ),
        Type::Collection(c) => {
            let g = |t: Box<Type>| Box::new(genericize(*t, params));
            Type::Collection(match c {
                BuiltinCollection::Seq(t) => BuiltinCollection::Seq(g(t)),
                BuiltinCollection::Set(t) => BuiltinCollection::Set(g(t)),
                BuiltinCollection::MultiSet(t) => BuiltinCollection::MultiSet(g(t)),
                BuiltinCollection::Map(k, v) => BuiltinCollection::Map(g(k), g(v)),
            })
        }
        other => other,
    }
}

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

    pub fn as_function(&self) -> Option<&FunctionSig> {
        match self {
            Self::Function(sig) => Some(sig),
            _ => None,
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

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DuplicateGlobalError {
    pub name: String,
    pub this: GlobalKind,
    pub other: GlobalKind,
}

impl fmt::Display for DuplicateGlobalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Duplicate global definition: `{}` is defined as {}, but was already defined as {}",
            self.name, self.this, self.other
        )
    }
}

impl std::error::Error for DuplicateGlobalError {}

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
    fn owner_params(&self, id: Spur) -> HashSet<Spur> {
        self.type_params(id)
            .unwrap_or_default()
            .iter()
            .copied()
            .collect()
    }

    /// Every declared field name, in declaration order.
    pub fn field_names(&self) -> impl Iterator<Item = Spur> {
        self.signatures
            .iter()
            .filter(|(_, sig)| sig.as_field().is_some())
            .map(|(&name, _)| name)
    }
}

#[derive(Debug, Clone)]
pub struct GlobalsCollector<'i> {
    interner: &'i Interner,
    globals: Globals,
    /// Named domain axioms. Global identifiers in Viper, unique program-wide.
    axiom_names: HashSet<Spur>,
    /// Every ADT's type parameters. Scoped to their ADT, but like a local they
    /// may not reuse a global name.
    adt_type_params: Vec<Spur>,
    errors: Vec<DuplicateGlobalError>,
}

impl<'i> GlobalsCollector<'i> {
    pub fn new(interner: &'i Interner) -> Self {
        Self {
            interner,
            globals: Globals::default(),
            axiom_names: HashSet::default(),
            adt_type_params: Vec::new(),
            errors: Vec::new(),
        }
    }

    pub fn finalize(mut self) -> Result<Globals, Vec<DuplicateGlobalError>> {
        // The names outside `Globals::signatures` clash with any global declared
        // anywhere in the file, so they can only be checked once all are in.
        let mut late: Vec<(Spur, GlobalKind)> = Vec::new();
        late.extend(
            self.globals
                .dtor_by_name
                .keys()
                .map(|&f| (f, GlobalKind::AdtField)),
        );
        late.extend(self.axiom_names.iter().map(|&a| (a, GlobalKind::Axiom)));
        late.extend(
            self.adt_type_params
                .iter()
                .map(|&t| (t, GlobalKind::TypeParam)),
        );
        for (id, this) in late {
            let other = match self.globals.resolve(id) {
                Some(sig) => sig.kind(),
                None if this == GlobalKind::Axiom
                    && self.globals.dtor_by_name.contains_key(&id) =>
                {
                    GlobalKind::AdtField
                }
                None => continue,
            };
            self.duplicate(id, this, other);
        }
        if self.errors.is_empty() {
            Ok(self.globals)
        } else {
            Err(self.errors)
        }
    }

    fn duplicate(&mut self, id: Spur, this: GlobalKind, other: GlobalKind) {
        self.errors.push(DuplicateGlobalError {
            name: self.interner.resolve(&id).to_string(),
            this,
            other,
        });
    }

    fn register(&mut self, name: &IdnDecl, sig: GlobalSignature) {
        let id = name.0.id();
        if let Some(other) = self.globals.resolve(id) {
            self.duplicate(id, sig.kind(), other.kind());
        } else {
            self.globals.signatures.insert(id, sig);
        }
    }
}

impl<'ast, 'i> AstWalker<'ast> for GlobalsCollector<'i> {
    fn walk_field(&mut self, field: &'ast super::Field) {
        self.register(
            &field.0.idn,
            GlobalSignature::Field(Type::from(&field.0.ty)),
        );
    }

    fn walk_predicate(&mut self, pred: &'ast super::Predicate) {
        let sig = PredicateSig {
            params: pred
                .signature
                .args
                .iter()
                .map(|p| Type::from(p.ty()))
                .collect(),
            has_body: pred.body.is_some(),
        };
        self.register(&pred.signature.name, GlobalSignature::Predicate(sig));
    }

    fn walk_function(&mut self, func: &'ast super::Function) {
        let sig = FunctionSig {
            params: func
                .signature
                .args
                .iter()
                .map(|p| Type::from(p.ty()))
                .collect(),
            ret: Type::from(func.signature.ret[0].ty()),
        };
        self.register(&func.signature.name, GlobalSignature::Function(sig));
    }

    fn walk_method(&mut self, method: &'ast super::Method) {
        let sig = MethodSig {
            params: method
                .signature
                .args
                .iter()
                .map(|p| Type::from(p.ty()))
                .collect(),
            rets: method
                .signature
                .ret
                .iter()
                .map(|r| Type::from(r.ty()))
                .collect(),
        };
        self.register(&method.signature.name, GlobalSignature::Method(sig));
    }

    fn walk_domain(&mut self, domain: &'ast super::Domain) {
        let params = domain.params.iter().map(|p| p.0.id()).collect();
        self.register(&domain.name, GlobalSignature::Domain(params));
    }

    fn walk_adt(&mut self, adt: &'ast super::Adt) {
        let mut seen = HashSet::default();
        for p in &adt.params {
            let id = p.0.id();
            if !seen.insert(id) {
                self.duplicate(id, GlobalKind::TypeParam, GlobalKind::TypeParam);
            }
            self.adt_type_params.push(id);
        }
        let params = adt.params.iter().map(|p| p.0.id()).collect();
        self.register(&adt.name, GlobalSignature::Adt(params));
    }

    fn walk_adt_constructor(&mut self, adt_cons: &'ast super::AdtConstructor) {
        let adt = adt_cons.adt().id();
        // The ADT (registered before its constructors) supplies the set of bound
        // type parameters, so generic field/return types lower to `Generic`.
        let type_params = self.globals.owner_params(adt);
        let sig = AdtConstructorSig {
            params: adt_cons
                .signature
                .args
                .iter()
                .map(|p| genericize(Type::from(p.ty()), &type_params))
                .collect(),
            ret: genericize(Type::from(adt_cons.signature.ret[0].ty()), &type_params),
            adt,
        };
        // Register each field as a destructor. A name repeated within one ADT
        // is a duplicate; one shared with another ADT is legal Viper.
        for field in adt_cons.destructors() {
            let field_spur = field.idn.0.id();
            let owners = self.globals.dtor_by_name.entry(field_spur).or_default();
            if owners.iter().any(|d| d.adt == adt) {
                self.duplicate(field_spur, GlobalKind::AdtField, GlobalKind::AdtField);
                continue;
            }
            owners.push(DtorInfo {
                adt,
                ty: genericize(Type::from(&field.ty), &type_params),
            });
        }
        self.register(
            &adt_cons.signature.name,
            GlobalSignature::AdtConstructor(sig),
        );
    }

    fn walk_domain_element(&mut self, elem: &'ast super::DomainElement) {
        let func = match &elem.kind {
            super::DomainElementKind::Function(func) => func,
            // An axiom is not a callable global, but its name is an identifier.
            super::DomainElementKind::Axiom(ax) => {
                if let Some(name) = &ax.name {
                    let id = name.0.id();
                    if !self.axiom_names.insert(id) {
                        self.duplicate(id, GlobalKind::Axiom, GlobalKind::Axiom);
                    }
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
                .map(|p| genericize(Type::from(p.ty()), &type_params))
                .collect(),
            ret: genericize(Type::from(func.signature.ret[0].ty()), &type_params),
        };
        self.register(&func.signature.name, GlobalSignature::DomainFunction(sig));
    }

    fn walk_define(&mut self, define: &'ast super::Define) {
        self.register(&define.name, GlobalSignature::Macro);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viper::{IdentCollector, viper_parser, walk::AstWalkable};

    fn collect(input: &str) -> Result<Globals, Vec<DuplicateGlobalError>> {
        let mut program = viper_parser::vpr_program(input).expect("parse failed");
        let mut ident_collector = IdentCollector::default();
        program.walk_mut(&mut ident_collector);
        let interner = ident_collector.finalize();
        let mut collector = GlobalsCollector::new(&interner);
        program.walk(&mut collector);
        collector.finalize()
    }

    fn assert_duplicate(input: &str, name: &str, this: GlobalKind) {
        let errs = collect(input).expect_err("expected a duplicate identifier");
        assert!(
            errs.iter().any(|e| e.name == name && e.this == this),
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
        );
        assert_duplicate("adt A { A1(f: Int, f: Int) }", "f", GlobalKind::AdtField);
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
            let errs = collect(src).expect_err("expected a duplicate identifier");
            let expected = DuplicateGlobalError {
                name: name.to_string(),
                this: GlobalKind::AdtField,
                other,
            };
            assert!(
                errs.contains(&expected),
                "{src}: unexpected errors {errs:?}"
            );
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
        );
        assert_duplicate(
            "function f(): Int\ndomain D { function d(): Int  axiom f { d() == 0 } }",
            "f",
            GlobalKind::Axiom,
        );
        // Unnamed axioms take no name.
        assert!(collect("domain D { function d(): Int  axiom { true } axiom { true } }").is_ok());
    }

    #[test]
    fn adt_type_parameter_clashes_are_duplicates() {
        assert_duplicate("adt A[T, T] { A1(x: T) }", "T", GlobalKind::TypeParam);
        assert_duplicate(
            "function T(): Int\nadt A[T] { A1(x: T) }",
            "T",
            GlobalKind::TypeParam,
        );
        // Each ADT scopes its own parameters.
        assert!(collect("adt A[T] { A1(x: T) }\nadt B[T] { B1(y: T) }").is_ok());
    }
}
