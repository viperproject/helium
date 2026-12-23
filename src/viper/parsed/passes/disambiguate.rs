//! Disambiguation Pass
//!
//! Resolves syntactic ambiguities in the parsed Viper AST against the
//! pre-computed [`Globals`].
//!
//! The Viper grammar leaves several constructs ambiguous on the way out of
//! the parser; this pass classifies them by looking up the names they
//! reference:
//!
//! * Generic call nodes `f(x)` get tagged with the callee's kind
//!   (function, predicate, ADT constructor).
//! * A right-hand side `f(x)` of an assignment becomes an `AssignRhs::Call`
//!   when `f` is a method.
//! * Field accesses `e.f` are validated against the globals table — `f`
//!   must resolve to a Viper field. (ADT-destructor recognition is
//!   deferred until the globals collector tracks destructor names.)
//!
//! All in-place rewrites happen under `walk_mut_*`; errors are collected
//! and reported in bulk.

use crate::viper::{
    AssignRhs, Call, Exp, ExpCallKind, ExpKind, Globals, Ident,
    globals::GlobalKind,
    interner::Interner,
    parsed::ast::InferenceType,
    walk::{AstWalkable, AstWalkerMut},
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DisambiguationError {
    UnresolvedCallable(String),
    StatementCallInExpression(String, GlobalKind),
    NotCallable(String, GlobalKind),
    UnknownField(String),
    NotAField(String, GlobalKind),
}

impl std::fmt::Display for DisambiguationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DisambiguationError::UnresolvedCallable(name) => {
                write!(f, "cannot find callable `{name}`")
            }
            DisambiguationError::StatementCallInExpression(name, kind) => {
                write!(f, "{kind} `{name}` cannot be called inside an expression")
            }
            DisambiguationError::NotCallable(name, kind) => {
                write!(f, "cannot call `{name}` because it is a {kind}")
            }
            DisambiguationError::UnknownField(name) => {
                write!(f, "unknown field `{name}`")
            }
            DisambiguationError::NotAField(name, kind) => {
                write!(f, "`{name}` is a {kind}, not a field")
            }
        }
    }
}

impl std::error::Error for DisambiguationError {}

struct Disambiguator<'i, 'g> {
    interner: &'i Interner,
    globals: &'g Globals,
    /// Each error paired with the declaration it was found in, so the caller can
    /// reject that declaration alone instead of the file.
    errors: Vec<(String, DisambiguationError)>,
    /// The declaration currently being walked.
    current: String,
}

impl<'i, 'g> Disambiguator<'i, 'g> {
    fn new(interner: &'i Interner, globals: &'g Globals) -> Self {
        Self {
            interner,
            globals,
            errors: Vec::new(),
            current: String::new(),
        }
    }

    fn error(&mut self, e: DisambiguationError) {
        let owner = self.current.clone();
        self.errors.push((owner, e));
    }
}

impl<'i, 'g> AstWalkerMut<'_> for Disambiguator<'i, 'g> {
    fn walk_mut_declaration(&mut self, decl: &'_ mut crate::viper::Declaration) {
        self.current = crate::viper::units::unit_name_interned(decl, self.interner);
        decl.walk_mut_children(self);
    }

    /// The call of a method becomes one. An annotated call is an expression, as in
    /// Viper.
    fn walk_mut_assign_rhs(&mut self, rhs: &'_ mut AssignRhs) {
        if let AssignRhs::Exp(exp) = rhs
            && exp.annotations.is_empty()
            && let ExpKind::Call(call) = &mut *exp.kind
            && let Some(sym) = self.globals.resolve(call.name.id())
            && sym.kind() == GlobalKind::Method
        {
            *rhs = AssignRhs::Call(call.name.clone(), std::mem::take(&mut call.args));
        }
        rhs.walk_mut_children(self);
    }

    fn walk_mut_exp_call(&mut self, call: &'_ mut Call) {
        for arg in &mut call.args {
            arg.walk_mut(self);
        }

        let id = call.name.id();
        let call_tgt_name = || self.interner.resolve(&id).to_string();

        if let Some(sym) = self.globals.resolve(id) {
            match sym.kind() {
                // EXPRESSION CONTEXT: Valid callable targets
                GlobalKind::Function => call.kind = Some(ExpCallKind::Function),
                GlobalKind::DomainFunction => call.kind = Some(ExpCallKind::DomainFunction),
                GlobalKind::Predicate => call.kind = Some(ExpCallKind::Predicate),
                GlobalKind::AdtConstructor => call.kind = Some(ExpCallKind::AdtConstructor),

                // INVALID: Trying to use a Statement inside an Expression!
                kind @ GlobalKind::Method => {
                    self.error(DisambiguationError::StatementCallInExpression(
                        call_tgt_name(),
                        kind,
                    ));
                }

                // INVALID: Targets that cannot be called at all (Fields, Domains, etc.)
                actual_kind => {
                    self.error(DisambiguationError::NotCallable(
                        call_tgt_name(),
                        actual_kind,
                    ));
                }
            }
        } else {
            // UNRESOLVED IDENTIFIER
            self.error(DisambiguationError::UnresolvedCallable(call_tgt_name()));
        }
    }

    fn walk_mut_exp_kind(&mut self, exp: &'_ mut ExpKind) {
        exp.walk_mut_children(self);

        // Field-access classification: `e.f` is either a Viper field
        // access, an ADT discriminator (`e.is<Ctor>`), or (later) an ADT
        // destructor. Discriminators are recognised by the `is` prefix +
        // a known constructor; everything unrecognised is a field error.
        let ExpKind::Field(base, field_name) = exp else {
            return;
        };
        let id = field_name.id();
        let is_field = self.globals.resolve(id).map(|sym| sym.kind()) == Some(GlobalKind::Field);
        if is_field {
            // ok — a genuine field access.
        } else if let Some(ctor) = self
            .interner
            .resolve(&id)
            .strip_prefix("is")
            .and_then(|c| self.interner.get(c))
            .filter(|&c| {
                self.globals.resolve(c).map(|sym| sym.kind()) == Some(GlobalKind::AdtConstructor)
            })
        {
            // `e.is<Ctor>` → discriminator on `Ctor`.
            let placeholder = Exp {
                ty: InferenceType::Unknown,
                kind: Box::new(ExpKind::Result),
                annotations: Default::default(),
            };
            let base = std::mem::replace(base, placeholder);
            *exp = ExpKind::AdtDiscriminator(base, Ident::Interned(ctor));
        } else if self.globals.dtor_by_name.contains_key(&id) {
            // `e.f` where `f` is an ADT destructor (constructor field).
            let field_name = field_name.clone();
            let placeholder = Exp {
                ty: InferenceType::Unknown,
                kind: Box::new(ExpKind::Result),
                annotations: Default::default(),
            };
            let base = std::mem::replace(base, placeholder);
            *exp = ExpKind::AdtDestructor(base, field_name);
        } else {
            let name = self.interner.resolve(&id).to_string();
            match self.globals.resolve(id) {
                Some(sym) => {
                    let kind = sym.kind();
                    self.error(DisambiguationError::NotAField(name, kind))
                }
                None => self.error(DisambiguationError::UnknownField(name)),
            }
        }
    }
}

/// Resolve every call and field reference, reporting each failure against the
/// declaration it was found in. The macros must be expanded.
pub fn disambiguate_reporting(
    program: &mut crate::viper::Program,
    interner: &Interner,
    globals: &Globals,
) -> Vec<(String, DisambiguationError)> {
    let mut disambiguator = Disambiguator::new(interner, globals);
    program.walk_mut(&mut disambiguator);
    disambiguator.errors
}

/// All-or-nothing disambiguation, discarding the declaration names.
pub fn disambiguate(
    program: &mut crate::viper::Program,
    interner: &Interner,
    globals: &Globals,
) -> Result<(), Vec<DisambiguationError>> {
    let errors = disambiguate_reporting(program, interner, globals);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.into_iter().map(|(_, e)| e).collect())
    }
}
