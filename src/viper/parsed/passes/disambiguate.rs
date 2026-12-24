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
//! All in-place rewrites happen in one `AstVisitorMut`; errors are collected
//! and reported in bulk.

use crate::message::Message;
use crate::viper::{
    AssignRhs, Call, Exp, ExpCallKind, ExpKind, Globals, Ident, Name, globals::GlobalKind,
    interner::Interner, visit::AstVisitorMut,
};

struct Disambiguator<'i, 'g> {
    interner: &'i Interner,
    globals: &'g Globals,
    errors: Vec<Message>,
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

    fn error(&mut self, name: &Ident, text: String, label: &str) {
        let error = Message::error(text).at(name.pos).label(label);
        self.errors.push(error.about(&self.current));
    }
}

impl AstVisitorMut for Disambiguator<'_, '_> {
    fn enter_declaration(&mut self, decl: &mut crate::viper::Declaration) {
        self.current = crate::viper::units::unit_name_interned(decl, self.interner);
    }

    /// The call of a method becomes one. An annotated call is an expression, as in
    /// Viper.
    fn enter_assign_rhs(&mut self, rhs: &mut AssignRhs) {
        if let AssignRhs::Exp(exp) = rhs
            && exp.annotations.is_empty()
            && let ExpKind::Call(call) = &mut *exp.kind
            && let Some(sym) = self.globals.resolve(call.name.id())
            && sym.kind() == GlobalKind::Method
        {
            *rhs = AssignRhs::Call(call.name.clone(), std::mem::take(&mut call.args));
        }
    }

    fn exit_call(&mut self, call: &mut Call) {
        let id = call.name.id();
        let name = self.interner.resolve(&id);

        if let Some(sym) = self.globals.resolve(id) {
            match sym.kind() {
                // EXPRESSION CONTEXT: Valid callable targets
                GlobalKind::Function => call.kind = Some(ExpCallKind::Function),
                GlobalKind::DomainFunction => call.kind = Some(ExpCallKind::DomainFunction),
                GlobalKind::Predicate => call.kind = Some(ExpCallKind::Predicate),
                GlobalKind::AdtConstructor => call.kind = Some(ExpCallKind::AdtConstructor),

                // INVALID: Trying to use a Statement inside an Expression!
                kind @ GlobalKind::Method => {
                    let text = format!("{kind} `{name}` cannot be called inside an expression");
                    self.error(&call.name, text, "only a statement can call a method");
                }

                // INVALID: Targets that cannot be called at all (Fields, Domains, etc.)
                actual_kind => {
                    let text = format!("cannot call `{name}`, which is a {actual_kind}");
                    self.error(&call.name, text, "not callable");
                }
            }
        } else {
            // UNRESOLVED IDENTIFIER
            self.error(
                &call.name,
                format!("cannot find `{name}` in this program"),
                "not declared",
            );
        }
    }

    fn exit_exp_kind(&mut self, exp: &mut ExpKind) {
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
            let ctor = Ident {
                pos: field_name.pos,
                name: Name::Interned(ctor),
            };
            let placeholder = Exp::new(base.pos, ExpKind::Result);
            let base = std::mem::replace(base, placeholder);
            *exp = ExpKind::AdtDiscriminator(base, ctor);
        } else if self.globals.dtor_by_name.contains_key(&id) {
            // `e.f` where `f` is an ADT destructor (constructor field).
            let field_name = field_name.clone();
            let placeholder = Exp::new(base.pos, ExpKind::Result);
            let base = std::mem::replace(base, placeholder);
            *exp = ExpKind::AdtDestructor(base, field_name);
        } else {
            let name = self.interner.resolve(&id);
            match self.globals.resolve(id) {
                Some(sym) => {
                    let text = format!("`{name}` is a {}, not a field", sym.kind());
                    self.error(field_name, text, "not a field")
                }
                None => {
                    let text = format!("cannot find the field `{name}` in this program");
                    self.error(field_name, text, "not declared")
                }
            }
        }
    }
}

/// Resolve every call and field reference. Each error names the declaration it was found
/// in. The macros must be expanded.
pub fn disambiguate(
    program: &mut crate::viper::Program,
    interner: &Interner,
    globals: &Globals,
) -> Result<(), Vec<Message>> {
    let mut disambiguator = Disambiguator::new(interner, globals);
    disambiguator.visit(program);
    if disambiguator.errors.is_empty() {
        Ok(())
    } else {
        Err(disambiguator.errors)
    }
}
