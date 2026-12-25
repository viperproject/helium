//! The annotations Helium gives a meaning to.
//!
//! The parser keeps every annotation where it was written
//! ([`Annotations`]) and knows none of them. An annotation means something
//! only to the code that looks its key up; any other is ignored, as Viper
//! ignores those no backend or plugin asks for, so a file annotated for
//! another tool still verifies.
//!
//! Keys that start with [`NAMESPACE`] are the exception: they are Helium's
//! own, so one Helium does not know is a mistake in the file, not something
//! meant for another tool. The ones it knows are listed here, each with where
//! it may be written and what its values must be.
//!
//! Of Viper's own keys, Helium gives a meaning to [`OPAQUE`] and [`REVEAL`]. One of
//! them where it means nothing is ignored, as in Silicon.

use nonmax::NonMaxU32;

use crate::message::Message;
use crate::viper::parsed::ast::*;
use crate::viper::unsupported::mentions_acc;
use crate::viper::visit::AstVisitor;

/// The prefix of the keys that are Helium's own.
pub const NAMESPACE: &str = "helium.";

/// On a quantifier: for each of its trigger sets, in source order, how long a
/// chain of instances made by matches of that set may be ([`InstDepth`]). A
/// set of depth `n` does not match a term that has `n` such instances on the
/// way to it. Each value is a number or `"inf"`:
///
/// ```viper
/// @helium.depth("inf", "1") forall m: M, k: K, v: V, j: K ::
///   { get(set(m, k, v), j) } { set(m, k, v), get(m, j) } ..
/// ```
///
/// It changes how the quantifier is instantiated, not what it says: it is the
/// same quantifier whatever depths it states. Where one quantifier is
/// written in several places with different depths (a loop invariant and a
/// precondition), each trigger set has the largest depth stated for it.
///
/// Instances are counted by the shape of the quantifier: two quantifiers that
/// differ only in the values they mention (the same frame condition over `m1`
/// and over `m2`) count as one, and an instance of either is on the way for
/// both. The depth is still that of the quantifier whose trigger set matches.
pub const DEPTH: &str = "helium.depth";

/// `@opaque()` on a function: a call sees its postcondition but not its body, except a
/// call with [`REVEAL`]. Viper's own key.
pub const OPAQUE: &str = "opaque";

/// `@reveal()` on a call of an [`OPAQUE`] function, wherever the call stands: this call
/// sees the body. Viper's own key.
pub const REVEAL: &str = "reveal";

/// What [`DEPTH`] states for one trigger set.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum InstDepth {
    /// Nothing: the verifier's default.
    #[default]
    Default,
    /// A number. `"0"` keeps the e-graph from matching the trigger set; a
    /// solver the proof falls back on is still given it.
    Limit(NonMaxU32),
    /// `"inf"`: no limit of its own. The verifier's bound on every instance
    /// still holds.
    Unbounded,
}

impl InstDepth {
    /// One value of the annotation, or what is wrong with it.
    fn parse(value: &str) -> Result<Self, &'static str> {
        match value {
            "inf" => Ok(InstDepth::Unbounded),
            // Digits only: `from_str` also takes a sign.
            n if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => n
                .parse()
                .map(InstDepth::Limit)
                .map_err(|_| "takes a number below 2^32 - 1 or \"inf\" for each trigger set"),
            _ => Err("takes a number or \"inf\" for each trigger set"),
        }
    }
}

/// An error at `annotation`, which Helium knows, with what is wrong with this use of it.
fn misused(annotation: &Annotation, problem: &str) -> Message {
    Message::error(format!("`@{}` {problem}", annotation.key)).at(annotation.pos)
}

/// What [`DEPTH`] states for a quantifier with `trigger_sets` trigger sets: the
/// default for each, if it is not there.
pub fn inst_depths(
    annotations: &Annotations,
    trigger_sets: usize,
) -> Result<Vec<InstDepth>, Message> {
    let mut stated = annotations.0.iter().filter(|a| a.key == DEPTH);
    let Some(annotation) = stated.next() else {
        return Ok(vec![InstDepth::Default; trigger_sets]);
    };
    // Viper merges the values of two annotations with one key. Not here: two
    // that each state a part would read as one that states the whole (one
    // before a macro's use, one in the macro).
    if let Some(again) = stated.next() {
        return Err(misused(again, "is stated twice").context(annotation.pos, "first stated here"));
    }
    let values = &annotation.values;
    if values.len() != trigger_sets {
        return Err(misused(
            annotation,
            "needs exactly one value for each trigger set of the quantifier",
        ));
    }
    let depth =
        |value: &str| InstDepth::parse(value).map_err(|problem| misused(annotation, problem));
    values.iter().map(|value| depth(value)).collect()
}

/// The first misused annotation in `decl` as it is written, in source order:
/// a key of Helium's that it does not know, or [`DEPTH`] before a member or a
/// statement. What [`DEPTH`] is on where it is before an expression is only
/// known later ([`check_depths`]).
pub fn check_declaration(decl: &Declaration) -> Result<(), Message> {
    let mut check = Written(Ok(()));
    check.visit(decl);
    check.0
}

/// The first misuse of [`DEPTH`] in `decl`, in source order. For a declaration
/// whose macros are expanded and whose calls are resolved: an annotation before
/// a macro's use is on what the macro expands to, and a `forall` over a
/// predicate is a quantified permission.
pub fn check_depths(decl: &Declaration) -> Result<(), Message> {
    let mut check = Expanded(Ok(()));
    check.visit(decl);
    check.0
}

/// [`check_declaration`]. First error wins: a visitor has no early exit.
struct Written(Result<(), Message>);

impl Written {
    fn node(&mut self, annotations: &Annotations, on_expression: bool) {
        if self.0.is_err() {
            return;
        }
        self.0 = annotations
            .0
            .iter()
            .try_for_each(|annotation| match annotation.key.as_str() {
                DEPTH if on_expression => Ok(()),
                DEPTH => Err(misused(annotation, "is for a quantifier")),
                key if key.starts_with(NAMESPACE) => {
                    Err(Message::error(format!("unknown annotation `@{key}`"))
                        .at(annotation.pos)
                        .note(format!(
                            "keys that start with `{NAMESPACE}` are Helium's own"
                        )))
                }
                _ => Ok(()),
            });
    }
}

impl AstVisitor for Written {
    fn visit_exp(&mut self, exp: &Exp) {
        self.node(&exp.annotations, true);
        self.visit(&exp.kind);
    }

    /// Those of everything that is not an expression.
    fn visit_annotations(&mut self, annotations: &Annotations) {
        self.node(annotations, false);
    }
}

/// [`check_depths`]. First error wins: a visitor has no early exit.
struct Expanded(Result<(), Message>);

impl AstVisitor for Expanded {
    fn visit_exp(&mut self, exp: &Exp) {
        if self.0.is_ok()
            && let Some(annotation) = exp.annotations.get(DEPTH)
        {
            self.0 = match &*exp.kind {
                // Unsupported on a quantified permission: lowering reports
                // that, and says why.
                ExpKind::Quantifier(QuantifierKind::Forall, _, _, body) if mentions_acc(body) => {
                    Ok(())
                }
                ExpKind::Quantifier(_, _, triggers, _) => {
                    inst_depths(&exp.annotations, triggers.len()).map(drop)
                }
                _ => Err(misused(annotation, "is for a quantifier")),
            };
        }
        self.visit(&exp.kind);
    }

    /// Those of everything that is not an expression.
    fn visit_annotations(&mut self, annotations: &Annotations) {
        if self.0.is_ok()
            && let Some(annotation) = annotations.get(DEPTH)
        {
            self.0 = Err(misused(annotation, "is for a quantifier"));
        }
    }
}
