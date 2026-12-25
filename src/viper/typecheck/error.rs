use rusttyc::{TcErr, TcKey};

use super::lattice::{TcTypeErr, ViperTcType, type_to_tc};
use crate::message::Message;
use crate::position::Position;
use crate::viper::interner::Interner;
use crate::viper::typed::Type;
use crate::viper::visit::{AstVisitable, AstVisitor};
use crate::viper::{Exp, InferenceType};

/// An error while the types of an expression are inferred. In a box, because each level of
/// a nested expression has several results with it on the stack.
pub(super) struct TypeError(Box<Kind>);

enum Kind {
    Message(Message),
    /// The solver knows an expression only by its key, so its errors are put into words
    /// where the whole expression is at hand ([`TypeError::explain`]). With the position
    /// of the innermost expression around it.
    Solver(TcErr<ViperTcType>, Option<Position>),
}

impl From<Message> for TypeError {
    fn from(message: Message) -> Self {
        TypeError(Box::new(Kind::Message(message)))
    }
}

impl From<TcErr<ViperTcType>> for TypeError {
    fn from(error: TcErr<ViperTcType>) -> Self {
        TypeError(Box::new(Kind::Solver(error, None)))
    }
}

impl TypeError {
    pub(super) fn at(self, position: Position) -> Self {
        TypeError(Box::new(match *self.0 {
            Kind::Message(message) => Kind::Message(message.at(position)),
            Kind::Solver(error, inner) => Kind::Solver(error, inner.or(Some(position))),
        }))
    }

    /// This error where the type of an expression is found after what is expected of it.
    /// Else it is the other way around, and the solver has the older one first.
    pub(super) fn found_late(self) -> Self {
        TypeError(Box::new(match *self.0 {
            Kind::Solver(TcErr::Bound(key, None, TcTypeErr::Mismatch(old, new)), around) => {
                let mismatch = TcTypeErr::Mismatch(new, old);
                Kind::Solver(TcErr::Bound(key, None, mismatch), around)
            }
            error => error,
        }))
    }

    /// The message for this error in `checked`, all that was given to the solver.
    pub(super) fn explain(self, checked: &impl AstVisitable, interner: &Interner) -> Message {
        let (error, around) = match *self.0 {
            Kind::Message(message) => return message,
            Kind::Solver(error, around) => (error, around),
        };
        let position = |key| position_of(key, checked);
        let error_at = |place: Option<Position>, text: &str| match place {
            Some(place) => Message::error(text).at(place),
            None => Message::error(text),
        };
        match error {
            // The two are equal in rank, such as the sides of an `==`.
            TcErr::KeyEquation(left, right, TcTypeErr::Mismatch(l, r))
            | TcErr::Bound(left, Some(right), TcTypeErr::Mismatch(l, r))
                if let (Some(l_pos), Some(r_pos)) = (position(left), position(right)) =>
            {
                Message::error("mismatched types")
                    .at(r_pos)
                    .label(format!("this is {}", viper_name(&r, interner)))
                    .context(l_pos, format!("this is {}", viper_name(&l, interner)))
            }
            TcErr::Bound(key, None, TcTypeErr::Mismatch(found, expected))
                if let Some(place) = position(key) =>
            {
                Message::error("mismatched types").at(place).label(format!(
                    "expected {}, found {}",
                    viper_name(&expected, interner),
                    viper_name(&found, interner)
                ))
            }
            TcErr::KeyEquation(_, _, TcTypeErr::Mismatch(l, r))
            | TcErr::Bound(_, _, TcTypeErr::Mismatch(l, r)) => error_at(around, "mismatched types")
                .label(format!(
                    "{} and {} meet here",
                    viper_name(&l, interner),
                    viper_name(&r, interner)
                )),
            TcErr::Construction(key, _, TcTypeErr::Abstract)
            | TcErr::ChildConstruction(key, _, _, TcTypeErr::Abstract) => {
                let (place, label) = match position(key) {
                    Some(place) => (Some(place), "nothing says which type this has"),
                    None => (around, "nothing says which type a part of this has"),
                };
                error_at(place, "the type of an expression is not known")
                    .label(label)
                    .note("a type can be written, as in `Seq[Int]()`")
            }
            other => error_at(around, &format!("the types do not fit: {other:?}")),
        }
    }
}

/// The position of the expression in `checked` that has the type `key`.
fn position_of(key: TcKey, checked: &impl AstVisitable) -> Option<Position> {
    struct Find(TcKey, Option<Position>);
    impl AstVisitor for Find {
        fn enter_exp(&mut self, exp: &Exp) {
            if exp.ty == InferenceType::Infer(self.0) {
                self.1.get_or_insert(exp.pos);
            }
        }
    }
    let mut find = Find(key, None);
    find.visit(checked);
    find.1
}

/// A solver type variant as Viper spells it, in backticks. Only the head is
/// known (type arguments are separate solver keys), so a generic ADT or domain
/// shows its arguments as `_`.
fn viper_name(ty: &ViperTcType, interner: &Interner) -> String {
    match ty {
        ViperTcType::Bool => "`Bool`".to_string(),
        ViperTcType::Int => "`Int`".to_string(),
        ViperTcType::Real => "`Perm`".to_string(),
        ViperTcType::Ref => "`Ref`".to_string(),
        ViperTcType::Numeric(_) => "a number (`Int` or `Perm`)".to_string(),
        ViperTcType::Domain(id, 0) => format!("`{}`", interner.resolve(&id.0)),
        ViperTcType::Domain(id, n) => format!(
            "`{}[{}]`",
            interner.resolve(&id.0),
            vec!["_"; *n].join(", ")
        ),
        ViperTcType::Generic(id) => format!("`{}`", interner.resolve(&id.0)),
        ViperTcType::Top => "`_`".to_string(),
        ViperTcType::Seq => "`Seq[_]`".to_string(),
        ViperTcType::Set => "`Set[_]`".to_string(),
        ViperTcType::Map => "`Map[_, _]`".to_string(),
        ViperTcType::Multiset => "`Multiset[_]`".to_string(),
        ViperTcType::Collection => {
            "a collection (`Seq[_]`, `Set[_]`, `Map[_, _]` or `Multiset[_]`)".to_string()
        }
        ViperTcType::AnySet => "a set or multiset (`Set[_]` or `Multiset[_]`)".to_string(),
        ViperTcType::Indexable => "an indexable collection (`Seq[_]` or `Map[_, _]`)".to_string(),
    }
}

/// `ty` as [`viper_name`] spells it.
pub(super) fn type_name(ty: &Type, interner: &Interner) -> String {
    viper_name(&type_to_tc(ty), interner)
}

// Errors that are found in several places.

pub(super) fn no_field(name: &str) -> Message {
    Message::error(format!("cannot find the field `{name}` in this program")).label("not declared")
}

pub(super) fn not_declared(name: &str) -> Message {
    Message::error(format!("cannot find `{name}` in this scope")).label("not declared")
}

pub(super) fn no_label(name: &str) -> Message {
    Message::error(format!("cannot find the label `{name}` in this method"))
}

pub(super) fn already_declared(name: &str) -> Message {
    Message::error(format!("the name `{name}` is declared already"))
}

pub(super) fn predicate_as_value(name: &str) -> Message {
    Message::error(format!("the predicate `{name}` is used as a value"))
        .label("a predicate is an assertion")
}

/// `fold`, `unfold` or `unfolding` of an abstract predicate.
pub(crate) fn no_body(name: &str) -> Message {
    Message::error(format!(
        "the predicate `{name}` cannot be folded or unfolded"
    ))
    .label("it has no body")
}

pub(super) fn field_folded() -> Message {
    Message::error("a field cannot be folded or unfolded")
}

/// What `perm`, `acc` and the like are given is neither a field nor a predicate.
pub(super) fn not_a_location() -> Message {
    Message::error("expected a field or a predicate")
}

pub(super) fn wrong_target_number(values: usize, targets: usize) -> Message {
    let plural = |n| if n == 1 { "" } else { "s" };
    Message::error(format!(
        "{values} value{} assigned to {targets} target{}",
        plural(values),
        plural(targets)
    ))
}

pub(super) fn old_not_allowed() -> Message {
    Message::error("`old` is not allowed here")
}

pub(super) fn labelled_old() -> Message {
    Message::unsupported("a labelled `old` in a postcondition")
}
