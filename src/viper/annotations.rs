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
//! meant for another tool. There are no such keys yet, which makes every one
//! of them an error.

use std::fmt;

use crate::viper::parsed::ast::*;
use crate::viper::walk::{AstWalkable, AstWalker};

/// The prefix of the keys that are Helium's own.
pub const NAMESPACE: &str = "helium.";

/// A misused annotation, by its key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnnotationError {
    /// A key in [`NAMESPACE`] that Helium gives no meaning to.
    Unknown(String),
}

impl fmt::Display for AnnotationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnnotationError::Unknown(key) => write!(
                f,
                "unknown annotation `@{key}`: keys starting with `{NAMESPACE}` are reserved for Helium, which defines no such key"
            ),
        }
    }
}

/// The first misused annotation in `decl`, in source order.
pub fn check_declaration(decl: &Declaration) -> Result<(), AnnotationError> {
    let mut check = Check(Ok(()));
    decl.walk(&mut check);
    check.0
}

/// First error wins: the walker has no early exit.
struct Check(Result<(), AnnotationError>);

impl<'a> AstWalker<'a> for Check {
    fn walk_annotations(&mut self, annotations: &'a Annotations) {
        let unknown = annotations.0.iter().find(|a| a.key.starts_with(NAMESPACE));
        if let (Ok(()), Some(annotation)) = (&self.0, unknown) {
            self.0 = Err(AnnotationError::Unknown(annotation.key.clone()));
        }
    }
}
