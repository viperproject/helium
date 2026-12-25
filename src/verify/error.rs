//! The verifier's error type.

use crate::position::Position;

#[derive(Debug)]
pub enum VerifyError {
    AssertionFailed,
    /// One of the clauses of such a contract is not proven. Which one is not known: their
    /// conjunction is one goal.
    ClauseFailed(&'static str),
    /// The precondition of a function is not proven where the function is called.
    PreconditionFailed,
    /// A `refute` whose expression turned out to be provable (so the refutation
    /// fails).
    RefuteFailed,
    InsufficientPermission,
    /// An instruction's side condition (e.g. `acc` permission ≥ 0, division
    /// divisor ≠ 0) could not be discharged. Carries a human-readable
    /// description. See [`inst_obligations`](crate::verify::declaration).
    SideCondition(&'static str),
    /// Encountered a method-only heap extension (e.g. `Assign`) in a body
    /// the verifier doesn't yet handle structurally. Reserved for
    /// not-yet-implemented variants.
    Unimplemented(&'static str),
    /// A call/fold/unfold targets a resource that produced no certificate —
    /// i.e. the resource itself failed its well-formedness verification.
    DependencyFailed,
    /// Not verified: it depends, possibly through others, on the resource or
    /// contract `on`, which failed. Reported as skipped, not as a failure.
    DependsOnFailed {
        on: String,
    },
    /// An error with the position of what could not be proven.
    At {
        pos: Position,
        source: Box<VerifyError>,
    },
    /// Verification failed while executing a specific instruction. `at`/`total`
    /// give the failing instruction's index and the body's instruction count —
    /// a progress marker, so runs can be compared on how far a failing member
    /// got, not just pass/fail.
    AtInst {
        inst: String,
        at: usize,
        total: usize,
        source: Box<VerifyError>,
    },
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AssertionFailed => write!(f, "assertion failed"),
            Self::ClauseFailed(what) => write!(f, "assertion failed: {what} may not hold"),
            Self::PreconditionFailed => write!(
                f,
                "assertion failed: the precondition of a called function may not hold"
            ),
            Self::RefuteFailed => write!(f, "refuted expression is actually provable"),
            Self::InsufficientPermission => write!(f, "insufficient permission"),
            Self::SideCondition(what) => write!(f, "side condition may not hold: {what}"),
            Self::Unimplemented(what) => write!(f, "unimplemented: {what}"),
            Self::DependsOnFailed { on } => {
                write!(f, "depends on `{on}`, which failed to verify")
            }
            Self::DependencyFailed => {
                write!(f, "depends on a resource that failed to verify")
            }
            Self::At { source, .. } => write!(f, "{source}"),
            Self::AtInst {
                inst,
                at,
                total,
                source,
            } => write!(f, "{source}\n    instruction ({at}/{total}): {inst}"),
        }
    }
}

impl VerifyError {
    /// The error of the assertion `inst` that is not proven.
    pub(crate) fn of_assertion(inst: &crate::vmir::Inst) -> Self {
        match inst.origin {
            crate::vmir::Origin::Amount => Self::SideCondition("permission may be negative"),
            crate::vmir::Origin::FunctionPre => Self::PreconditionFailed,
            _ => Self::AssertionFailed,
        }
    }

    /// Give this error a position, unless it has one: that was given further inside (to a
    /// permission of a contract or an expression in a quantifier).
    pub(crate) fn at(self, pos: Option<Position>) -> Self {
        match (self.position(), pos) {
            (None, Some(pos)) => Self::At {
                pos,
                source: Box::new(self),
            },
            _ => self,
        }
    }

    /// Wrap this error with the position and text of the instruction it occurred
    /// at, plus the instruction's index and the body's total (idempotent — an
    /// already-wrapped error keeps its innermost source).
    pub(crate) fn with_inst(
        self,
        pos: Option<Position>,
        inst: String,
        at: usize,
        total: usize,
    ) -> Self {
        match self {
            Self::AtInst { .. } => self,
            _ => Self::AtInst {
                inst,
                at,
                total,
                source: Box::new(self.at(pos)),
            },
        }
    }

    /// Where the source of what could not be proven stands. Not part of the text of
    /// the error.
    pub fn position(&self) -> Option<Position> {
        match self {
            Self::At { pos, .. } => Some(*pos),
            Self::AtInst { source, .. } => source.position(),
            _ => None,
        }
    }

    /// The innermost error, peeling any `At` and `AtInst` wrapping. Used by tests to
    /// assert on the underlying cause.
    pub fn root_cause(&self) -> &VerifyError {
        match self {
            Self::At { source, .. } | Self::AtInst { source, .. } => source.root_cause(),
            _ => self,
        }
    }
}
