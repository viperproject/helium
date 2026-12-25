//! The verifier's error type.

use crate::message::Message;
use crate::position::Positions;
use crate::vmir::{Declaration, HeapInst, Inst, InstKind, MemberId, Origin, Program, PureInst};

#[derive(Debug)]
pub enum VerifyError {
    AssertionFailed,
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
        pos: Positions,
        source: Box<VerifyError>,
    },
    /// An error in what a call or a `fold` must give, with the position of the part of the
    /// contract or of the predicate that it is about, of each clause if it can be any.
    Demanded {
        by: Positions,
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
        /// What does not hold, unless it is a statement of the program that says it:
        /// `the precondition of `m` may not hold`.
        claim: Option<String>,
        source: Box<VerifyError>,
    },
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AssertionFailed => write!(f, "assertion failed"),
            Self::PreconditionFailed => {
                write!(f, "the precondition of a called function may not hold")
            }
            Self::RefuteFailed => write!(f, "refuted expression is actually provable"),
            Self::InsufficientPermission => write!(f, "insufficient permission"),
            Self::SideCondition(what) => write!(f, "{what}"),
            Self::Unimplemented(what) => write!(f, "unimplemented: {what}"),
            Self::DependsOnFailed { on } => {
                write!(f, "depends on `{on}`, which failed to verify")
            }
            Self::DependencyFailed => {
                write!(f, "depends on a resource that failed to verify")
            }
            Self::At { source, .. }
            | Self::Demanded { source, .. }
            | Self::AtInst { source, .. } => write!(f, "{source}"),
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
    pub(crate) fn at(self, pos: Positions) -> Self {
        match self.position() {
            None => Self::At {
                pos,
                source: Box::new(self),
            },
            Some(_) => self,
        }
    }

    /// This error in the part at `by` of what a call or a `fold` must give.
    pub(crate) fn demanded(self, by: Positions) -> Self {
        Self::Demanded {
            by,
            source: Box::new(self),
        }
    }

    /// Wrap this error, which occurred at the instruction `insts[at]`, whose text is `inst`
    /// (idempotent — an already-wrapped error keeps its innermost source).
    pub(crate) fn with_inst(
        self,
        inst: String,
        at: usize,
        insts: &[Inst],
        program: &Program,
    ) -> Self {
        if let Self::AtInst { .. } = self {
            return self;
        }
        let claim = match self.root_cause() {
            Self::AssertionFailed | Self::PreconditionFailed | Self::InsufficientPermission => {
                claim(at, insts, program)
            }
            _ => None,
        };
        let (claim, clauses) = claim.unzip();
        let source = match (&self, clauses.flatten()) {
            (Self::AssertionFailed | Self::PreconditionFailed, Some(by)) => self.demanded(by),
            _ => self,
        };
        Self::AtInst {
            inst,
            at,
            total: insts.len(),
            claim,
            source: Box::new(source.at(insts[at].pos.clone())),
        }
    }

    /// The instruction that failed, for those who work on Helium.
    pub fn instruction(&self) -> Option<String> {
        match self {
            Self::AtInst {
                inst, at, total, ..
            } => Some(format!("instruction ({at}/{total}): {inst}")),
            _ => None,
        }
    }

    pub fn message(&self) -> Message {
        let mut claim = None;
        let mut demanded = None;
        let mut error = self;
        loop {
            error = match error {
                Self::AtInst {
                    claim: that,
                    source,
                    ..
                } => {
                    claim = that.as_ref();
                    source
                }
                Self::Demanded { by, source } => {
                    demanded = Some(by);
                    source
                }
                Self::At { source, .. } => source,
                _ => break,
            };
        }
        let text = match (error, claim) {
            (Self::AssertionFailed | Self::PreconditionFailed, Some(claim)) => claim.clone(),
            (_, Some(claim)) => format!("{error}: {claim}"),
            (_, None) => error.to_string(),
        };
        let position = self.position();
        let clauses = demanded.or(position).map_or(0, |all| all.pieces().len());
        let label = match error {
            Self::InsufficientPermission => "not enough permission for this",
            Self::AssertionFailed | Self::PreconditionFailed if clauses > 1 => {
                "one of these may not hold"
            }
            Self::AssertionFailed if claim.is_none() => "cannot prove this",
            _ if demanded.is_some() => "this may not hold",
            _ => "",
        };
        let message = match position {
            Some(position) => Message::error(text).at(position.clone()),
            None => Message::error(text),
        };
        match demanded {
            Some(by) => message.context(by.clone(), label),
            None => message.label(label),
        }
    }

    /// Where the source of what could not be proven stands. Not part of the text of
    /// the error.
    fn position(&self) -> Option<&Positions> {
        match self {
            Self::At { pos, .. } => Some(pos),
            Self::AtInst { source, .. } | Self::Demanded { source, .. } => source.position(),
            _ => None,
        }
    }

    /// The innermost error, peeling any `At` and `AtInst` wrapping. Used by tests to
    /// assert on the underlying cause.
    pub fn root_cause(&self) -> &VerifyError {
        match self {
            Self::At { source, .. }
            | Self::AtInst { source, .. }
            | Self::Demanded { source, .. } => source.root_cause(),
            _ => self,
        }
    }
}

/// What does not hold if the instruction `insts[at]` fails (see [`VerifyError::AtInst`]), and
/// the clauses of which one is false if they are those of a callee or a predicate. Which one
/// is not known: their conjunction is one goal.
fn claim(at: usize, insts: &[Inst], program: &Program) -> Option<(String, Option<Positions>)> {
    let inst = &insts[at];
    let member = match &inst.kind {
        InstKind::Heap(HeapInst::Exhale { call, .. }) => Some(call.resource),
        // The call of the precondition stands in front of the assertion that it is true.
        InstKind::Assert(_) if inst.origin == Origin::FunctionPre => {
            match at.checked_sub(1).map(|call| &insts[call].kind) {
                Some(InstKind::Pure(_, PureInst::FunctionCall(call))) => Some(call.function),
                _ => None,
            }
        }
        InstKind::Assert(_) | InstKind::Heap(HeapInst::Sub { .. } | HeapInst::SubForall { .. }) => {
            None
        }
        _ => return None,
    };
    let name = member.map(|member| program.name(member));
    let clauses = |member: MemberId| match &program.decls[member] {
        Declaration::Resource(resource) => Some(resource.body.pos.clone()),
        Declaration::Function(function) => function.body.as_ref().map(|body| body.pos.clone()),
        _ => None,
    };
    if let Some(callee) = name.and_then(|name| name.strip_suffix("#requires")) {
        let claim = format!("the precondition of `{callee}` may not hold");
        return Some((claim, member.and_then(clauses)));
    }
    let claim = match inst.origin {
        Origin::FunctionPost | Origin::MethodPost => "a postcondition may not hold",
        Origin::LoopInvEntry => "an invariant may not hold at the start of the loop",
        Origin::LoopInvPreserve => "an invariant may not hold after the body of the loop",
        Origin::Call => "the precondition may not hold",
        Origin::Fold => {
            let predicate = name?.trim_end_matches("#body");
            let claim = format!("the body of `{predicate}` may not hold");
            return Some((claim, member.and_then(clauses)));
        }
        _ => return None,
    };
    Some((claim.to_string(), None))
}
