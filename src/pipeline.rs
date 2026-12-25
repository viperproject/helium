//! Run the full pipeline (parse → typecheck → translate → verify) on a file.
//!
//! ## What a failure costs
//!
//! Only a *parse* failure and a name that is declared twice are fatal to the whole file:
//! there is no declaration that such an error is about alone. Everything after that is reported per
//! **unit** — one method, function, predicate, field, `domain`, `adt`, macro or
//! `import`, as split by [`viper::units`].
//!
//! A unit is rejected when it mentions a construct this verifier does not
//! implement ([`viper::unsupported::scan_declaration`]), when it misuses an
//! annotation ([`viper::annotations::check_declaration`]), when typechecking or
//! translation refuses it, or when it is on a dependency cycle that cannot be
//! ordered for verification ([`vmir::Cycle`]). Every unit that uses a name the
//! rejected unit provided is then reported as skipped, transitively: a method
//! calling a rejected method cannot be said to verify, and claiming otherwise is
//! the failure mode this design exists to rule out.
//!
//! Because a translation failure leaves an unfilled slot in the builder, the
//! typecheck/translate/analyze stages run in a loop: reject the named units,
//! drop them and their dependents, and lower again. The loop runs at most once
//! per rejected unit and terminates because every round removes at least one.

use crate::config::Config;
use crate::dhash::HashSet;
use crate::message::{Level, Message};
use crate::position::Expansions;
use std::path::Path;
use std::time::{Duration, Instant};

use crate::viper::{
    GlobalsCollector, IdentCollector, Program, annotations, disambiguate, inline_macros, parse,
    typecheck_program,
    units::Units,
    unsupported::scan_declaration,
    visit::{AstVisitor, AstVisitorMut},
    warnings::warnings,
};
use crate::vmir::AnalysisError;
use crate::{translate, verify, vmir};

/// What became of one unit.
#[derive(Debug)]
pub enum MemberStatus {
    /// Every proof obligation in it was discharged.
    Verified,
    /// It was verified and an obligation was not discharged.
    Failed {
        message: Message,
        error: verify::VerifyError,
    },
    /// Never verified: it is wrong, or it uses a Viper construct this verifier does not
    /// implement ([`Level::Unsupported`]).
    Rejected(Message),
    /// Not verified because the named unit it depends on was not.
    Skipped { on: String },
}

impl MemberStatus {
    /// Whether this counts as a clean result. Anything else makes the run fail.
    pub fn is_ok(&self) -> bool {
        matches!(self, MemberStatus::Verified)
    }

    /// What the user is told about it, unless that is about another member.
    pub fn message(&self) -> Option<&Message> {
        match self {
            MemberStatus::Failed { message, .. } | MemberStatus::Rejected(message) => Some(message),
            MemberStatus::Verified | MemberStatus::Skipped { .. } => None,
        }
    }

    /// The tag this status is printed under.
    pub fn tag(&self) -> &'static str {
        match self {
            MemberStatus::Verified => "OK",
            MemberStatus::Failed { .. } => "FAIL",
            MemberStatus::Rejected(message) if message.level == Level::Unsupported => "UNSUPPORTED",
            MemberStatus::Rejected(_) => "ERROR",
            MemberStatus::Skipped { .. } => "SKIP",
        }
    }
}

impl std::fmt::Display for MemberStatus {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MemberStatus::Verified => Ok(()),
            MemberStatus::Failed { message, .. } | MemberStatus::Rejected(message) => {
                write!(f, "{}", message.text)
            }
            MemberStatus::Skipped { on } => write!(f, "depends on `{on}`, which was not verified"),
        }
    }
}

/// One reported row: the unit's name and what became of it.
pub type MemberResult = (String, MemberStatus);

/// Wall-clock duration of each pipeline phase, in execution order.
#[derive(Debug, Default)]
pub struct PhaseTimings {
    pub phases: Vec<(&'static str, Duration)>,
    pub total: Duration,
}

impl std::fmt::Display for PhaseTimings {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (name, dur) in &self.phases {
            writeln!(f, "  {name:<12} {:>10.3?}", dur)?;
        }
        write!(f, "  {:<12} {:>10.3?}", "total", self.total)
    }
}

/// What a run on a file found out.
#[derive(Debug)]
pub struct Outcome {
    /// One row per unit.
    pub results: Vec<MemberResult>,
    /// What the user is told, in the order of the source: the errors of the rows, each
    /// once, and warnings.
    pub messages: Vec<Message>,
    /// The timings of the pass that reached the verifier. Earlier passes,
    /// discarded because a unit was rejected, count only in the total.
    pub timings: PhaseTimings,
    /// How long each member took to verify.
    pub member_times: Vec<(String, Duration)>,
    /// The verifier's cost metrics.
    pub stats: verify::VerifyStats,
}

/// Run the full pipeline on `source`, the text of the file `path`, or say why there is no
/// verdict on any unit.
pub fn run(path: &Path, source: &str, config: &Config) -> Result<Outcome, Vec<Message>> {
    run_with(path, source, config, |_| {})
}

/// As [`run`], on the parsed program after `change`.
pub fn run_with(
    path: &Path,
    source: &str,
    config: &Config,
    change: impl FnOnce(&mut Program),
) -> Result<Outcome, Vec<Message>> {
    let mut timings = PhaseTimings::default();
    let overall = Instant::now();

    // Time a phase, recording its duration under `name`. A repeated phase (the
    // lowering loop below runs again after dropping a rejected unit) overwrites
    // its earlier entry, so the reported timing is the pass that got through.
    macro_rules! phase {
        ($name:literal, $body:expr) => {{
            let start = Instant::now();
            let out = $body;
            let elapsed = start.elapsed();
            match timings.phases.iter_mut().find(|(n, _)| *n == $name) {
                Some(slot) => slot.1 = elapsed,
                None => timings.phases.push(($name, elapsed)),
            }
            out
        }};
    }

    let mut parsed = phase!("parse", parse(source).map_err(|error| vec![error])?);
    change(&mut parsed);

    // ── Reject the units we cannot support, before anything else looks at them ──
    let units = Units::of(&parsed);
    let mut expansions = Expansions::of(source);
    let mut rejected = Rejected {
        units: &units,
        statuses: Vec::new(),
        messages: Vec::new(),
    };
    for (idx, unit) in units.0.iter().enumerate() {
        let decls = || unit.decls.iter().map(|&d| &parsed.0[d]);
        let error = decls()
            .find_map(scan_declaration)
            .or_else(|| decls().find_map(|decl| annotations::check_declaration(decl).err()));
        if let Some(error) = error {
            rejected.reject(&[idx], error.about(&unit.name));
        }
    }

    // The lowering loop: typecheck, translate and analyze what is left,
    // rejecting any unit those stages refuse and trying again without it.
    // Dependents of a rejected unit are dropped too — their names really are
    // gone, so leaving them in would produce a cascade of "undefined" errors
    // that name the wrong thing.
    let (analyzed, warnings) = loop {
        let dropped = dropped_units(&units, &rejected.statuses);
        let mut program = filtered(&parsed, &units, &dropped);

        let interner = phase!("idents", {
            let mut ident_collector = IdentCollector::default();
            ident_collector.visit(&mut program);
            ident_collector.finalize()
        });

        let globals = phase!("globals", {
            let mut globals_collector = GlobalsCollector::new(&interner);
            globals_collector.visit(&program);
            globals_collector.finalize()?
        });

        if let Err(errors) = phase!(
            "macros",
            inline_macros(&mut program, &interner, &mut expansions)
        ) {
            rejected.add(errors, &expansions)?;
            continue;
        }

        let warnings = warnings(&program, &interner);

        let resolved = phase!(
            "disambiguate",
            disambiguate(&mut program, &interner, &globals)
        );
        if let Err(errors) = resolved {
            rejected.add(errors, &expansions)?;
            continue;
        }

        let typed = match phase!(
            "typecheck",
            typecheck_program(&mut program, interner, &globals)
        ) {
            Ok(typed) => typed,
            Err(errors) => {
                rejected.add(errors, &expansions)?;
                continue;
            }
        };

        let vmir = match phase!("translate", translate::translate(&typed, config)) {
            Ok(vmir) => vmir,
            Err(errors) => {
                rejected.add(errors, &expansions)?;
                continue;
            }
        };

        match phase!("analyze", vmir::analyze(vmir)) {
            Ok(analyzed) => break (analyzed, warnings),
            Err(AnalysisError::CircularDependencies(cycles)) => {
                rejected.add(cycles.iter().map(on_cycle).collect(), &expansions)?
            }
            // The translation is wrong, not the program.
            Err(error) => {
                return Err(vec![Message::error(format!("internal error: {error}"))]);
            }
        }
    };

    let (verified, member_times, stats) = {
        let start = Instant::now();
        let _log = verify::log_queries_for_file(path);
        let out = verify::verify_with_stats(&analyzed, config);
        let elapsed = start.elapsed();
        match timings.phases.iter_mut().find(|(n, _)| *n == "verify") {
            Some(slot) => slot.1 = elapsed,
            None => timings.phases.push(("verify", elapsed)),
        }
        out
    };

    // ── Rows ──
    // Rejected units first, in source order, then the units that were actually
    // verified. A unit that depends on a rejected one is reported as skipped.
    let mut results: Vec<MemberResult> = Vec::new();
    let Rejected {
        statuses: rejected,
        mut messages,
        ..
    } = rejected;
    let rejected_idx: HashSet<usize> = rejected.iter().map(|(idx, _)| *idx).collect();
    let skipped = units.dependents_of(&rejected_idx);
    let mut all: Vec<(usize, MemberStatus)> = rejected;
    all.extend(
        skipped
            .into_iter()
            .map(|(idx, on)| (idx, MemberStatus::Skipped { on })),
    );
    all.sort_by_key(|(idx, _)| *idx);
    results.extend(
        all.into_iter()
            .map(|(idx, status)| (units.0[idx].name.clone(), status)),
    );
    results.extend(verified.into_iter().map(|(name, outcome)| {
        let status = match outcome {
            Ok(()) => MemberStatus::Verified,
            Err(verify::VerifyError::DependsOnFailed { on }) => MemberStatus::Skipped { on },
            Err(error) => {
                // `m#requires` is in the file as `m`.
                let declared = name.split_once('#').map_or(&name[..], |(name, _)| name);
                let unit = units
                    .index_of(declared)
                    .expect("a member is one of the units");
                let message = error.message().about(&name).at(units.0[unit].position);
                let message = message.resolved(&expansions);
                messages.push(message.clone());
                MemberStatus::Failed { message, error }
            }
        };
        (name, status)
    }));

    messages.extend(
        warnings
            .into_iter()
            .map(|warning| warning.resolved(&expansions)),
    );
    messages.sort_by_key(|message| message.place.pos.as_ref().map(|pos| pos.first().start()));

    timings.total = overall.elapsed();
    Ok(Outcome {
        results,
        messages,
        timings,
        member_times,
        stats,
    })
}

/// The units that must not reach the verifier: those rejected outright and
/// everything that depends on one.
fn dropped_units(units: &Units, rejected: &[(usize, MemberStatus)]) -> HashSet<usize> {
    let direct: HashSet<usize> = rejected.iter().map(|(idx, _)| *idx).collect();
    let mut all = direct.clone();
    all.extend(units.dependents_of(&direct).into_iter().map(|(idx, _)| idx));
    all
}

/// The parsed program with every declaration of a dropped unit removed.
fn filtered(
    parsed: &crate::viper::Program,
    units: &Units,
    dropped_units: &HashSet<usize>,
) -> crate::viper::Program {
    let dropped: HashSet<usize> = dropped_units
        .iter()
        .flat_map(|&u| units.0[u].decls.iter().copied())
        .collect();
    crate::viper::Program(
        parsed
            .0
            .iter()
            .enumerate()
            .filter(|(i, _)| !dropped.contains(i))
            .map(|(_, d)| d.clone())
            .collect(),
    )
}

/// The units that are rejected so far, and why.
struct Rejected<'a> {
    units: &'a Units,
    statuses: Vec<(usize, MemberStatus)>,
    messages: Vec<Message>,
}

impl Rejected<'_> {
    /// Rejects `units`, in the order of the source, all with `error`.
    fn reject(&mut self, units: &[usize], error: Message) {
        let Some(&first) = units.first() else {
            return;
        };
        let error = error.at(self.units.0[first].position);
        let status = |&unit| (unit, MemberStatus::Rejected(error.clone()));
        self.statuses.extend(units.iter().map(status));
        self.messages.push(error);
    }

    /// Rejects the units that `errors` are about, so that lowering is tried again without
    /// them. A unit is told only the first of its errors. The errors come back if none
    /// rejects a unit: trying again would not end.
    fn add(&mut self, errors: Vec<Message>, expansions: &Expansions) -> Result<(), Vec<Message>> {
        let errors = errors.into_iter().map(|error| error.resolved(expansions));
        let errors: Vec<_> = errors.collect();
        let before = self.statuses.len();
        for error in &errors {
            let mut units: Vec<usize> = error
                .members
                .iter()
                .filter_map(|name| self.units.index_of(name))
                .collect();
            units.retain(|unit| self.statuses.iter().all(|(other, _)| other != unit));
            self.reject(&units, error.clone());
        }
        if self.statuses.len() == before {
            Err(errors)
        } else {
            Ok(())
        }
    }
}

/// Every declaration on a dependency cycle is unsupported: none of them can be
/// verified before the others.
fn on_cycle(cycle: &vmir::Cycle) -> Message {
    let error = Message::unsupported(format!("a {cycle}"));
    let members = cycle.declarations.iter();
    members.fold(error, |error, name| error.about(name))
}
