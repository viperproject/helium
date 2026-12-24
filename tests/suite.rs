//! Runs the corpus under `tests/cases/` with [`ui_test`].
//!
//! Every case in `passing/` and `warnings/` must verify, and a case in any
//! other directory must not. Outside `passing/`, a case marks each warning and
//! each member that does not verify where the problem is:
//!
//! ```text
//! assert x == 1        //~ ERROR: assertion failed
//! decreases n          //~ WARN: termination is not checked: f, g
//! method caller()      //~ NOTE: depends on `callee`, which was not verified
//! ```
//!
//! `ERROR` is a member that failed, was rejected or uses an unsupported
//! construct. `NOTE` is a member skipped because of another one. The text
//! after the colon must occur in the message, followed by the names of its members and
//! the label of its place. Every report needs an annotation of its own. `//~^`
//! annotates the line above.
//!
//! Helium proves some conditions together, such as all postconditions of a
//! method, and does not know which one fails. The annotation of such a failure
//! stands on the line where the condition that does not hold starts:
//!
//! ```text
//! method decrement(x: Int) returns (y: Int)
//!   requires x > 0
//!   ensures y < x
//!   ensures y > 0      //~ ERROR: a postcondition may not hold
//! ```
//!
//! The suite runs the case again without a proof of this condition, and the
//! member has to verify. See [`assume_condition`].
//!
//! `ui_test` rejects any other comment whose text begins with `@`, `~`, `[`,
//! `]`, `^` or `|`, such as `// [MIR] ...`. Its `//@` directives are rejected
//! here, because they would replace the checks of the case's directory.
//!
//! `ui_test` runs a command per case, so this binary runs itself with
//! [`CASE`] to verify a single file.

use helium::{
    message,
    pipeline::{self, MemberStatus, Outcome},
    position::Lines,
    verify::VerifyError,
    viper::{
        BinOp, Clause, ConstKind, Exp, ExpKind, Function, Method, Program, Statement,
        StatementKind, parse, visit::AstVisitorMut,
    },
};
use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};
use ui_test::{
    Args, CommandBuilder, Config,
    diagnostics::{Diagnostics, Level, Message},
    spanned::Spanned,
    status_emitter::StatusEmitter,
};

/// The argument that makes this binary verify the case named after it.
const CASE: &str = "--case";

fn main() -> ui_test::Result<ExitCode> {
    let mut args = std::env::args_os().skip(1);
    if args.next().is_some_and(|arg| arg == CASE) {
        let path = args.next().expect("a path follows --case");
        return Ok(run_case(Path::new(&path)));
    }

    // Case paths are relative to the package root. Cargo starts this binary
    // there, but someone running it by hand might not.
    std::env::set_current_dir(env!("CARGO_MANIFEST_DIR"))?;
    let args = Args::test()?;
    let mut configs = vec![
        config("passing", true, false),
        config("warnings", true, true),
        config("failing", false, true),
        // Promote a case that starts to verify to `passing/`, and update the
        // tracking doc named in its header.
        config("known_limitations", false, true),
        config("unsupported", false, true),
    ];
    for config in &mut configs {
        config.with_args(&args);
        // The annotations are the whole expectation: there are no `.stderr` files.
        config.output_conflict_handling = ui_test::ignore_output_conflict;
    }
    ui_test::run_tests_generic(
        configs,
        |path, config| {
            path.extension().filter(|&ext| ext == "vpr")?;
            // A `ui_test` directive could replace the checks of the case's directory.
            let source = std::fs::read_to_string(path).unwrap();
            assert!(
                !source.lines().any(|line| line.starts_with("//@")),
                "{}: a case must not use `//@` directives",
                path.display()
            );
            Some(ui_test::default_any_file_filter(path, config))
        },
        |_, _| {},
        Box::<dyn StatusEmitter>::from(args.format),
    )?;
    Ok(ExitCode::SUCCESS)
}

fn config(category: &str, verifies: bool, annotated: bool) -> Config {
    let mut config = Config::dummy();
    config.root_dir = Path::new("tests/cases").join(category);
    assert!(config.root_dir.is_dir(), "no cases in {category}/");
    config.program = CommandBuilder::cmd(std::env::current_exe().unwrap());
    config.program.args.push(CASE.into());
    // `ui_test` would otherwise ask the program for its host, as it does rustc.
    config.host = Some(String::new());
    config.out_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    config.diagnostic_extractor = diagnostics;
    let defaults = config.comment_defaults.base();
    defaults.exit_status = Spanned::dummy(if verifies { 0 } else { 1 }).into();
    defaults.require_annotations = Spanned::dummy(annotated).into();
    defaults.require_annotations_for_level = Spanned::dummy(Level::Note).into();
    config
}

/// Verify one case with the suite's settings and report each message and each skipped
/// member on a line of stderr, in the form [`diagnostics`] reads back. A case that could
/// not be run is reported in a form no annotation matches.
fn run_case(path: &Path) -> ExitCode {
    let source = std::fs::read_to_string(path).unwrap();
    let outcome = pipeline::run(path, &source, &helium::Config::for_suite(path));
    let Outcome {
        results, messages, ..
    } = match outcome {
        Ok(outcome) => outcome,
        Err(errors) => {
            for error in errors {
                eprintln!("pipeline error: {}", error.text);
            }
            return ExitCode::FAILURE;
        }
    };
    if results.is_empty() {
        eprintln!("pipeline error: no members to verify");
        return ExitCode::FAILURE;
    }
    let lines = Lines::of(&source);
    for message in &messages {
        let level = match message.level {
            message::Level::Error | message::Level::Unsupported => "error",
            message::Level::Warning => "warning",
        };
        let place = message.place.pos.as_ref().expect("a message has a place");
        let at = lines.find(place.first().start());
        let members = message.members.join(", ");
        let text = &message.text;
        // Every other error is reported on the line of what it is about.
        let is_group = |(name, status): &(String, MemberStatus)| match status {
            MemberStatus::Failed { error, .. } if *name == members => {
                matches!(error.root_cause(), VerifyError::AssertionFailed)
            }
            _ => false,
        };
        let line = match results.iter().any(is_group) {
            true => condition_that_fails(path, &source, message),
            false => Ok(at.line),
        };
        match line {
            Ok(line) => eprintln!("{level}:{line}: {text}: {members}: {}", message.place.label),
            Err(reason) => eprintln!("{level}:{}: {members}: {reason}", at.line),
        }
    }
    for (member, status) in &results {
        if let MemberStatus::Skipped { .. } = status {
            eprintln!("note: {member}: {status}");
        }
    }
    if results.iter().all(|(_, status)| status.is_ok()) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// The line that the annotation of `failure`, that of an assertion, has to stand on, or why
/// there is none.
///
/// If the failure is that of conditions on several lines, it is the annotated one of them,
/// provided that the member verifies without having to prove that condition.
fn condition_that_fails(
    path: &Path,
    source: &str,
    failure: &message::Message,
) -> Result<usize, String> {
    // A clause that is a macro is found where the macro is used.
    let places = std::iter::once(&*failure.place).chain(&failure.context);
    let pieces = places.flat_map(|place| place.pieces());
    let places: Vec<_> = pieces.map(|(piece, _)| piece.start()).collect();
    let mut program = parse(source).expect("it was verified");
    let lines = assume_condition(&mut program, source, &places, None);
    if lines.windows(2).all(|pair| pair[0] == pair[1]) {
        // Also a call or a `fold`, which has none.
        return Ok(Lines::of(source).find(places[0]).line);
    }
    let line = annotations(source)
        .into_iter()
        .filter(|(_, level, _)| *level == Level::Error)
        .find_map(|(line, ..)| lines.contains(&line).then_some(line))
        .ok_or("annotate the line where the failing condition starts")?;

    let config = helium::Config::for_suite(path);
    let changed = pipeline::run_with(path, source, &config, |program| {
        assume_condition(program, source, &places, Some(line));
    });
    // The reason must not fit an annotation, so the new failure is on a line of its own.
    let reason = format!("it also fails if the condition on line {line} need not be proven");
    let changed = changed.map_err(|errors| format!("{reason}\n    {}", errors[0].text))?;
    let (_, status) = changed
        .results
        .iter()
        .find(|(name, _)| failure.members.contains(name))
        .expect("the member is still there");
    if !status.is_ok() {
        return Err(format!("{reason}\n    {status}"));
    }
    Ok(line)
}

/// Replace the conditions that start on the line `assumed` by `[E, true]`, if they belong to
/// the group with a clause at one of `places`. Returns the line of each condition of this
/// group.
///
/// A group is the postconditions of a member, the invariants of a loop, or the assertion of
/// an `assert` or `exhale`. A condition of it is one side of an `&&` that is not inside
/// of another operator.
///
/// Nobody has to prove `[E, true]`, but where an invariant or a contract is assumed, `E`
/// still is, for example behind the loop.
fn assume_condition(
    program: &mut Program,
    source: &str,
    places: &[usize],
    assumed: Option<usize>,
) -> Vec<usize> {
    let mut groups = Groups {
        lines: Lines::of(source),
        places,
        assumed,
        conditions: Vec::new(),
    };
    groups.visit(program);
    groups.conditions
}

/// See [`assume_condition`].
struct Groups<'a> {
    lines: Lines<'a>,
    places: &'a [usize],
    assumed: Option<usize>,
    conditions: Vec<usize>,
}

impl Groups<'_> {
    /// Visit the conditions of `exp` if it is the group or one clause of it.
    fn group(&mut self, exp: &mut Exp) {
        if self.places.contains(&exp.pos.start()) {
            self.conditions_of(exp);
        }
    }

    fn clauses(&mut self, clauses: &mut [Clause]) {
        for clause in clauses {
            self.group(&mut clause.exp);
        }
    }

    fn conditions_of(&mut self, exp: &mut Exp) {
        if let ExpKind::BinOp(BinOp::And, left, right) = &mut *exp.kind {
            self.conditions_of(left);
            self.conditions_of(right);
            return;
        }
        let line = self.lines.find(exp.pos.start()).line;
        self.conditions.push(line);
        if self.assumed == Some(line) {
            let proven = Exp::new(exp.pos, ExpKind::Const(ConstKind::Bool(true)));
            let known = std::mem::replace(exp, proven.clone());
            *exp.kind = ExpKind::BinOp(BinOp::InhaleExhale, known, proven);
        }
    }
}

impl AstVisitorMut for Groups<'_> {
    fn enter_function(&mut self, function: &mut Function) {
        self.clauses(&mut function.contract.postcondition);
    }

    fn enter_method(&mut self, method: &mut Method) {
        self.clauses(&mut method.contract.postcondition);
    }

    fn enter_statement(&mut self, statement: &mut Statement) {
        match &mut statement.kind {
            StatementKind::While(_, invariants, ..) | StatementKind::Label(_, invariants) => {
                self.clauses(invariants);
            }
            StatementKind::Assert(exp) | StatementKind::Exhale(exp) => self.group(exp),
            _ => {}
        }
    }
}

/// Read back what [`run_case`] reported.
///
/// A skipped member has no line. It is put on an annotation it satisfies, which leaves the
/// line of that annotation unchecked.
///
/// The pairing reads `//~ LEVEL: text` and `//~^ LEVEL: text` only. An
/// annotation in another form that `ui_test` accepts stays unmatched.
fn diagnostics(path: &Path, stderr: &[u8]) -> Diagnostics {
    let source = std::fs::read_to_string(path).unwrap_or_default();
    let annotations = annotations(&source);
    let stderr_text = String::from_utf8_lossy(stderr);
    let reports: Vec<(Level, Option<usize>, &str)> = stderr_text
        .lines()
        .filter_map(|line| {
            let (level, message) = line.split_once(": ")?;
            let (level, line) = match level.split_once(':') {
                Some((level, line)) => (level, Some(line.parse().ok()?)),
                None => (level, None),
            };
            Some((level.parse().ok()?, line, message))
        })
        .collect();

    // Pair as many reports with annotations as possible, so that a case
    // passes whenever some pairing satisfies every annotation.
    let fits: Vec<Vec<usize>> = reports
        .iter()
        .map(|&(level, line, message)| {
            (0..annotations.len())
                .filter(|&index| {
                    let (target, expected, text) = annotations[index];
                    expected == level
                        && line.is_none_or(|line| line == target)
                        && message.contains(text)
                })
                .collect()
        })
        .collect();
    let mut claimed_by = vec![None; annotations.len()];
    for report in 0..reports.len() {
        claim(
            report,
            &fits,
            &mut claimed_by,
            &mut vec![false; annotations.len()],
        );
    }

    // `ui_test` gives each annotation, in source order, the first message on
    // its line that fits. Placing the messages in that order keeps the pairing.
    let mut diagnostics = Diagnostics {
        rendered: stderr.to_vec(),
        ..Diagnostics::default()
    };
    let message = |report: usize, line| {
        let (level, _, message) = reports[report];
        Message {
            level,
            message: message.to_owned(),
            line,
            span: None,
            code: None,
        }
    };
    let claimed = annotations.iter().zip(&claimed_by);
    let claimed = claimed.filter_map(|(&(line, ..), &report)| Some((report?, Some(line))));
    let unclaimed = (0..reports.len()).filter(|report| !claimed_by.contains(&Some(*report)));
    let unclaimed = unclaimed.map(|report| (report, reports[report].1));
    for (report, line) in claimed.chain(unclaimed) {
        let message = message(report, line);
        let Some(line) = line else {
            diagnostics.messages_from_unknown_file_or_line.push(message);
            continue;
        };
        if diagnostics.messages.len() <= line {
            diagnostics.messages.resize_with(line + 1, Vec::new);
        }
        diagnostics.messages[line].push(message);
    }
    diagnostics
}

/// The target line, level and text of each annotation. Each `^` after the `~` moves the
/// target up a line.
fn annotations(source: &str) -> Vec<(usize, Level, &str)> {
    source
        .lines()
        .enumerate()
        .filter_map(|(index, line)| {
            let (_, annotation) = line.split_once("//~")?;
            let up = annotation.bytes().take_while(|&b| b == b'^').count();
            let (level, text) = annotation[up..].split_once(':')?;
            let target = (index + 1).checked_sub(up)?;
            Some((target, level.trim().parse().ok()?, text.trim()))
        })
        .collect()
}

/// Give `report` an annotation it fits, moving earlier reports to other
/// annotations where that frees one up (an augmenting path in the bipartite
/// graph of reports and annotations). `tried` holds the annotations already
/// visited for this report.
fn claim(
    report: usize,
    fits: &[Vec<usize>],
    claimed_by: &mut [Option<usize>],
    tried: &mut [bool],
) -> bool {
    for &annotation in &fits[report] {
        if std::mem::replace(&mut tried[annotation], true) {
            continue;
        }
        if claimed_by[annotation].is_none_or(|other| claim(other, fits, claimed_by, tried)) {
            claimed_by[annotation] = Some(report);
            return true;
        }
    }
    false
}
