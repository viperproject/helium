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
//! after the colon must occur in the reported message. Every report needs an
//! annotation of its own. `//~^` annotates the line above.
//!
//! `ui_test` rejects any other comment whose text begins with `@`, `~`, `[`,
//! `]`, `^` or `|`, such as `// [MIR] ...`. Its `//@` directives are rejected
//! here, because they would replace the checks of the case's directory.
//!
//! `ui_test` runs a command per case, so this binary runs itself with
//! [`CASE`] to verify a single file.

use helium::pipeline::{self, MemberStatus, Outcome};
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

/// Verify one case with the suite's settings and report each warning and each
/// member that did not verify on stderr, in the form [`diagnostics`] reads
/// back. A case that could not be run is reported in a form no annotation
/// matches.
fn run_case(path: &Path) -> ExitCode {
    let outcome = pipeline::run_file(path, &helium::Config::for_suite(path));
    let Outcome {
        results, warnings, ..
    } = match outcome {
        Ok(outcome) => outcome,
        Err(e) => {
            eprintln!("pipeline error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if results.is_empty() {
        eprintln!("pipeline error: no members to verify");
        return ExitCode::FAILURE;
    }
    for warning in &warnings {
        eprintln!(
            "warning: {}: {}",
            warning.message,
            warning.members.join(", ")
        );
    }
    for (member, status) in &results {
        match status {
            MemberStatus::Verified => {}
            MemberStatus::Skipped { .. } => eprintln!("note: {member}: {status}"),
            // A failure continues on a second line with the instruction it
            // occurred at, which `diagnostics` skips.
            MemberStatus::Failed(_, at) => {
                let at = at.expect("a failure has a position");
                eprintln!("error:{}: {member}: {status}", at.line);
            }
            _ => eprintln!("error: {member}: {status}"),
        }
    }
    if results.iter().all(|(_, status)| status.is_ok()) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Read back what [`run_case`] reported.
///
/// A report without a line, such as a type error or a skipped member, is put on an
/// annotation it satisfies, which leaves the line of that annotation unchecked.
///
/// The pairing reads `//~ LEVEL: text` and `//~^ LEVEL: text` only. An
/// annotation in another form that `ui_test` accepts stays unmatched.
fn diagnostics(path: &Path, stderr: &[u8]) -> Diagnostics {
    let source = std::fs::read_to_string(path).unwrap_or_default();
    // The target line, level and text of each annotation. Each `^` after the
    // `~` moves the target up a line.
    let annotations: Vec<(usize, Level, &str)> = source
        .lines()
        .enumerate()
        .filter_map(|(index, line)| {
            let (_, annotation) = line.split_once("//~")?;
            let up = annotation.bytes().take_while(|&b| b == b'^').count();
            let (level, text) = annotation[up..].split_once(':')?;
            let target = (index + 1).checked_sub(up)?;
            Some((target, level.trim().parse().ok()?, text.trim()))
        })
        .collect();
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
