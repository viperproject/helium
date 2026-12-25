//! Parse + typecheck + translate + verify.
//!
//! Usage: `cargo run --bin verify -- [--suite | [--config <helium.toml>] [-Hsection.key=value]...] [--breakdown] [--json]
//! cases/foo.vpr`
//!
//! `--config` names the config file ([`helium::config`]); without it,
//! `helium.toml` in the current directory is used if there is one, else the
//! defaults. A file that was used is named on stderr, or as `config` in the
//! `--json` output. A config that cannot be read or has a mistake in it is an
//! error, reported before anything is verified.
//!
//! `HELIUM_SECTION_KEY` and then `-Hsection.key=value` override the file.
//! These are reported on stderr or in the JSON `overrides` array.
//!
//! `--suite` verifies the file as the case suite does ([`Config::for_suite`]),
//! whatever `helium.toml` says.
//!
//! `--version` (`-V`) prints the crate version and the git commit the binary
//! was built from (with `-dirty` if tracked files had uncommitted changes).
//! The same line is a plain string in the binary, so a binary that cannot be
//! run can be checked with `strings verify | grep helium-build`.
//!
//! `--breakdown` (`-b`) prints per-member verify times, slowest first, then
//! rule timings and the SMT rung's build/solve time.
//!
//! `--json` prints one JSON object on stdout instead of the text rows: every
//! member's status, the messages, the phase timings,
//! per-member verify times, the full [`VerifyStats`](helium::verify::VerifyStats),
//! peak memory and the git commit the binary was built from. Nothing is printed
//! on stderr unless `--breakdown` asks for it. This is the interface the
//! benchmark runner reads.
//!
//! The text rows on stdout, one for each member, are for scripts as well. Before them,
//! stderr has the errors and warnings, drawn with the source ([`helium::message`]).
//!
//! Exit status is 1 if any row is not `[OK]` — an unproved obligation, an
//! unsupported construct, a declaration skipped because one it depends on was
//! rejected, or a file that could not be parsed at all. 0 only when every unit
//! of the file verified.

mod cli;

use clap::Parser;
use helium::message::{Message, Place};
use helium::pipeline::{MemberStatus, Outcome};
use helium::position::{Lines, Position};
use helium::verify::VerifyStats;
use helium::{Config, peak_memory, pipeline};
use serde::{Serialize, Serializer};
use std::{path::Path, process::ExitCode, time::Duration};

/// What `--version` prints; the `helium-build` prefix makes it greppable.
const VERSION: &str = concat!(
    "helium-build ",
    env!("CARGO_PKG_NAME"),
    " ",
    env!("CARGO_PKG_VERSION"),
    " commit ",
    env!("HELIUM_GIT_DESCRIBE"),
);

/// Version of the `--json` output layout. Bump on an incompatible change.
///
/// 2: matching and applying a rule are one pass. `stats.timing.rules` replaces
/// `search` and `apply`, and an entry of `stats.rule_timing` is the rule's
/// seconds, no longer an object of the two. `stats.sat_bound_stops` is gone.
/// 3: `stats.prove_contradiction` replaces `stats.prove_ite_decompose` and also counts
/// goals that were closed right after the path condition was assumed. `stats.prove_probe`
/// also counts goals whose path condition was known already. `stats.block_scratch_freehits`
/// counts only obligations that are true in the shared scratch, and `stats.probe_reduces`
/// is gone.
/// 4: `stats.prove_folding` counts the goals settled without a copy of the graph of
/// their own, `stats.prove_probe` those that got one, and `prove_saturate` and
/// `block_scratch_freehits` are gone. `stats.prove_goal_true` also counts goals that are
/// true after the rules have run on the live graph, and `stats.prove_refuted` also those
/// outside a block.
/// 5: `stats.prove_perm_positive_structural` is gone.
/// 6: `messages` has every error and warning, and replaces `warnings`.
const JSON_SCHEMA: u64 = 6;

#[derive(Parser)]
#[command(version = VERSION)]
struct Args {
    file: String,
    #[command(flatten)]
    settings: cli::Settings,
    /// Reproduce the case suite, ignoring local settings.
    #[arg(long, conflicts_with_all = ["config", "overrides"])]
    suite: bool,
    /// Print per-member, rule and solver timings.
    #[arg(short, long)]
    breakdown: bool,
    /// Emit a machine-readable verification report.
    #[arg(long)]
    json: bool,
}

fn main() -> ExitCode {
    let args = match Args::try_parse() {
        Ok(args) => args,
        // Keep the build identifier identical to the one embedded in the binary.
        Err(e) if e.kind() == clap::error::ErrorKind::DisplayVersion => {
            println!("{VERSION}");
            return ExitCode::SUCCESS;
        }
        Err(e) => e.exit(),
    };
    let (config, config_path, overrides) = if args.suite {
        (Config::for_suite(Path::new(&args.file)), None, Vec::new())
    } else {
        match args.settings.load() {
            Ok(loaded) => loaded,
            Err(e) => {
                draw(&[Message::error(e)], "", &Lines::of(""));
                return ExitCode::FAILURE;
            }
        }
    };
    let path = Path::new(&args.file);
    let source = std::fs::read_to_string(path);
    let outcome = match &source {
        Ok(source) => pipeline::run(path, source, &config),
        Err(e) => Err(vec![Message::error(format!(
            "cannot read `{}`: {e}",
            args.file
        ))]),
    };
    let source = source.unwrap_or_default();
    if args.json {
        report_json(&args, config_path.as_deref(), overrides, &outcome, &source)
    } else {
        if let Some(path) = config_path {
            eprintln!("[CONFIG] {}", path.display());
        }
        for setting in overrides {
            eprintln!("[CONFIG] {setting}");
        }
        report_text(&args, &outcome, &source)
    }
}

fn exit_code(clean: bool) -> ExitCode {
    if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// The report of `--json` (see the module docs).
#[derive(Serialize)]
struct Report<'a> {
    schema: u64,
    commit: &'static str,
    dirty: bool,
    file: &'a str,
    config: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    overrides: Vec<String>,
    ok: bool,
    /// Why nothing was verified. Then there is no `run`.
    error: Option<String>,
    messages: Vec<MessageRow<'a>>,
    #[serde(flatten)]
    run: Option<Run<'a>>,
    peak_rss_mb: Option<f64>,
}

/// What a verified file adds to a [`Report`].
#[derive(Serialize)]
struct Run<'a> {
    results: Vec<MemberRow<'a>>,
    #[serde(serialize_with = "seconds")]
    phases: &'a [(&'static str, Duration)],
    total: f64,
    #[serde(serialize_with = "seconds")]
    member_times: &'a [(String, Duration)],
    stats: &'a VerifyStats,
}

#[derive(Serialize)]
struct MemberRow<'a> {
    name: &'a str,
    status: &'static str,
    detail: Option<String>,
    /// `line:column` of the problem, if the proof of an obligation failed.
    position: Option<String>,
}

#[derive(Serialize)]
struct MessageRow<'a> {
    level: &'static str,
    text: &'a str,
    members: &'a [String],
    /// What it is about, first the place that matters most.
    places: Vec<PlaceRow<'a>>,
    notes: &'a [String],
}

/// Lines and columns count from 1, columns in characters. The end is behind the last one.
#[derive(Serialize)]
struct PlaceRow<'a> {
    start: String,
    end: String,
    label: &'a str,
}

impl<'a> MessageRow<'a> {
    fn new(message: &'a Message, lines: &Lines) -> Self {
        let places = std::iter::once(&*message.place).chain(&message.context);
        let row = |(position, label): (Position, &'a str)| PlaceRow {
            start: lines.find(position.start()).to_string(),
            end: lines.find(position.end()).to_string(),
            label,
        };
        Self {
            level: message.level.name(),
            text: &message.text,
            members: &message.members,
            places: places.flat_map(Place::pieces).map(row).collect(),
            notes: &message.notes,
        }
    }
}

/// Named times as an object of seconds.
fn seconds<S: Serializer, K: Serialize>(
    times: &&[(K, Duration)],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.collect_map(times.iter().map(|(name, d)| (name, d.as_secs_f64())))
}

/// `--json`: one JSON object on stdout (see the module docs).
fn report_json(
    args: &Args,
    config: Option<&Path>,
    overrides: Vec<String>,
    outcome: &Result<Outcome, Vec<Message>>,
    source: &str,
) -> ExitCode {
    let lines = Lines::of(source);
    let run = outcome.as_ref().ok().map(|outcome| Run {
        results: outcome
            .results
            .iter()
            .map(|(name, status)| MemberRow {
                name,
                status: status.tag(),
                detail: Some(detail(status)).filter(|d| !d.is_empty()),
                position: start(status, &lines),
            })
            .collect(),
        phases: &outcome.timings.phases,
        total: outcome.timings.total.as_secs_f64(),
        member_times: &outcome.member_times,
        stats: &outcome.stats,
    });
    let clean = outcome
        .as_ref()
        .is_ok_and(|outcome| outcome.results.iter().all(|(_, s)| s.is_ok()));
    let report = Report {
        schema: JSON_SCHEMA,
        commit: env!("HELIUM_GIT_COMMIT"),
        dirty: env!("HELIUM_GIT_DIRTY") == "true",
        file: &args.file,
        config: config.map(|p| p.display().to_string()),
        overrides,
        ok: clean,
        error: outcome.as_ref().err().map(|errors| {
            let texts: Vec<_> = errors.iter().map(|error| &error.text[..]).collect();
            texts.join("; ")
        }),
        messages: match outcome {
            Ok(outcome) => &outcome.messages,
            Err(errors) => errors,
        }
        .iter()
        .map(|message| MessageRow::new(message, &lines))
        .collect(),
        run,
        peak_rss_mb: peak_memory::peak_rss_bytes().map(|b| b as f64 / (1024.0 * 1024.0)),
    };
    println!(
        "{}",
        serde_json::to_string(&report).expect("a report is plain data")
    );
    if let (true, Ok(outcome)) = (args.breakdown, outcome) {
        print_breakdown(&outcome.member_times, &outcome.stats);
    }
    exit_code(clean)
}

/// The text of a row with the instruction that failed.
fn detail(status: &MemberStatus) -> String {
    match status {
        MemberStatus::Failed { error, .. } if let Some(instruction) = error.instruction() => {
            format!("{status}\n    {instruction}")
        }
        _ => status.to_string(),
    }
}

/// `line:column` of what the message of a row is about.
fn start(status: &MemberStatus, lines: &Lines) -> Option<String> {
    let place = status.message()?.place.pos.as_ref()?;
    Some(lines.find(place.first().start()).to_string())
}

/// Draws messages on stderr, in color if it is a terminal.
fn draw(messages: &[Message], path: &str, lines: &Lines) {
    for message in messages {
        anstream::eprintln!("{}\n", message.draw(path, lines));
    }
}

/// The default text rows on stdout, messages, timings and counters on stderr.
fn report_text(args: &Args, outcome: &Result<Outcome, Vec<Message>>, source: &str) -> ExitCode {
    let Outcome {
        results,
        messages,
        timings,
        member_times,
        stats,
    } = match outcome {
        Ok(outcome) => outcome,
        Err(errors) => {
            draw(errors, &args.file, &Lines::of(source));
            return ExitCode::FAILURE;
        }
    };
    let lines = Lines::of(source);
    draw(messages, &args.file, &lines);
    if results.is_empty() {
        println!("[INFO] no method bodies to verify");
    }
    for (name, status) in results {
        let tag = status.tag();
        let at = start(status, &lines).map(|at| format!("{at}: "));
        let at = at.unwrap_or_default();
        let detail = match args.breakdown {
            true => detail(status),
            false => status.to_string(),
        };
        if detail.is_empty() {
            println!("  [{tag}] {name}");
        } else {
            println!("  [{tag}] {name}: {at}{detail}");
        }
    }
    eprintln!(
        "[TIMING]
{timings}"
    );
    if args.breakdown {
        print_breakdown(member_times, stats);
    }
    // How long each rule took is left to `--breakdown`.
    let stats = VerifyStats {
        rule_timing: Default::default(),
        ..stats.clone()
    };
    eprintln!("[STATS] {stats:?}");
    exit_code(results.iter().all(|(_, s)| s.is_ok()))
}

fn print_breakdown(member_times: &[(String, Duration)], stats: &VerifyStats) {
    let mut rows = member_times.to_vec();
    rows.sort_by_key(|r| std::cmp::Reverse(r.1));
    eprintln!("[VERIFY-BREAKDOWN] (slowest first)");
    for (name, dur) in &rows {
        eprintln!("  {name:<24} {dur:>10.3?}");
    }
    let mut rules: Vec<_> = stats.rule_timing.iter().collect();
    rules.sort_by(|a, b| b.1.total_cmp(a.1));
    eprintln!("[RULE-TIMING] (slowest first)");
    for (name, t) in rules.iter().take(20) {
        eprintln!("  {name:<40} {:>8.1}ms", *t * 1e3);
    }
    let z3 = stats.z3_timing;
    eprintln!(
        "[Z3-TIMING] build {:>8.1}ms  solve {:>8.1}ms",
        z3.build * 1e3,
        z3.solve * 1e3
    );
    let mut origins: Vec<_> = stats.z3_by_origin.iter().collect();
    origins.sort_by(|a, b| b.1.seconds.total_cmp(&a.1.seconds));
    eprintln!("[Z3-BY-ORIGIN] (unit/construct/obligation, slowest first)");
    for ((unit, construct, obligation), c) in origins {
        eprintln!(
            "  {:<48} {:>5} queries  unsat {:>5}  sat {:>5}  unknown {:>5}  retried {:>5}  {:>8.1}ms",
            format!("{unit}/{construct}/{obligation}"),
            c.queries,
            c.unsat,
            c.sat,
            c.unknown,
            c.retried,
            c.seconds * 1e3
        );
    }
}
