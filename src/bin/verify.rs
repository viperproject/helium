//! Parse + typecheck + translate + verify.
//!
//! Usage: `cargo run --bin verify -- [--suite | --config <helium.toml>] [--breakdown] [--json]
//! [--viper-metrics] cases/foo.vpr`
//!
//! `--config` names the config file ([`silver_oxide::config`]); without it,
//! `helium.toml` in the current directory is used if there is one, else the
//! defaults. A file that was used is named on stderr, or as `config` in the
//! `--json` output. A config that cannot be read or has a mistake in it is an
//! error, reported before anything is verified.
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
//! rule timings and the Z3 rung's build/solve time.
//!
//! `--json` prints one JSON object on stdout instead of the text rows: every
//! member's status, the phase timings, per-member verify times, the full
//! [`VerifyStats`](silver_oxide::verify::VerifyStats), peak memory and the git
//! commit the binary was built from. Nothing is printed on stderr unless
//! `--breakdown` asks for it. This is the interface the `bench` runner reads.
//!
//! `--viper-metrics` prints shape metrics of the parsed program (sizes, member
//! counts, fold/unfold, inhale/exhale, `acc`, quantifiers, labels and gotos,
//! calls; totals and per member) as JSON, without verifying. Combined with
//! `--json` the metrics are included in the verification report instead.
//!
//! Exit status is 1 if any row is not `[OK]` — an unproved obligation, an
//! unsupported construct, a declaration skipped because one it depends on was
//! rejected, or a file that could not be parsed at all. 0 only when every unit
//! of the file verified. `--viper-metrics` alone exits 1 only on a parse error.

use silver_oxide::json::Json;
use silver_oxide::pipeline::{MemberResult, PhaseTimings, PipelineError};
use silver_oxide::verify::VerifyStats;
use silver_oxide::viper::metrics::ViperMetrics;
use silver_oxide::{Config, peak_memory, pipeline, viper_parser};
use std::{
    path::{Path, PathBuf},
    process::ExitCode,
    time::Duration,
};

/// What `--version` prints; the `helium-build` prefix makes it greppable.
const VERSION: &str = concat!(
    "helium-build silver-oxide ",
    env!("CARGO_PKG_VERSION"),
    " commit ",
    env!("HELIUM_GIT_DESCRIBE"),
);

/// Version of the `--json` output layout. Bump on an incompatible change.
///
/// 2: matching and applying a rule are one pass. `stats.timing.rules` replaces
/// `search` and `apply`, and an entry of `stats.rule_timing` is the rule's
/// seconds, no longer an object of the two. `stats.sat_bound_stops` is gone.
const JSON_SCHEMA: u64 = 2;

/// What [`pipeline::run_file_timed`] returns.
type Outcome = Result<
    (
        Vec<MemberResult>,
        PhaseTimings,
        Vec<(String, Duration)>,
        VerifyStats,
    ),
    PipelineError,
>;

struct Args {
    file: String,
    config: Option<PathBuf>,
    suite: bool,
    breakdown: bool,
    json: bool,
    metrics: bool,
}

fn parse_args() -> Option<Args> {
    let (mut file, mut breakdown, mut json, mut metrics) = (None, false, false, false);
    let mut config = None;
    let mut suite = false;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--suite" => suite = true,
            "--config" => config = Some(PathBuf::from(args.next()?)),
            "--breakdown" | "-b" => breakdown = true,
            "--json" => json = true,
            "--viper-metrics" => metrics = true,
            _ => file = Some(arg),
        }
    }
    if suite && config.is_some() {
        return None;
    }
    Some(Args {
        file: file?,
        config,
        suite,
        breakdown,
        json,
        metrics,
    })
}

fn main() -> ExitCode {
    if std::env::args()
        .skip(1)
        .any(|a| a == "--version" || a == "-V")
    {
        println!("{VERSION}");
        return ExitCode::SUCCESS;
    }
    let Some(args) = parse_args() else {
        eprintln!(
            "usage: verify [--suite | --config <helium.toml>] [--breakdown] [--json] [--viper-metrics] \
             <file.vpr> | --version"
        );
        return ExitCode::FAILURE;
    };
    if args.metrics && !args.json {
        return report_metrics(&args.file);
    }
    let (config, config_path) = if args.suite {
        (Config::for_suite(Path::new(&args.file)), None)
    } else {
        match Config::load(args.config.as_deref()) {
            Ok(loaded) => loaded,
            Err(e) => {
                eprintln!("[CONFIG-ERROR] {e}");
                return ExitCode::FAILURE;
            }
        }
    };
    let outcome = pipeline::run_file_timed(Path::new(&args.file), &config);
    if args.json {
        report_json(&args, config_path.as_deref(), &outcome)
    } else {
        if let Some(path) = config_path {
            eprintln!("[CONFIG] {}", path.display());
        }
        report_text(&outcome, args.breakdown)
    }
}

fn exit_code(clean: bool) -> ExitCode {
    if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn build_info() -> Vec<(&'static str, Json)> {
    vec![
        ("schema", Json::from(JSON_SCHEMA)),
        ("commit", Json::from(env!("HELIUM_GIT_COMMIT"))),
        ("dirty", Json::from(env!("HELIUM_GIT_DIRTY") == "true")),
    ]
}

fn viper_metrics(file: &str) -> Result<ViperMetrics, String> {
    let source = std::fs::read_to_string(file).map_err(|e| format!("IO: {e}"))?;
    let program = viper_parser::vpr_program(&source).map_err(|e| format!("parse: {e}"))?;
    Ok(ViperMetrics::of(&source, &program))
}

/// `--viper-metrics` alone: the program's shape, without verifying it.
fn report_metrics(file: &str) -> ExitCode {
    let mut out = build_info();
    out.push(("file", Json::from(file)));
    let ok = match viper_metrics(file) {
        Ok(m) => {
            out.push(("viper_metrics", m.to_json()));
            true
        }
        Err(e) => {
            out.push(("error", Json::from(e)));
            false
        }
    };
    println!("{}", Json::obj(out));
    exit_code(ok)
}

/// `--json`: one JSON object on stdout (see the module docs).
fn report_json(args: &Args, config: Option<&Path>, outcome: &Outcome) -> ExitCode {
    let mut out = build_info();
    out.push(("file", Json::from(args.file.as_str())));
    out.push((
        "config",
        Json::opt(config, |p| Json::from(p.display().to_string())),
    ));
    let clean = match outcome {
        Err(e) => {
            out.push(("ok", Json::Bool(false)));
            out.push(("error", Json::from(e.to_string())));
            false
        }
        Ok((results, timings, member_times, stats)) => {
            let clean = results.iter().all(|(_, s)| s.is_ok());
            out.push(("ok", Json::Bool(clean)));
            out.push(("error", Json::Null));
            out.push(("results", results_json(results)));
            out.push((
                "phases",
                Json::obj(timings.phases.iter().map(|(name, d)| (*name, secs(*d)))),
            ));
            out.push(("total", secs(timings.total)));
            out.push((
                "member_times",
                Json::obj(
                    member_times
                        .iter()
                        .map(|(name, d)| (name.clone(), secs(*d))),
                ),
            ));
            out.push(("stats", stats.to_json()));
            clean
        }
    };
    out.push((
        "peak_rss_mb",
        Json::opt(peak_memory::peak_rss_bytes(), |b| {
            Json::from(b as f64 / (1024.0 * 1024.0))
        }),
    ));
    if args.metrics {
        let m = viper_metrics(&args.file);
        out.push(("viper_metrics", m.map_or(Json::Null, |m| m.to_json())));
    }
    println!("{}", Json::obj(out));
    if let (true, Ok((_, _, member_times, stats))) = (args.breakdown, outcome) {
        print_breakdown(member_times, stats);
    }
    exit_code(clean)
}

fn secs(d: Duration) -> Json {
    Json::from(d.as_secs_f64())
}

/// Each member as `{name, status, detail}`; `detail` is null when empty.
fn results_json(results: &[MemberResult]) -> Json {
    Json::Arr(
        results
            .iter()
            .map(|(name, status)| {
                let detail = status.to_string();
                let detail = if detail.is_empty() {
                    Json::Null
                } else {
                    Json::from(detail)
                };
                Json::obj([
                    ("name", Json::from(name.as_str())),
                    ("status", Json::from(status.tag())),
                    ("detail", detail),
                ])
            })
            .collect(),
    )
}

/// The default text rows on stdout, timings and counters on stderr.
fn report_text(outcome: &Outcome, breakdown: bool) -> ExitCode {
    let (results, timings, member_times, stats) = match outcome {
        Ok(o) => o,
        Err(e) => {
            eprintln!("[PIPELINE-ERROR] {e}");
            return ExitCode::FAILURE;
        }
    };
    if results.is_empty() {
        println!("[INFO] no method bodies to verify");
    }
    for (name, status) in results {
        let tag = status.tag();
        let detail = status.to_string();
        if detail.is_empty() {
            println!("  [{tag}] {name}");
        } else {
            println!("  [{tag}] {name}: {detail}");
        }
    }
    eprintln!(
        "[TIMING]
{timings}"
    );
    if breakdown {
        print_breakdown(member_times, stats);
    }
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
    let mut rules: Vec<_> = stats.rule_timing.0.iter().collect();
    rules.sort_by(|a, b| b.1.total_cmp(a.1));
    eprintln!("[RULE-TIMING] (slowest first)");
    for (name, t) in rules.iter().take(20) {
        eprintln!("  {name:<40} {:>8.1}ms", *t * 1e3);
    }
    let z3 = stats.z3_timing.0;
    eprintln!(
        "[Z3-TIMING] build {:>8.1}ms  solve {:>8.1}ms",
        z3.build * 1e3,
        z3.solve * 1e3
    );
    let mut origins: Vec<_> = stats.z3_by_origin.0.iter().collect();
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
