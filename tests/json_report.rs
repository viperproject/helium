//! The layout of `verify --json`, for the readers that live outside this
//! repository. A change that breaks this test needs a new `JSON_SCHEMA`.

use serde_json::Value;
use std::process::{Command, Output};

/// The objects of a report and the keys a reader finds in them. The keys are the
/// field names of the Rust types, so renaming a field shows up here.
const SCHEMA_4: &[(&str, &str)] = &[
    (
        "",
        "schema commit dirty file config ok error results phases total member_times stats \
         peak_rss_mb",
    ),
    ("/results/0", "name status detail position"),
    (
        "/stats",
        "saturations reduces probe_saturations probe_iterations probe_early_stops \
         block_scratch_clones block_scratch_saturations block_scratch_iterations \
         block_scratch_inherits sat_iterations inst_deferred \
         inst_guard_skips inst_matches inst_memo_hits inst_generation_peak egraph_nodes_peak \
         egraph_classes_peak insts_processed rule_applications per_rule prove_calls \
         prove_inconsistent prove_dead_block prove_goal_true prove_memo prove_folding \
         prove_probe prove_contradiction prove_perm_positive_structural prove_z3_skipped \
         prove_refuted timing graph_timing z3_timing z3_by_origin rule_timing",
    ),
    ("/stats/timing", "rules rebuild"),
    ("/stats/graph_timing", "ground scratch probe scratch_clone"),
    (
        "/stats/z3_timing",
        "build solve init assert calls unsat sat unknown facts scratch_scopes retries \
         failed_memo_hits",
    ),
    (
        "/stats/z3_by_origin/0",
        "unit construct obligation queries unsat sat unknown retried seconds",
    ),
];

fn report(out: &Output) -> Value {
    serde_json::from_slice(&out.stdout).expect("a JSON report")
}

#[test]
fn schema_4_keeps_its_keys() {
    // The case needs Z3, so `z3_by_origin` has an entry.
    let out = Command::new(env!("CARGO_BIN_EXE_verify"))
        .env_clear()
        .args([
            "--config",
            "config.toml",
            "--json",
            "tests/cases/passing/unique/generic_through_case_split.vpr",
        ])
        .output()
        .expect("verify runs");
    let report = report(&out);
    assert!(out.status.success(), "{report}");
    assert_eq!(report["schema"], 4);
    for (object, keys) in SCHEMA_4 {
        let found = report.pointer(object).and_then(Value::as_object);
        let found = found.unwrap_or_else(|| panic!("no object at `{object}`: {report}"));
        for key in keys.split_whitespace() {
            assert!(found.contains_key(key), "no `{object}/{key}`: {report}");
        }
    }
    let rules = report["stats"]["rule_timing"].as_object().unwrap();
    assert!(!rules.is_empty() && rules.values().all(Value::is_f64));
}

/// A warning is in both reports and leaves the verdicts and the exit code alone.
#[test]
fn warnings_are_reported_once_per_file() {
    let run = |case: &str, flags: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_verify"))
            .env_clear()
            .args(["--suite", case])
            .args(flags)
            .output()
            .expect("verify runs");
        assert!(out.status.success(), "{case}");
        out
    };
    let case = "tests/cases/passing/functions/bare_decreases.vpr";
    let message = "`decreases` is ignored, termination is not checked";
    assert_eq!(
        report(&run(case, &["--json"]))["warnings"],
        serde_json::json!([{ "message": message, "members": ["zero", "one"] }])
    );
    let text = String::from_utf8(run(case, &[]).stdout).unwrap();
    let warnings: Vec<_> = text.lines().filter(|l| !l.starts_with("  [OK] ")).collect();
    let warning = format!("[WARNING] {message} (members: 2, `--json` names them)");
    assert_eq!(warnings, [warning]);

    let case = "tests/cases/passing/recursion.vpr";
    assert_eq!(report(&run(case, &["--json"])).get("warnings"), None);
    let text = String::from_utf8(run(case, &[]).stdout).unwrap();
    assert!(text.lines().all(|l| l.starts_with("  [OK] ")), "{text}");
}

#[test]
fn command_line_overrides_environment_then_file() {
    // The case needs Z3. The template enables it, the environment disables it.
    let run = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_verify"))
            .args([
                "--json",
                "tests/cases/passing/unique/generic_through_case_split.vpr",
            ])
            .env_clear()
            .env("HELIUM_SMT_ENABLED", "false")
            .args(flags)
            .output()
            .unwrap()
    };
    assert!(run(&["--suite"]).status.success());
    assert!(!run(&["--suite", "-Hsmt.enabled=true"]).status.success());
    let disabled = run(&["--config", "config.toml"]);
    let disabled = report(&disabled);
    let mut results = disabled["results"].as_array().unwrap().iter();
    let failure = results.find(|r| r["name"] == "m").unwrap();
    assert!(
        failure["detail"]
            .as_str()
            .unwrap()
            .contains("assertion failed")
    );
    assert_eq!(failure["position"], "13:10");
    let enabled = run(&[
        "--config",
        "config.toml",
        "-Hsmt.enabled=false",
        "-Hsmt.enabled=true",
    ]);
    assert!(enabled.status.success());
    assert_eq!(
        report(&enabled)["overrides"],
        serde_json::json!([
            "HELIUM_SMT_ENABLED=false",
            "-Hsmt.enabled=false",
            "-Hsmt.enabled=true"
        ])
    );
}

/// `smt.rlimit` is unset by default, but the environment can still set it.
#[test]
fn environment_sets_the_resource_limit() {
    let run = |rlimit: &str| {
        Command::new(env!("CARGO_BIN_EXE_verify"))
            .args([
                "--json",
                "--config",
                "config.toml",
                "tests/cases/passing/adt/tester_as_trigger.vpr",
            ])
            .env_clear()
            .env("HELIUM_SMT_RLIMIT", rlimit)
            .output()
            .unwrap()
    };
    assert_eq!(
        report(&run("500000"))["overrides"],
        serde_json::json!(["HELIUM_SMT_RLIMIT=500000"])
    );
    assert!(!run("-1").status.success());
}

#[test]
fn both_commands_reject_bad_settings() {
    for bin in [
        env!("CARGO_BIN_EXE_verify"),
        env!("CARGO_BIN_EXE_translate"),
    ] {
        for flags in [
            &["-Hsmt.enable=true"][..],
            &["-Hsmt.enabled=1", "-Hsmt.enabled=true"],
            &["-Hsmt.rlimit=-1"],
            &[r#"-Hsmt.solver="z4""#],
            &[
                r#"-Hrewrite.drop_rules=["unknown-rule"]"#,
                "-Hrewrite.drop_rules=[]",
            ],
        ] {
            let out = Command::new(bin)
                .env_clear()
                .args([
                    "--config",
                    "config.toml",
                    "tests/cases/passing/adt/tester_as_trigger.vpr",
                ])
                .args(flags)
                .output()
                .unwrap();
            assert!(!out.status.success(), "{bin} accepted {flags:?}");
            assert!(out.stdout.is_empty());
        }
    }
}

#[test]
fn translate_applies_trigger_settings() {
    let run = |arg: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_translate"))
            .env_clear()
            .args([
                "--config",
                "config.toml",
                "tests/cases/passing/true_triggers/antecedent_learned_later.vpr",
                arg,
            ])
            .output()
            .unwrap();
        assert!(out.status.success());
        out.stdout
    };
    assert_ne!(
        run("-Htriggers.antecedent_triggers=true"),
        run("-Htriggers.antecedent_triggers=false")
    );
}
