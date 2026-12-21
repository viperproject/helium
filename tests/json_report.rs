//! The layout of `verify --json`, for the readers that live outside this
//! repository. A change that breaks this test needs a new `JSON_SCHEMA`.

use std::process::Command;

/// The text after `"key":`, up to the end of the report.
fn field<'a>(json: &'a str, key: &str) -> &'a str {
    let key = format!("\"{key}\":");
    let at = json
        .find(&key)
        .unwrap_or_else(|| panic!("no {key} in {json}"));
    json[at + key.len()..].trim_start()
}

/// The entries of the object of numbers `json` starts with. Panics on a value
/// that is not a number.
fn numbers(json: &str) -> Vec<(String, f64)> {
    let body = json.strip_prefix('{').expect("an object");
    let body = &body[..body.find('}').expect("a closed object")];
    body.split(',')
        .map(|entry| {
            let (name, value) = entry.rsplit_once(':').expect("an entry");
            let value = value.trim().parse();
            (
                name.trim().trim_matches('"').to_string(),
                value.unwrap_or_else(|_| panic!("not a number: {entry}")),
            )
        })
        .collect()
}

#[test]
fn schema_2_reports_one_time_per_rule() {
    let dir = env!("CARGO_MANIFEST_DIR");
    let out = Command::new(env!("CARGO_BIN_EXE_verify"))
        .env_clear()
        .arg("--config")
        .arg(format!("{dir}/config.toml"))
        .arg("--json")
        .arg(format!(
            "{dir}/tests/cases/passing/adt/tester_as_trigger.vpr"
        ))
        .output()
        .expect("verify runs");
    let json = String::from_utf8(out.stdout).expect("UTF-8");
    assert!(out.status.success(), "{json}");
    assert!(field(&json, "schema").starts_with("2,"), "{json}");

    let timing = numbers(field(&json, "timing"));
    let names: Vec<&str> = timing.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, ["rules", "rebuild"]);

    let per_rule = numbers(field(&json, "rule_timing"));
    assert!(
        per_rule
            .iter()
            .any(|(name, _)| name == "forall-instantiate"),
        "{per_rule:?}"
    );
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
    assert!(String::from_utf8_lossy(&disabled.stdout).contains("assertion failed"));
    let enabled = run(&[
        "--config",
        "config.toml",
        "-Hsmt.enabled=false",
        "-Hsmt.enabled=true",
    ]);
    assert!(enabled.status.success());
    let json = String::from_utf8(enabled.stdout).unwrap();
    assert!(
        field(&json, "overrides").starts_with(
            r#"["HELIUM_SMT_ENABLED=false","-Hsmt.enabled=false","-Hsmt.enabled=true"]"#
        )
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
    let json = String::from_utf8(run("500000").stdout).unwrap();
    assert!(field(&json, "overrides").starts_with(r#"["HELIUM_SMT_RLIMIT=500000"]"#));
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
