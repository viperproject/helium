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
