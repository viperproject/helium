# Helium

A Rust implementation for parsing, typechecking, lowering, and verifying Viper programs.

This repository is a research and verification toolchain: it reads `.vpr` files, builds an AST, resolves identifiers and globals, typechecks declarations, lowers them to an internal VMIR representation, and then runs a custom verification pipeline.

The project is centered around the verification of permission-based logic and proof obligations, with support for a broad set of Viper features and a corpus of regression tests and performance baselines.

Helium was initially developed by Jakub Adam Trzykowski.

## What this project does

- Parses Viper source files
- Resolves names and global declarations
- Typechecks the parsed program
- Translates the typed program to VMIR
- Verifies method/function/predicate proof obligations
- Tracks acceptance, rejection, and unsupported constructs through test cases
- Maintains deterministic performance baselines for verifier regressions

## Repository layout

- `src/lib.rs` – crate entry point
- `src/pipeline.rs` – end-to-end parse → typecheck → translate → verify pipeline
- `src/viper/` – parser, AST, typechecker, and Viper-specific logic
- `src/translate/` – lowering from typed Viper to VMIR
- `src/vmir/` – intermediate representation used by the verifier
- `src/verify/` – verification engine
    - `egraph/` – the e-graph: egglog's tables and the verifier's own view of their terms and classes
    - `rewrite/` – the rules over it: structural rules, function definitions and quantifiers
- `src/bin/` – command-line tools:
    - `parse.rs` – parse a file and dump the AST
    - `translate.rs` – lower a program to VMIR
    - `verify.rs` – verify a Viper file and print results
- `tests/cases/` – curated test corpus
    - `passing/` – cases that are expected to verify
    - `failing/` – cases that are expected to be rejected
    - `known_limitations/` – tracked incompletenesses
    - `unsupported/` – unsupported constructs that must be reported cleanly
- `benchmarks/` – benchmark programs and their expected verdicts and cost counters (see `benchmarks/README.md`)
- `vendor/egglog/` – the [egglog](https://github.com/egraphs-good/egglog) e-graph library, as a submodule of the fork [viperproject/helium-egglog](https://github.com/viperproject/helium-egglog); `src/verify/egraph/` is built on its `egglog-bridge`, the layer below its language
- `Cargo.toml` – Rust project configuration
- `rust-toolchain.toml` – pins the nightly toolchain

## Getting started

### Prerequisites

This project requires the nightly Rust toolchain:

```bash
rustup toolchain install nightly
```

The repository pins that toolchain in `rust-toolchain.toml`.

### Build the project

egglog is a git submodule, so fetch it before the first build (or clone with `--recursive`):

```bash
git submodule update --init
cargo build
```

### Run the parser

```bash
cargo run --bin parse -- tests/cases/passing/field.vpr
```

### Print the VMIR with its inferred types

```bash
cargo run --bin translate -- tests/cases/passing/field.vpr
```

### Verify a file

```bash
cargo run --bin verify -- tests/cases/passing/field.vpr
```

Useful option:

```bash
cargo run --bin verify -- --breakdown tests/cases/passing/field.vpr
```

This prints the verification status of each member and, with `--breakdown`, the slowest verification steps, rule timings, and the time the SMT rung spent building and solving its problems. The SMT rung is on by default; turn it off in the [configuration](#configuration) to see what the e-graph tiers prove on their own.

For tools, `--json` prints one JSON object instead (statuses, phase timings, per-member times, all verifier counters, peak memory, the build's git commit):

```bash
cargo run --release --bin verify -- --json tests/cases/passing/field.vpr
```

## Configuration

`verify` and `translate` start with the defaults and apply settings in this order.

1. The file given with `--config <path>`, or `helium.toml` in the current directory if present.
2. Environment variables named after a setting, such as `HELIUM_SMT_ENABLED=false`. Only known settings are read.
3. One `-Hsection.key=value` per override. Later flags take precedence.

Values use TOML syntax, including arrays. For example, `HELIUM_SMT_ENABLED=false verify -Hsmt.enabled=true -Hsmt.rlimit=500000 file.vpr` enables the SMT solver for one run. Use single quotes in the shell to pass an array such as `'-Hrewrite.drop_rules=["contra-congruence"]'`.

Unknown keys in files or flags, bad types and unknown rule names are errors. `verify` reports overrides on stderr or in the JSON `overrides` array. `--suite` ignores the file and environment and rejects explicit settings.

[`config.toml`](config.toml) is a template that lists and explains every key at its default. Copy it to `helium.toml` and edit it, or pass it with `--config`.

The tests and perf baselines always use the defaults. Tracing and self-checks are not configuration: they stay environment variables named `HELIUM_*` (`HELIUM_VIZ`, `HELIUM_Z3_LOG`, `HELIUM_TRACE_QP`, ...).

## Typical workflow

1. Add or update a `.vpr` case in `tests/cases/`.
2. Run the relevant test set:

```bash
cargo test --test suite -- --nocapture
```

3. If a verification change intentionally affects performance, refresh the baselines:

```bash
UPDATE_PERF_BASELINE=1 cargo test --test perf_regression
```

4. Review the generated diff before committing the updated baseline files.

## Tests and quality checks

The project includes a focused test harness for correctness and cost regression:

```bash
cargo test --test suite
cargo test --test perf_regression
```

These cover:

- accepted programs verifying successfully
- rejected programs being rejected consistently
- known limitations staying tracked
- unsupported constructs being surfaced as unsupported instead of crashing the pipeline
- deterministic verification-cost changes being caught by benchmark baselines

## Notes

- This is not a standard end-user product crate; it is a verifier implementation and research tool.
- The codebase intentionally uses nightly-only Rust features and is built around a custom verification pipeline rather than a stable public API.
- `perm` always counts what is held right now; looking into a predicate does not change that. So `unfolding P(x) in perm(x.f)` is `none` if only `P(x)` is held. Carbon gives the same value, but some of its checks, such as preconditions, count the opened predicate. Silicon counts it until the same `exhale` has given something away.
- A `wildcard` is some amount above zero and below what one stored piece of the permission has (below all pieces together where no one is enough), as in Silicon by default. The amounts are taken from left to right, so fixed ones have to come first: with all of `x.f` held, `exhale acc(x.f, 1/2) && acc(x.f, wildcard)` verifies, and the other order does not. Carbon takes a `wildcard` below all that is held at the location. With a half of `x.f` and a half of `y.f`, where nothing says whether `x == y`, `exhale acc(x.f, wildcard) && acc(y.f, 1/2)` verifies here and fails in Carbon. That may be the better rule, since it does not depend on how the permission is stored.
- A `wildcard` in a quantified permission, or in front of a predicate that holds one, is one amount for all locations of the quantified permission. So `exhale forall p: Perm :: none < p ==> acc(Q(p), wildcard)` is rejected where each `Q(p)` is held with `p`: no one amount is below all of these. It is accepted if finitely many locations are asked for, or if finitely many different amounts are held and asked for, as in `x in s ? p(x) : 1/2`, or if what is held comes from opening the same predicate with the same arguments, as in `unfold acc(P(x))` and then `fold acc(P(x), wildcard)`. Helium reads the first two off the conditions: a set or a sequence that the variable is in, a value that it equals, or two limits of an integer (`0 <= i && i + 1 < n`), none of which may depend on another bound variable.
- For support and design context, the source comments and the regression corpus are the most useful reference points.

## Example verification results

The verifier reports one result per unit in the file, with statuses such as:

- `OK` – verified successfully
- `FAIL` – proof obligation not discharged
- `UNSUPPORTED` – construct is not implemented
- `ERROR` – typecheck/translation rejected the unit
- `SKIP` – dependent on a rejected or failed unit

This makes it easier to diagnose whether failures are semantic, unsupported-feature-related, or caused by a dependency chain.