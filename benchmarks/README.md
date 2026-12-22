# Benchmarks

Helium's speed is measured by the runner in [HeliumBenchmarkData](https://github.com/The-Ray-Man/HeliumBenchmarkData), which also holds the programs it measures. CI runs it on every pull request from this repository and every push to `main` (`.github/workflows/bench.yml`).

The programs here, and what checks them:

| programs | checked by |
|---|---|
| `*.vpr` in this directory | `cargo test --test perf_regression`: the verifier's cost counters stay close to `baseline/` |
| `rust/`: realistic Rust without specifications or loops | `rust/check.sh`: every member verifies, except those in `expected_failures.txt` |
| `panic_free/`: Rust that can or cannot panic | `panic_free/check.sh`: no member that can panic verifies; it also lists those that cannot panic but fail |
| `panic_free/isolate/`: hand-written steps from a native `Int` to Prusti's encoding of one | nothing; its README says what each step shows |
| `loops/`: Rust loops with the permission invariants Prusti infers | nothing; its README lists the expected results |

The Rust suites keep the sources in `src/` and Prusti's encodings of them in `vpr/`, committed so that checking them needs no Prusti. `tools/prusti_encode.sh` makes an encoding.
