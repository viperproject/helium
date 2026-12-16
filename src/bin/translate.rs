//! Parse a Silver file, typecheck it, lower to VMIR, and print the resulting
//! `vmir::Program`.
//!
//! Usage: `cargo run --bin translate -- cases/foo.vpr [--derived] [--config <helium.toml>]`
//!
//! The config file is found as for `verify`; of its keys only
//! `triggers.antecedent_triggers` changes the translation.
//!
//! With `--derived`, also dump each resource's derived members (its address
//! location and snapshot) — which are *not* stored in plain VMIR but computed on
//! demand via `Resource::derive_location` / `derive_snapshot`.

use silver_oxide::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, typecheck_program, viper_parser,
    walk::AstWalkable,
};
use silver_oxide::{Config, translate};
use std::{error::Error, fs, path::PathBuf};

fn main() -> Result<(), Box<dyn Error>> {
    const USAGE: &str = "usage: translate <file.vpr> [--derived] [--config <helium.toml>]";
    let (mut file, mut derived, mut config) = (None, false, None);
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--derived" => derived = true,
            "--config" => config = Some(PathBuf::from(args.next().ok_or(USAGE)?)),
            flag if flag.starts_with("--") => {}
            _ => file = Some(arg),
        }
    }
    let file = file.ok_or(USAGE)?;
    let (config, _) = Config::load(config.as_deref()).map_err(|e| e.to_string())?;
    let input = fs::read_to_string(file)?;

    let mut program = viper_parser::vpr_program(&input)?;

    let mut ident_collector = IdentCollector::default();
    program.walk_mut(&mut ident_collector);
    let interner = ident_collector.finalize();

    let mut globals_collector = GlobalsCollector::new(&interner);
    program.walk(&mut globals_collector);
    let globals = globals_collector.finalize().expect("globals error");

    disambiguate(&mut program, &interner, &globals).expect("disambiguation failed");
    inline_macros(&mut program, &interner).expect("macro inlining failed");

    let typed = typecheck_program(&mut program, interner, &globals)
        .map_err(|e| format!("typecheck failed: {e:?}"))?;

    let vmir =
        translate::translate(&typed, &config).map_err(|e| format!("translation failed: {e:?}"))?;

    println!("{}", vmir);
    if derived {
        println!("\n; --- derived members ---");
        print!("{}", vmir.derived_dump());
    }
    Ok(())
}
