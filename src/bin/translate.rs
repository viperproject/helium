//! Parse a Viper file, typecheck it, lower to VMIR, and print the resulting
//! `vmir::Program`.
//!
//! Usage: `cargo run --bin translate -- cases/foo.vpr [--derived] [--config <helium.toml>] [-Hsection.key=value]...`
//!
//! The config file is found as for `verify`; of its keys only
//! `triggers.antecedent_triggers` changes the translation.
//!
//! With `--derived`, also dump each resource's derived members (its address
//! location and snapshot) — which are *not* stored in plain VMIR but computed on
//! demand via `Resource::derive_location` / `derive_snapshot`.

mod cli;

use clap::Parser;
use helium::translate;
use helium::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, typecheck_program, viper_parser,
    visit::{AstVisitor, AstVisitorMut},
};
use std::{error::Error, fs, path::PathBuf};

#[derive(Parser)]
struct Args {
    file: PathBuf,
    /// Include derived locations and snapshots.
    #[arg(long)]
    derived: bool,
    #[command(flatten)]
    settings: cli::Settings,
}

fn main() -> Result<(), Box<dyn Error>> {
    let args = Args::parse();
    let (config, _, _) = args.settings.load()?;
    let input = fs::read_to_string(args.file)?;

    let mut program = viper_parser::vpr_program(&input)?;

    let mut ident_collector = IdentCollector::default();
    ident_collector.visit(&mut program);
    let interner = ident_collector.finalize();

    let mut globals_collector = GlobalsCollector::new(&interner);
    globals_collector.visit(&program);
    let globals = globals_collector
        .finalize()
        .map_err(|e| format!("globals error: {e:?}"))?;

    inline_macros(&mut program, &interner).map_err(|e| format!("macro inlining failed: {e:?}"))?;
    disambiguate(&mut program, &interner, &globals)
        .map_err(|e| format!("disambiguation failed: {e:?}"))?;

    let typed = typecheck_program(&mut program, interner, &globals)
        .map_err(|e| format!("typecheck failed: {e:?}"))?;

    let vmir =
        translate::translate(&typed, &config).map_err(|e| format!("translation failed: {e:?}"))?;

    println!("{}", vmir);
    if args.derived {
        println!("\n; --- derived members ---");
        print!("{}", vmir.derived_dump());
    }
    Ok(())
}
