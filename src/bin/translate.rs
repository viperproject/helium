//! Parse a Viper file, typecheck it, lower to VMIR, and print the resulting
//! `vmir::Program`.
//!
//! Usage: `cargo run --bin translate -- cases/foo.vpr [--derived] [--config <helium.toml>] [-Hsection.key=value]...`
//!
//! The config file is found as for `verify`; of its keys only
//! `triggers.antecedent_triggers` and `prover.assume_injectivity_on_inhale` change the
//! translation.
//!
//! With `--derived`, also dump each resource's derived members (its address
//! location and snapshot) — which are *not* stored in plain VMIR but computed on
//! demand via `Resource::derive_location` / `derive_snapshot`.

mod cli;

use clap::Parser;
use helium::translate;
use helium::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, typecheck_program, viper_parser,
    walk::AstWalkable,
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
    program.walk_mut(&mut ident_collector);
    let interner = ident_collector.finalize();

    let mut globals_collector = GlobalsCollector::new(&interner);
    program.walk(&mut globals_collector);
    let globals = globals_collector.finalize().expect("globals error");

    inline_macros(&mut program, &interner).expect("macro inlining failed");
    disambiguate(&mut program, &interner, &globals).expect("disambiguation failed");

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
