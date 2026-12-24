//! Parse a Viper file, typecheck it, lower to VMIR, and print the resulting
//! `vmir::Program`.
//!
//! Usage: `cargo run --bin translate -- cases/foo.vpr [--derived] [--config <helium.toml>] [-Hsection.key=value]...`
//!
//! The config file is found as for `verify`; of its keys only
//! `triggers.antecedent_triggers` changes the translation.
//!
//! With `--derived`, also dump each resource's snapshot type, which is *not* stored in
//! plain VMIR but computed on demand via `Resource::derive_snapshot`.

mod cli;

use clap::Parser;
use helium::message::Message;
use helium::position::{Expansions, Lines};
use helium::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, parse, typecheck_program,
    visit::{AstVisitor, AstVisitorMut},
};
use helium::{Config, translate, vmir};
use std::{error::Error, fs, path::PathBuf, process::ExitCode};

#[derive(Parser)]
struct Args {
    file: PathBuf,
    /// Include derived locations and snapshots.
    #[arg(long)]
    derived: bool,
    #[command(flatten)]
    settings: cli::Settings,
}

fn main() -> Result<ExitCode, Box<dyn Error>> {
    let args = Args::parse();
    let (config, _, _) = args.settings.load()?;
    let source = fs::read_to_string(&args.file)?;

    let mut expansions = Expansions::of(&source);
    let vmir = match lower(&source, &config, &mut expansions) {
        Ok(vmir) => vmir,
        Err(errors) => {
            let (path, lines) = (args.file.to_string_lossy(), Lines::of(&source));
            for error in errors {
                let error = error.resolved(&expansions);
                anstream::eprintln!("{}\n", error.draw(&path, &lines));
            }
            return Ok(ExitCode::FAILURE);
        }
    };

    println!("{}", vmir);
    if args.derived {
        println!("\n; --- derived members ---");
        print!("{}", vmir.derived_dump());
    }
    Ok(ExitCode::SUCCESS)
}

fn lower(
    source: &str,
    config: &Config,
    expansions: &mut Expansions,
) -> Result<vmir::Program, Vec<Message>> {
    let mut program = parse(source).map_err(|error| vec![error])?;

    let mut ident_collector = IdentCollector::default();
    ident_collector.visit(&mut program);
    let interner = ident_collector.finalize();

    let mut globals_collector = GlobalsCollector::new(&interner);
    globals_collector.visit(&program);
    let globals = globals_collector.finalize()?;

    inline_macros(&mut program, &interner, expansions)?;
    disambiguate(&mut program, &interner, &globals)?;
    let typed = typecheck_program(&mut program, interner, &globals)?;
    translate::translate(&typed, config)
}
