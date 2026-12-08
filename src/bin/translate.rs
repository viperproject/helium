//! Parse a Silver file, typecheck it, lower to VMIR, and print the resulting
//! `vmir::Program`.
//!
//! Usage: `cargo run --bin translate -- cases/foo.vpr [--derived]`
//!
//! With `--derived`, also dump each resource's derived members (its address
//! location and snapshot) — which are *not* stored in plain VMIR but computed on
//! demand via `Resource::derive_location` / `derive_snapshot`.
//!
//! With `--relations`, print only the recognized relation axioms
//! (`verify::relation`) instead of the program. With `--raise`, run the raise
//! pass (`verify::relation::raise_relations`) first, so the printed program
//! carries the relation declarations and marks the raised axioms.

use silver_oxide::translate;
use silver_oxide::viper::{
    GlobalsCollector, IdentCollector, disambiguate, inline_macros, typecheck_program, viper_parser,
    walk::AstWalkable,
};
use std::{error::Error, fs};

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let derived = args.iter().any(|a| a == "--derived");
    let raise = args.iter().any(|a| a == "--raise");
    let relations = args.iter().any(|a| a == "--relations");
    let file = args
        .iter()
        .find(|a| !a.starts_with("--"))
        .ok_or("usage: translate <file.vpr> [--derived] [--relations] [--raise]")?;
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

    let mut vmir =
        translate::translate(&typed).map_err(|e| format!("translation failed: {e:?}"))?;

    if relations {
        let start = std::time::Instant::now();
        let found = silver_oxide::verify::relation::extract_relations(&vmir);
        print!("{}", silver_oxide::verify::relation::Named(&vmir, &found));
        eprintln!(
            "[relations] {} axioms recognized in {:.1?}",
            found.axioms.len(),
            start.elapsed()
        );
        return Ok(());
    }

    if raise {
        silver_oxide::verify::relation::raise_relations(&mut vmir);
    }
    println!("{}", vmir);
    if derived {
        println!("\n; --- derived members ---");
        print!("{}", vmir.derived_dump());
    }
    Ok(())
}
