//! Print Konclude's closed named superclasses for selected classes.

use sroiq_bench::konclude::KoncludeInvocation;
use std::path::{Path, PathBuf};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.len() < 2 {
        return Err("usage: konclude_query INPUT CLASS_IRI [CLASS_IRI ...]".into());
    }
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../corpus");
    let konclude =
        KoncludeInvocation::detect(&corpus).ok_or("Konclude is not installed; set KONCLUDE_BIN")?;
    let facts = konclude.classify_facts(Path::new(&args[0]))?;
    for class in &args[1..] {
        println!("[{class}]");
        if facts.unsatisfiable.contains(class) {
            println!("UNSAT");
        }
        for (_, superclass) in facts
            .subsumptions
            .range((class.to_owned(), String::new())..)
            .take_while(|(subclass, _)| subclass == class)
        {
            println!("{superclass}");
        }
    }
    Ok(())
}
