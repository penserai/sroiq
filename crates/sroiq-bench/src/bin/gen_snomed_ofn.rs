//! `gen-snomed-ofn` — write a SNOMED-shaped OFN ontology to disk at a
//! given size. Used by `bench-vs-hermit --ontology` and
//! `bench-vs-elk --ontology` for scaling comparisons against external
//! reasoners.
//!
//! The fixture shape mirrors
//! [`sroiq_conformance::ontologies::snomed_shaped::build`] exactly:
//! 4-ary subclass tree + `∃hasPart.C_(i-1)` on every odd concept +
//! `hasPart ∘ hasPart ⊑ hasPart` role chain. EL-profile only.
//!
//! ## CLI
//!
//! ```text
//! gen-snomed-ofn --size 50000 --output corpus/snomed-50k/ontology.ofn
//! ```
//!
//! Skipping `--output` writes to stdout. Sizes >100K are practical
//! for ELK comparison; >500K stresses the parsers more than the
//! reasoners.

use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

const NAMESPACE: &str = "http://snomed-shaped/";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let mut size: usize = 10_000;
    let mut output: Option<PathBuf> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_help(args.first().map_or("gen-snomed-ofn", String::as_str));
                return ExitCode::SUCCESS;
            }
            "--size" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --size requires a value");
                    return ExitCode::from(2);
                };
                match v.parse() {
                    Ok(n) if n >= 4 => size = n,
                    _ => {
                        eprintln!("error: --size must be an integer ≥ 4 (got {v:?})");
                        return ExitCode::from(2);
                    }
                }
                i += 2;
            }
            "--output" => {
                let Some(v) = args.get(i + 1) else {
                    eprintln!("error: --output requires a path");
                    return ExitCode::from(2);
                };
                output = Some(PathBuf::from(v));
                i += 2;
            }
            other => {
                eprintln!("error: unrecognised argument {other:?}");
                return ExitCode::from(2);
            }
        }
    }

    let ofn = render(size);

    match output {
        Some(path) => {
            if let Some(parent) = path.parent()
                && let Err(e) = fs::create_dir_all(parent)
            {
                eprintln!("error: cannot create {}: {e}", parent.display());
                return ExitCode::FAILURE;
            }
            if let Err(e) = fs::write(&path, &ofn) {
                eprintln!("error: cannot write {}: {e}", path.display());
                return ExitCode::FAILURE;
            }
            eprintln!(
                "wrote {} ({} concepts, {} bytes)",
                path.display(),
                size,
                ofn.len()
            );
        }
        None => {
            if let Err(e) = std::io::stdout().write_all(ofn.as_bytes()) {
                eprintln!("error: stdout write failed: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}

fn print_help(prog: &str) {
    println!(
        "{prog} — generate a SNOMED-shaped OFN ontology at a given size.

Usage:
  {prog} --size N [--output PATH]

Options:
  --size N           Number of named concepts in the tree. Required;
                     must be ≥ 4. Typical values: 10000, 50000,
                     100000.
  --output PATH      Write to PATH (parent dirs created if needed).
                     Default: stdout.
  -h, --help         Show this message and exit.

Shape (matches sroiq_conformance::ontologies::snomed_shaped::build):
  - 4-ary subclass tree: parent(i) = (i-1)/4.
  - Every odd-indexed concept gets `C_i ⊑ ∃hasPart.C_(i-1)`.
  - One role chain axiom: hasPart ∘ hasPart ⊑ hasPart."
    );
}

fn render(n: usize) -> String {
    // Estimate buffer size: ~80 bytes per concept + ~60 per axiom.
    // ~3 axioms per concept on average → ~260 bytes per concept.
    let mut out = String::with_capacity(n.saturating_mul(260));

    // Header.
    out.push_str("Prefix(:=<");
    out.push_str(NAMESPACE);
    out.push_str(">)\n");
    out.push_str("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n");
    out.push_str("Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n");
    out.push_str("Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n");
    out.push_str("Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\n");
    out.push_str("Ontology(<");
    out.push_str(NAMESPACE);
    out.push_str(">\n\n");

    // Class declarations.
    for i in 0..n {
        out.push_str("Declaration(Class(:");
        push_concept_iri(&mut out, i);
        out.push_str("))\n");
    }
    out.push_str("Declaration(ObjectProperty(:hasPart))\n\n");

    // 4-ary subclass tree.
    for i in 1..n {
        let parent = (i - 1) / 4;
        out.push_str("SubClassOf(:");
        push_concept_iri(&mut out, i);
        out.push_str(" :");
        push_concept_iri(&mut out, parent);
        out.push_str(")\n");
    }

    // Existential restrictions on odd indices: C_i ⊑ ∃hasPart.C_(i-1).
    for i in (1..n).step_by(2) {
        out.push_str("SubClassOf(:");
        push_concept_iri(&mut out, i);
        out.push_str(" ObjectSomeValuesFrom(:hasPart :");
        push_concept_iri(&mut out, i - 1);
        out.push_str("))\n");
    }

    // Role chain.
    out.push_str("\nSubObjectPropertyOf(ObjectPropertyChain(:hasPart :hasPart) :hasPart)\n");
    out.push_str(")\n");

    out
}

fn push_concept_iri(out: &mut String, idx: usize) {
    use std::fmt::Write;
    let _ = write!(out, "C{idx:08}");
}
