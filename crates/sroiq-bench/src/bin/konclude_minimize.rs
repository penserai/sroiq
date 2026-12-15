//! Block-minimize an ontology while preserving one Konclude taxonomy fact.
//! This is diagnostic tooling for isolating external-agreement gaps.

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_syntax::AxiomId;
use sroiq_tableau::locality::Module;
use std::path::{Path, PathBuf};

#[derive(Clone)]
enum Predicate {
    Unsat(String),
    Subsumed(String, String),
    IntersectionUnsat(String, String),
}

fn candidate_ontology(
    source: &sroiq_syntax::Ontology,
    retained: &[AxiomId],
) -> sroiq_syntax::Ontology {
    let module = Module {
        axioms: retained.iter().copied().collect(),
        signature: sroiq_tableau::Signature::new(),
    };
    sroiq_tableau::shif::reinterned_module(source, &module)
}

fn holds(
    konclude: &KoncludeInvocation,
    source: &sroiq_syntax::Ontology,
    retained: &[AxiomId],
    predicate: &Predicate,
    scratch: &Path,
) -> Result<bool, Box<dyn std::error::Error>> {
    let mut candidate = candidate_ontology(source, retained);
    let probe = candidate
        .interner_mut()
        .intern_individual("urn:sroiq:konclude-minimize:probe");
    let probe_type = match predicate {
        Predicate::Unsat(class) => {
            let class = candidate.interner_mut().intern_concept(class);
            sroiq_syntax::Concept::named(class)
        }
        Predicate::Subsumed(sub, sup) => {
            let sub = candidate.interner_mut().intern_concept(sub);
            let sup = candidate.interner_mut().intern_concept(sup);
            sroiq_syntax::Concept::and([
                sroiq_syntax::Concept::named(sub),
                sroiq_syntax::Concept::not(sroiq_syntax::Concept::named(sup)),
            ])
        }
        Predicate::IntersectionUnsat(left, right) => {
            let left = candidate.interner_mut().intern_concept(left);
            let right = candidate.interner_mut().intern_concept(right);
            sroiq_syntax::Concept::and([
                sroiq_syntax::Concept::named(left),
                sroiq_syntax::Concept::named(right),
            ])
        }
    };
    candidate.add_axiom(sroiq_syntax::Axiom::ClassAssertion(probe_type, probe));
    std::fs::write(scratch, sroiq_io::emit::emit(&candidate))?;
    Ok(!konclude.check_consistency(scratch)?)
}

fn write_checkpoint(
    source: &sroiq_syntax::Ontology,
    retained: &[AxiomId],
    output: &Path,
) -> Result<(), Box<dyn std::error::Error>> {
    let candidate = candidate_ontology(source, retained);
    std::fs::write(output, sroiq_io::emit::emit(&candidate))?;
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.len() < 4 {
        return Err("usage: konclude_minimize INPUT.ofn OUTPUT.ofn MAX_EVALS unsat CLASS_IRI | subsumed SUB_IRI SUPER_IRI | intersection-unsat LEFT_IRI RIGHT_IRI".into());
    }
    let input = PathBuf::from(&args[0]);
    let output = PathBuf::from(&args[1]);
    let max_evals = args[2].parse::<usize>()?;
    let predicate = match args[3].as_str() {
        "unsat" if args.len() == 5 => Predicate::Unsat(args[4].clone()),
        "subsumed" if args.len() == 6 => Predicate::Subsumed(args[4].clone(), args[5].clone()),
        "intersection-unsat" if args.len() == 6 => {
            Predicate::IntersectionUnsat(args[4].clone(), args[5].clone())
        }
        _ => return Err("invalid predicate arguments".into()),
    };
    let source = sroiq_io::ofn::parse(&std::fs::read_to_string(&input)?)
        .map_err(|errors| format!("{errors:?}"))?;
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../corpus");
    let konclude =
        KoncludeInvocation::detect(&corpus).ok_or("Konclude is not installed; set KONCLUDE_BIN")?;
    let scratch = output.with_extension("candidate.ofn");
    let mut retained = source.axioms().map(|(id, _)| id).collect::<Vec<_>>();
    let mut evals = 1usize;
    if !holds(&konclude, &source, &retained, &predicate, &scratch)? {
        return Err("predicate does not hold on the input ontology".into());
    }
    write_checkpoint(&source, &retained, &output)?;
    eprintln!("eval={evals} retained={} initial", retained.len());

    // Begin with 32 partitions: semantic proofs usually span both halves of a
    // large ontology, while most of 32 coarse blocks are irrelevant. After an
    // accepted deletion, retry at the same granularity; otherwise double it.
    let mut partitions = retained.len().clamp(2, 32);
    while retained.len() > 1 && evals < max_evals {
        let chunk = retained.len().div_ceil(partitions);
        let mut removed = false;
        let mut start = 0usize;
        while start < retained.len() && evals < max_evals {
            let end = (start + chunk).min(retained.len());
            let mut candidate = Vec::with_capacity(retained.len() - (end - start));
            candidate.extend_from_slice(&retained[..start]);
            candidate.extend_from_slice(&retained[end..]);
            if candidate.is_empty() {
                start = end;
                continue;
            }
            evals += 1;
            if holds(&konclude, &source, &candidate, &predicate, &scratch)? {
                retained = candidate;
                write_checkpoint(&source, &retained, &output)?;
                eprintln!(
                    "eval={evals} retained={} removed={} partitions={partitions}",
                    retained.len(),
                    end - start
                );
                removed = true;
                break;
            }
            start = end;
        }
        if !removed {
            if partitions >= retained.len() {
                break;
            }
            partitions = (partitions * 2).min(retained.len());
            eprintln!(
                "eval={evals} retained={} refine={partitions}",
                retained.len()
            );
        }
    }
    let _ = std::fs::remove_file(&scratch);
    eprintln!(
        "done: evals={evals} retained={} output={}",
        retained.len(),
        output.display()
    );
    Ok(())
}
