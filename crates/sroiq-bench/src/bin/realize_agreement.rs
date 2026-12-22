//! Head-to-head realization & instance-retrieval agreement harness against Konclude.

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::canonical::Consistency as CanonConsistency;
use sroiq_syntax::Ontology;
use sroiq_tableau::{Consistency, ReasonerSession};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

fn parse_ontology(path: &Path) -> Result<Ontology, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let text = String::from_utf8_lossy(&bytes);
    if bytes.len() >= 5 * 1024 * 1024
        && std::env::var("SROIQ_SERIAL_PARSE").is_err()
        && let Ok(o) = sroiq_io::parallel::parse(&text)
    {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::ofn::parse(&text) {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::xml::parse_owlxml(&text) {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::rdf::parse_rdfxml(&bytes) {
        return Ok(o);
    }
    if let Ok(o) = sroiq_io::rdf::parse_turtle(&bytes) {
        return Ok(o);
    }
    Err(format!("failed to parse {}", path.display()))
}

fn main() -> ExitCode {
    tracing_subscriber::fmt()
        .with_env_filter(tracing_subscriber::EnvFilter::from_default_env())
        .with_writer(std::io::stderr)
        .init();

    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        eprintln!("Usage: realize-agreement <ontology.owl> [--check-instances]");
        return ExitCode::from(2);
    }
    let path = PathBuf::from(&args[0]);
    let check_instances = args.iter().any(|a| a == "--check-instances");

    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus");
    let Some(konclude) = KoncludeInvocation::detect(&corpus) else {
        eprintln!("error: Konclude binary not found");
        return ExitCode::from(2);
    };

    let ontology = match parse_ontology(&path) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("PARSE_ERROR: {e}");
            return ExitCode::from(2);
        }
    };

    let t0 = Instant::now();
    let session = match ReasonerSession::from_ontology(ontology.clone()) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("COMPILE_ERROR: {e}");
            return ExitCode::from(1);
        }
    };
    let sroiq_cons = session.check_consistency();
    let (sroiq_pairs, sroiq_elapsed) = match sroiq_cons {
        Consistency::Inconsistent => (BTreeSet::new(), t0.elapsed()),
        Consistency::Unknown => {
            eprintln!("SROIQ_UNKNOWN consistency ({:?})", t0.elapsed());
            return ExitCode::from(1);
        }
        Consistency::Consistent => {
            let hierarchy = match session.classify() {
                Ok(h) => h,
                Err(e) => {
                    eprintln!("SROIQ_CLASSIFY_ERROR: {e} ({:?})", t0.elapsed());
                    return ExitCode::from(1);
                }
            };
            let realized = match session.realize() {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("SROIQ_REALIZE_ERROR: {e} ({:?})", t0.elapsed());
                    return ExitCode::from(1);
                }
            };
            let elapsed = t0.elapsed();
            // Build transitive superclass + equivalence closure so we compare
            // full (closed) instance assertions against Konclude and is_instance_of.
            let mut supers: std::collections::BTreeMap<
                sroiq_syntax::ConceptName,
                Vec<sroiq_syntax::ConceptName>,
            > = std::collections::BTreeMap::new();
            for &(sub, sup) in &hierarchy.direct_subsumptions {
                supers.entry(sub).or_default().push(sup);
            }
            for eq in &hierarchy.equivalence_classes {
                for &a in eq {
                    for &b in eq {
                        if a != b {
                            supers.entry(a).or_default().push(b);
                        }
                    }
                }
            }
            let mut closed_supers: std::collections::BTreeMap<
                sroiq_syntax::ConceptName,
                BTreeSet<sroiq_syntax::ConceptName>,
            > = std::collections::BTreeMap::new();
            for &c in &hierarchy.concepts {
                let mut seen = BTreeSet::new();
                let mut stack = vec![c];
                while let Some(cur) = stack.pop() {
                    if !seen.insert(cur) {
                        continue;
                    }
                    if let Some(nexts) = supers.get(&cur) {
                        stack.extend(nexts.iter().copied());
                    }
                }
                closed_supers.insert(c, seen);
            }

            let mut pairs = BTreeSet::new();
            let interner = ontology.interner();
            for &(c, ind) in &realized.assertions {
                let Some(i_iri) = interner.resolve_individual(ind) else {
                    continue;
                };
                if i_iri.starts_with("_:") {
                    continue;
                }
                let all_c = closed_supers
                    .get(&c)
                    .into_iter()
                    .flat_map(|s| s.iter().copied())
                    .chain(std::iter::once(c));
                for sup in all_c {
                    let Some(c_iri) = interner.resolve_concept(sup) else {
                        continue;
                    };
                    if c_iri == OWL_THING || c_iri == OWL_NOTHING {
                        continue;
                    }
                    pairs.insert((c_iri.to_owned(), i_iri.to_owned()));
                }
            }
            if check_instances {
                // Verify instances_of and is_instance_of agree with realize() on every (class, ind) pair.
                for raw_c in 0..interner.concept_count() {
                    let c = sroiq_syntax::ConceptName::from_raw(raw_c as u32);
                    let Some(c_iri) = interner.resolve_concept(c) else {
                        continue;
                    };
                    if c_iri == OWL_THING || c_iri == OWL_NOTHING {
                        continue;
                    }
                    let expr = sroiq_syntax::Concept::named(c);
                    let retrieved = match session.instances_of(&expr) {
                        Ok(v) => v,
                        Err(e) => {
                            eprintln!("INSTANCES_OF_ERROR({c_iri}): {e}");
                            return ExitCode::from(1);
                        }
                    };
                    for raw_i in 0..interner.individual_count() {
                        let ind = sroiq_syntax::IndividualName::from_raw(raw_i as u32);
                        let Some(i_iri) = interner.resolve_individual(ind) else {
                            continue;
                        };
                        if i_iri.starts_with("_:") {
                            continue;
                        }
                        let in_real = pairs.contains(&(c_iri.to_owned(), i_iri.to_owned()));
                        if retrieved.contains(&ind) != in_real {
                            eprintln!(
                                "INSTANCES_OF_MISMATCH({c_iri}, {i_iri}): instances_of={} realize={in_real}",
                                retrieved.contains(&ind)
                            );
                            return ExitCode::from(1);
                        }
                        let is_inst = match session.is_instance_of(ind, &expr) {
                            Ok(v) => v,
                            Err(e) => {
                                eprintln!("IS_INSTANCE_OF_ERROR({c_iri}, {i_iri}): {e}");
                                return ExitCode::from(1);
                            }
                        };
                        if is_inst != in_real {
                            eprintln!(
                                "IS_INSTANCE_OF_MISMATCH({c_iri}, {i_iri}): is_instance_of={is_inst} realize={in_real}"
                            );
                            return ExitCode::from(1);
                        }
                    }
                }
            }
            (pairs, elapsed)
        }
    };

    let tk = Instant::now();
    let konclude_facts = match konclude.realize_facts(&path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("KONCLUDE_ERROR: {e}");
            return ExitCode::from(2);
        }
    };
    let konclude_elapsed = tk.elapsed();

    let sroiq_is_cons = sroiq_cons == Consistency::Consistent;
    let konclude_is_cons = konclude_facts.consistency == CanonConsistency::Consistent;
    if sroiq_is_cons != konclude_is_cons {
        println!(
            "MISMATCH consistency: sroiq={sroiq_cons:?} konclude={:?} (sroiq={:.2}s konclude={:.2}s)",
            konclude_facts.consistency,
            sroiq_elapsed.as_secs_f64(),
            konclude_elapsed.as_secs_f64()
        );
        return ExitCode::from(1);
    }
    if !sroiq_is_cons {
        println!(
            "PASS inconsistent (sroiq={:.2}s konclude={:.2}s)",
            sroiq_elapsed.as_secs_f64(),
            konclude_elapsed.as_secs_f64()
        );
        return ExitCode::SUCCESS;
    }

    // Filter Konclude pairs to named classes & individuals present in the input ontology.
    let interner = ontology.interner();
    let known_classes: BTreeSet<String> = (0..interner.concept_count())
        .filter_map(|i| interner.resolve_concept(sroiq_syntax::ConceptName::from_raw(i as u32)))
        .filter(|s| *s != OWL_THING && *s != OWL_NOTHING)
        .map(str::to_owned)
        .collect();
    let known_inds: BTreeSet<String> = (0..interner.individual_count())
        .filter_map(|i| {
            interner.resolve_individual(sroiq_syntax::IndividualName::from_raw(i as u32))
        })
        .filter(|s| !s.starts_with("_:"))
        .map(str::to_owned)
        .collect();
    let konclude_pairs: BTreeSet<(String, String)> = konclude_facts
        .realization
        .into_iter()
        .filter(|(c, i)| known_classes.contains(c) && known_inds.contains(i))
        .collect();

    let missing: Vec<_> = konclude_pairs.difference(&sroiq_pairs).collect();
    let unexpected: Vec<_> = sroiq_pairs.difference(&konclude_pairs).collect();
    if missing.is_empty() && unexpected.is_empty() {
        println!(
            "PASS pairs={} sroiq={:.2}s konclude={:.2}s",
            sroiq_pairs.len(),
            sroiq_elapsed.as_secs_f64(),
            konclude_elapsed.as_secs_f64()
        );
        ExitCode::SUCCESS
    } else {
        println!(
            "MISMATCH sroiq_pairs={} konclude_pairs={} missing={} unexpected={} sroiq={:.2}s konclude={:.2}s",
            sroiq_pairs.len(),
            konclude_pairs.len(),
            missing.len(),
            unexpected.len(),
            sroiq_elapsed.as_secs_f64(),
            konclude_elapsed.as_secs_f64()
        );
        for (c, i) in missing.iter().take(10) {
            println!("  MISSING: {c}({i})");
        }
        for (c, i) in unexpected.iter().take(10) {
            println!("  UNEXPECTED: {c}({i})");
        }
        ExitCode::from(1)
    }
}
