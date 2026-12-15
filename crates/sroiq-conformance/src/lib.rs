//! Differential conformance tests for the SROIQ reasoner.
//!
//! `corpus/<name>/expected.txt` holds canonical reasoning facts for each
//! ontology, generated from HermiT (the reference implementation we follow).
//! The conformance tests load each ontology two ways:
//!
//! - via [`ontologies::<name>::build`] for our reasoner;
//! - via the matching `corpus/<name>/ontology.ofn` for HermiT (offline,
//!   captured into `expected.txt`).
//!
//! Both must produce byte-identical [`canonical::CanonicalFacts`].
//!
//! See `corpus/README.md` for the canonical-format spec and the regeneration
//! workflow.

pub mod canonical;
pub mod ontologies;
pub mod oracle;
pub mod owl2;

use canonical::{CanonicalFacts, Consistency as CanonicalConsistency};
use sroiq_syntax::Ontology;
use sroiq_tableau::{
    ClassHierarchy, ClassifyAlgo, Consistency, ForallMode, Realization, ReasonerError,
    ReasonerSession, classify_with_algo_and_forall,
};
use std::collections::BTreeMap;
use std::path::PathBuf;

/// Emit canonical facts using full entity IRIs. Class and individual
/// identities occupy distinct positions in the typed sections, preserving
/// OWL punning. Named equivalence classes are expanded in both directions.
pub fn canonical_facts_from_ontology(ontology: &Ontology) -> Result<CanonicalFacts, ReasonerError> {
    canonical_facts(ontology, None)
}

/// Classify through the full tableau with explicit execution modes.
/// This taxonomy-only variant leaves the realization section empty.
pub fn canonical_facts_from_ontology_with_modes(
    ontology: &Ontology,
    algo: ClassifyAlgo,
    forall_mode: ForallMode,
) -> Result<CanonicalFacts, ReasonerError> {
    let session = ReasonerSession::from_ontology(ontology.clone())?.with_forall_mode(forall_mode);
    if session.check_consistency().try_is_inconsistent()? {
        return Ok(CanonicalFacts::new(CanonicalConsistency::Inconsistent));
    }
    let hierarchy = classify_with_algo_and_forall(ontology, algo, forall_mode)?;
    Ok(facts_from_results(ontology, &hierarchy, None))
}

/// Emit the same full-IRI facts with an explicit worker count.
pub fn canonical_facts_from_ontology_with_threads(
    ontology: &Ontology,
    threads: usize,
) -> Result<CanonicalFacts, ReasonerError> {
    canonical_facts(ontology, Some(threads))
}

fn canonical_facts(
    ontology: &Ontology,
    threads: Option<usize>,
) -> Result<CanonicalFacts, ReasonerError> {
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    match session.check_consistency() {
        Consistency::Inconsistent => {
            return Ok(CanonicalFacts::new(CanonicalConsistency::Inconsistent));
        }
        Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
        Consistency::Consistent => {}
    }
    let (hierarchy, realization) = match threads {
        Some(n) => (
            session.classify_with_threads(n)?,
            session.realize_with_threads(n)?,
        ),
        None => (session.classify()?, session.realize()?),
    };
    Ok(facts_from_results(ontology, &hierarchy, Some(&realization)))
}

fn facts_from_results(
    ontology: &Ontology,
    hierarchy: &ClassHierarchy,
    realization: Option<&Realization>,
) -> CanonicalFacts {
    let interner = ontology.interner();
    let name = |c| {
        interner
            .resolve_concept(c)
            .filter(|_| interner.is_public_concept(c))
    };
    let mut facts = CanonicalFacts::default();
    let mut equivalent = BTreeMap::new();
    for group in &hierarchy.equivalence_classes {
        for &c in group {
            equivalent.insert(c, group.as_slice());
            for &d in group {
                if c != d
                    && let (Some(c), Some(d)) = (name(c), name(d))
                {
                    facts.subsumptions.insert((c.to_owned(), d.to_owned()));
                }
            }
        }
    }
    for &c in &hierarchy.unsatisfiable {
        if let Some(iri) = name(c) {
            facts.unsatisfiable.insert(iri.to_owned());
        }
    }
    // Classifiers may retain one representative for a taxonomy node.
    // Expand its members so presentation choices do not change identity.
    for &(sub, sup) in &hierarchy.direct_subsumptions {
        let subs = equivalent
            .get(&sub)
            .copied()
            .unwrap_or(std::slice::from_ref(&sub));
        let sups = equivalent
            .get(&sup)
            .copied()
            .unwrap_or(std::slice::from_ref(&sup));
        for &sub in subs {
            for &sup in sups {
                if let (Some(sub), Some(sup)) = (name(sub), name(sup)) {
                    facts.subsumptions.insert((sub.to_owned(), sup.to_owned()));
                }
            }
        }
    }
    if let Some(realization) = realization {
        for &(class, individual) in &realization.assertions {
            let classes = equivalent
                .get(&class)
                .copied()
                .unwrap_or(std::slice::from_ref(&class));
            for &class in classes {
                if let (Some(class), Some(individual)) =
                    (name(class), interner.resolve_individual(individual))
                {
                    facts
                        .realization
                        .insert((class.to_owned(), individual.to_owned()));
                }
            }
        }
    }
    facts
}

/// Resolve a path inside `sroiq/corpus/` from the conformance crate root.
pub fn corpus_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("corpus")
        .join(rel)
}

/// Path to a corpus entry's `expected.txt`.
pub fn expected_path(entry: &str) -> PathBuf {
    corpus_path(entry).join("expected.txt")
}

/// Path to a corpus entry's `ontology.ofn`.
pub fn ofn_path(entry: &str) -> PathBuf {
    corpus_path(entry).join("ontology.ofn")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn corpus_paths_resolve() {
        assert!(corpus_path("README.md").exists());
        assert!(expected_path("alc-toy").exists());
        assert!(ofn_path("alc-toy").exists());
        assert!(expected_path("existentials-toy").exists());
        assert!(ofn_path("existentials-toy").exists());
    }
}
