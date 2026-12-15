//! Source-certified finite-population cancellation. Misses are not verdicts.
pub mod certificate;
pub mod cover;
mod extract;
pub mod fibres;
mod solve;
pub mod verify;

use certificate::VerifiedEmpty;
use sroiq_syntax::{ConceptName, Ontology, collections::FxMap};
use std::{sync::Arc, time::Instant};

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub axioms: usize,
    pub sets: usize,
    pub facts: usize,
    pub work: usize,
    pub certificate_steps: usize,
    pub union_members: usize,
    pub expression_nodes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            axioms: 100_000,
            sets: 512,
            facts: 4096,
            work: 65_536,
            certificate_steps: 256,
            union_members: 32,
            expression_nodes: 256,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Statistics {
    pub fibre_extract_propose_ns: u128,
    pub fibre_verify_ns: u128,
    pub fibre_budget_miss: bool,
    pub extraction_ns: u128,
    pub proposal_ns: u128,
    pub verification_ns: u128,
    pub proposed: usize,
    pub rejected: usize,
    pub budget_miss: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Analysis {
    pub cover: cover::Analysis,
    pub divisibility: Option<Arc<fibres::certificate::Verified>>,
    pub empty: FxMap<ConceptName, Arc<VerifiedEmpty>>,
    pub statistics: Statistics,
}

/// Rebuild for each source snapshot; private ABox probes can share base lemmas.
pub fn derive(source: Arc<Ontology>, limits: Limits) -> Analysis {
    let mut result = derive_empty(source.clone(), limits);
    result.cover = cover::derive(source.clone(), limits);
    let fibre = fibres::derive(source, limits);
    result.divisibility = fibre.verified.map(Arc::new);
    result.statistics.fibre_extract_propose_ns = fibre.extract_propose_ns;
    result.statistics.fibre_verify_ns = fibre.verify_ns;
    result.statistics.fibre_budget_miss = fibre.budget_miss;
    result
}

fn derive_empty(source: Arc<Ontology>, limits: Limits) -> Analysis {
    let mut analysis = Analysis::default();
    let started = Instant::now();
    let ledger = extract::extract(&source, limits);
    analysis.statistics.extraction_ns = started.elapsed().as_nanos();
    let Ok(ledger) = ledger else {
        analysis.statistics.budget_miss = true;
        return analysis;
    };
    let started = Instant::now();
    let candidates = solve::propose(source.clone(), &ledger, limits);
    analysis.statistics.proposal_ns = started.elapsed().as_nanos();
    let Ok(candidates) = candidates else {
        analysis.statistics.budget_miss = true;
        return analysis;
    };
    analysis.statistics.proposed = candidates.len();
    let started = Instant::now();
    for candidate in candidates {
        match verify::verify(&source, candidate, limits) {
            Ok(verified) => {
                analysis.empty.insert(verified.class(), Arc::new(verified));
            }
            Err(rejection) => {
                analysis.statistics.rejected += 1;
                analysis.statistics.budget_miss |= rejection == verify::Rejected::Budget;
            }
        }
    }
    analysis.statistics.verification_ns = started.elapsed().as_nanos();
    analysis
}

pub(crate) fn enabled_from_env() -> bool {
    !std::env::var("SROIQ_POPULATION_REASONING")
        .is_ok_and(|v| v == "0" || v.eq_ignore_ascii_case("false"))
}

#[cfg(test)]
mod tests;
