//! Finite fibres partitioned into uniform positive-sized blocks.
pub mod certificate;
mod propose;
pub mod verify;

use super::Limits;
use sroiq_syntax::Ontology;
use std::sync::Arc;
use std::time::Instant;

#[derive(Default)]
pub(super) struct Derivation {
    pub verified: Option<certificate::Verified>,
    pub extract_propose_ns: u128,
    pub verify_ns: u128,
    pub budget_miss: bool,
}

pub(super) fn derive(source: Arc<Ontology>, limits: Limits) -> Derivation {
    let started = Instant::now();
    let proposal = propose::propose(source.clone(), limits);
    let mut result = Derivation {
        extract_propose_ns: started.elapsed().as_nanos(),
        ..Derivation::default()
    };
    match proposal {
        Err(()) => result.budget_miss = true,
        Ok(None) => {}
        Ok(Some(certificate)) => {
            let started = Instant::now();
            match verify::verify(&source, certificate, limits) {
                Ok(verified) => result.verified = Some(verified),
                Err(rejection) => {
                    result.budget_miss |= rejection == super::verify::Rejected::Budget
                }
            }
            result.verify_ns = started.elapsed().as_nanos();
        }
    }
    result
}

#[cfg(test)]
mod tests;
