//! Source-checked lower bounds on successors inside a finite cover.
//!
//! A minimum k and a cover C1 ∪ ... ∪ Cn force at least
//! max(0, k - sum(j != i, upper(Cj))) successors in Ci. The parts may
//! overlap; neither disjointness nor a finite domain is assumed.
mod extract;
#[cfg(test)]
mod tests;
mod verify;

use super::{Limits, certificate::Implication};
use sroiq_syntax::{ConceptName, Ontology, Role, collections::FxMap};
use std::sync::Arc;
pub use verify::{Rejected, Verified, verify};

/// An untrusted claim, replayed exclusively against its original source AST.
#[derive(Clone, Debug)]
pub struct Certificate {
    pub source: Arc<Ontology>,
    pub class: ConceptName,
    pub role: Role,
    pub filler: ConceptName,
    pub minimum: Implication,
    pub cover: Implication,
    pub uppers: Vec<Implication>,
    pub lower: u32,
}
impl PartialEq for Certificate {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.source, &other.source)
            && self.class == other.class
            && self.role == other.role
            && self.filler == other.filler
            && self.minimum == other.minimum
            && self.cover == other.cover
            && self.uppers == other.uppers
            && self.lower == other.lower
    }
}
impl Eq for Certificate {}

#[derive(Clone, Debug, Default)]
pub struct Analysis {
    pub by_root: FxMap<ConceptName, Vec<Arc<Verified>>>,
    pub by_exclusion: FxMap<(Role, ConceptName), Vec<Arc<Verified>>>,
    pub budget_miss: bool,
}
pub(super) fn derive(source: Arc<Ontology>, limits: Limits) -> Analysis {
    let mut result = Analysis::default();
    let Ok(candidates) = extract::propose(source.clone(), limits) else {
        result.budget_miss = true;
        return result;
    };
    for candidate in candidates {
        match verify(&source, candidate, limits) {
            Ok(verified) => {
                let verified = Arc::new(verified);
                let c = verified.certificate();
                result
                    .by_root
                    .entry(c.class)
                    .or_default()
                    .push(verified.clone());
                result
                    .by_exclusion
                    .entry((c.role, c.filler))
                    .or_default()
                    .push(verified);
            }
            Err(Rejected::Budget) => result.budget_miss = true,
            Err(_) => {} // A proposal is never authority for a result.
        }
    }
    result
}
