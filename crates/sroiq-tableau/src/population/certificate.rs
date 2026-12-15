//! Proposed evidence is untrusted. Only the source verifier mints a lemma.
use sroiq_syntax::{AxiomId, ConceptName, Ontology, Role};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    Forward,
    Reverse,
}

/// A source implication, optionally restricted to an intersection conjunct.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Implication {
    pub axiom: AxiomId,
    pub direction: Direction,
    pub conjuncts: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Requirement {
    pub from: ConceptName,
    pub to: ConceptName,
    pub role: Option<Role>,
    pub implication: Implication,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Injectivity {
    pub characteristic: AxiomId,
    /// At most one explicitly replayed inverse-property axiom.
    pub inverse: Option<AxiomId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Injection {
    pub requirement: Requirement,
    /// Inclusion needs no role characteristic; total relations do.
    pub injectivity: Option<Injectivity>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Bound {
    pub class: ConceptName,
    pub upper: u64,
    pub implication: Implication,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DisjointUnion {
    pub axiom: AxiomId,
    pub whole: ConceptName,
    pub members: Vec<ConceptName>,
    /// One axiom per pair, in lexicographic pair-index order.
    pub disjointness: Vec<AxiomId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cancellation {
    pub union: DisjointUnion,
    pub finite_bound: Bound,
    /// Injection from the union to the bounded class proves finiteness.
    pub finite_path: Vec<Injection>,
    /// Injection from the finite union to one of its own members.
    pub cancellation_path: Vec<Injection>,
    pub empty_member: ConceptName,
}

#[derive(Clone, Debug)]
pub struct Certificate {
    /// Exact immutable axiom/interner identity, never just a hash.
    pub source: Arc<Ontology>,
    pub cancellation: Cancellation,
    /// If Y is empty and X requires a Y, X is empty too.
    pub propagation: Vec<Requirement>,
    pub claim: ConceptName,
}

impl PartialEq for Certificate {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.source, &other.source)
            && self.cancellation == other.cancellation
            && self.propagation == other.propagation
            && self.claim == other.claim
    }
}
impl Eq for Certificate {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedEmpty {
    pub(super) certificate: Certificate,
    pub(super) support: Vec<AxiomId>,
}

impl VerifiedEmpty {
    pub fn class(&self) -> ConceptName {
        self.certificate.claim
    }

    pub fn support(&self) -> &[AxiomId] {
        &self.support
    }

    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }
}
