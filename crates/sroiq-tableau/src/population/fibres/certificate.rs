use sroiq_syntax::{AxiomId, Concept, Ontology, Role};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EqualityReason {
    Source(AxiomId),
    /// An intersection/union containing exactly one expression equals it.
    UnaryBoolean,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityStep {
    pub reason: EqualityReason,
    pub from: Concept,
    pub to: Concept,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityPath {
    pub from: Concept,
    pub to: Concept,
    pub steps: Vec<EqualityStep>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoleEquality {
    pub from: Role,
    pub to: Role,
    pub inverse_axiom: Option<AxiomId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DegreeSource {
    SubClass,
    Equivalent { subject: usize, restriction: usize },
    Assertion,
}

/// Every member of subject has exactly count role-neighbors in filler.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Degree {
    pub axiom: AxiomId,
    pub source: DegreeSource,
    pub subject: Concept,
    pub minimum_path: Vec<usize>,
    pub maximum_path: Vec<usize>,
    pub role: Role,
    pub filler: Concept,
    pub count: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Functionality {
    pub axiom: AxiomId,
    pub role_equality: RoleEquality,
}

#[derive(Clone, Debug)]
pub struct Certificate {
    pub source: Arc<Ontology>,
    pub point_degree: Degree,
    pub point_is_singleton: EqualityPath,
    /// From exists(r,D) to exists(q,G). Supplies totality AND edge cover.
    pub partition: EqualityPath,
    pub fibre_filler_is_singleton: EqualityPath,
    pub fibre_role: RoleEquality,
    pub group_degree: Degree,
    pub group_equality: EqualityPath,
    pub group_role: RoleEquality,
    pub functionality: Functionality,
    pub dividend: u64,
    pub divisor: u64,
    pub remainder: u64,
}

impl PartialEq for Certificate {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.source, &other.source)
            && self.point_degree == other.point_degree
            && self.point_is_singleton == other.point_is_singleton
            && self.partition == other.partition
            && self.fibre_filler_is_singleton == other.fibre_filler_is_singleton
            && self.fibre_role == other.fibre_role
            && self.group_degree == other.group_degree
            && self.group_equality == other.group_equality
            && self.group_role == other.group_role
            && self.functionality == other.functionality
            && (self.dividend, self.divisor, self.remainder)
                == (other.dividend, other.divisor, other.remainder)
    }
}
impl Eq for Certificate {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Verified {
    pub(super) certificate: Certificate,
    pub(super) support: Vec<AxiomId>,
}

impl Verified {
    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }
    pub fn support(&self) -> &[AxiomId] {
        &self.support
    }
}
