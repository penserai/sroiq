//! Axioms over an OWL 2 / SROIQ ontology.
//!
//! Three "boxes" by tradition:
//!
//! - **TBox** — terminological axioms relating concepts (`SubClassOf`,
//!   `EquivalentClasses`, `DisjointClasses`).
//! - **RBox** — role hierarchy and characteristics (`SubObjectPropertyOf`,
//!   `Transitive`, `Functional`, etc).
//! - **ABox** — assertions about named individuals (`ClassAssertion`,
//!   `ObjectPropertyAssertion`, identity claims).
//!
//! The variants here mirror OWL 2 functional syntax names so the loader's
//! horned-owl translation is mechanical. Sugar that simplifies cleanly
//! (e.g., `ObjectExactCardinality`) is desugared at the [`crate::concept`]
//! level instead.

use crate::Atom;
use crate::concept::Concept;
use crate::datatype::{DataRange, Literal};
use crate::name::{DataPropertyName, IndividualName};
use crate::role::Role;
use std::fmt;

/// Maximum variables in the supported DL-safe rule fragment.
pub const MAX_DL_SAFE_RULE_VARS: usize = 8;

/// Stable index of an axiom within an [`Ontology`](crate::ontology::Ontology).
/// Used to attribute proofs back to their source axiom.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct AxiomId(u32);

impl AxiomId {
    /// Wrap a raw axiom index. Normally minted by [`crate::ontology::Ontology::add_axiom`]
    /// and obtained by iterating an ontology; exposed publicly so downstream
    /// crates (the clausifier, the reasoner) can attribute synthetic clauses
    /// back to their source axiom.
    #[inline]
    pub const fn from_raw(id: u32) -> Self {
        Self(id)
    }

    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Debug for AxiomId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AxiomId({})", self.0)
    }
}

/// LHS of a role inclusion axiom: a single role or a chain `R₁ ∘ ... ∘ Rₙ`.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum SubRoleExpression {
    Role(Role),
    /// Role chain. Length ≥ 2 by convention; single-element chains should be
    /// represented as [`SubRoleExpression::Role`].
    Chain(Vec<Role>),
}

/// Positive, range-restricted DL-safe rule over named individuals.
///
/// The currently supported interoperability fragment admits positive named
/// class and object-property atoms only. Every head variable must occur in the
/// body, and `num_vars` is the dense variable count used by the join engine.
/// The clausifier adds an internal named-individual guard for every variable,
/// so these rules never range over anonymous tableau witnesses.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub struct DlSafeRule {
    pub body: Vec<Atom>,
    pub head: Vec<Atom>,
    pub num_vars: u8,
}

/// SROIQ / OWL 2 DL axiom.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum Axiom {
    // --- TBox -------------------------------------------------------------
    /// `C ⊑ D`.
    SubClassOf(Concept, Concept),
    /// `C₁ ≡ C₂ ≡ ... ≡ Cₙ`. Length ≥ 2.
    EquivalentClasses(Vec<Concept>),
    /// All concepts in the list are pairwise disjoint.
    DisjointClasses(Vec<Concept>),

    // --- RBox -------------------------------------------------------------
    /// `R ⊑ S` or `R₁ ∘ ... ∘ Rₙ ⊑ S` (role inclusion / RIA).
    SubObjectPropertyOf(SubRoleExpression, Role),
    EquivalentObjectProperties(Vec<Role>),
    DisjointObjectProperties(Vec<Role>),
    InverseObjectProperties(Role, Role),
    ObjectPropertyDomain(Role, Concept),
    ObjectPropertyRange(Role, Concept),
    FunctionalObjectProperty(Role),
    InverseFunctionalObjectProperty(Role),
    ReflexiveObjectProperty(Role),
    IrreflexiveObjectProperty(Role),
    SymmetricObjectProperty(Role),
    AsymmetricObjectProperty(Role),
    TransitiveObjectProperty(Role),

    // --- ABox -------------------------------------------------------------
    ClassAssertion(Concept, IndividualName),
    ObjectPropertyAssertion(Role, IndividualName, IndividualName),
    NegativeObjectPropertyAssertion(Role, IndividualName, IndividualName),
    SameIndividual(Vec<IndividualName>),
    DifferentIndividuals(Vec<IndividualName>),

    // --- Datatypes (Phase 10 integration) ---------------------------------
    DataPropertyAssertion(DataPropertyName, IndividualName, Literal),
    NegativeDataPropertyAssertion(DataPropertyName, IndividualName, Literal),
    DataPropertyDomain(DataPropertyName, Concept),
    DataPropertyRange(DataPropertyName, DataRange),
    FunctionalDataProperty(DataPropertyName),
    SubDataPropertyOf(DataPropertyName, DataPropertyName),
    EquivalentDataProperties(Vec<DataPropertyName>),
    DisjointDataProperties(Vec<DataPropertyName>),
    /// Datatype definition: `datatypeName ≡ datarange`.
    DatatypeDefinition(crate::datatype::Datatype, DataRange),
    /// `HasKey(C, OPE₁ ... OPEₘ, DPE₁ ... DPEₙ)` — uniqueness
    /// constraint: any two named individuals in `C` that agree on
    /// every listed object-property and data-property expression
    /// are equal. Enforced both at tableau init (the absorption
    /// pre-pass scans the explicit ABox) and reactively during
    /// reasoning. Three reactive hooks cover the inferred case:
    ///
    /// - `inject_has_key_on_concept` fires when class membership
    ///   lands on a named individual.
    /// - `inject_has_key_on_edge` fires when a key OPE edge lands
    ///   between named individuals (including edges materialised
    ///   by chunk-18 sub-property propagation, chunk-17 inverse-role
    ///   partner, or chunk-19 chain super-role).
    /// - `inject_has_key_on_data` fires when a key DPE assertion
    ///   lands on a named individual.
    ///
    /// All three re-check key conditions against the live
    /// GroundIndex. Coverage is sound and complete modulo class-
    /// equivalence reasoning we don't perform (`A ≡ ∃R.C` would
    /// require the named instance to also be inferred via the
    /// equivalence — beyond the named-individual scope here).
    HasKey(
        Concept,
        Vec<crate::role::Role>,
        Vec<crate::name::DataPropertyName>,
    ),

    // --- Rule extension --------------------------------------------------
    /// Positive DL-safe rule. This is an explicitly scoped extension beyond
    /// OWL 2 DL, not part of the SROIQ axiom language itself.
    DlSafeRule(DlSafeRule),
}

impl Axiom {
    /// Short tag string for diagnostics.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::SubClassOf(..) => "SubClassOf",
            Self::EquivalentClasses(..) => "EquivalentClasses",
            Self::DisjointClasses(..) => "DisjointClasses",
            Self::SubObjectPropertyOf(..) => "SubObjectPropertyOf",
            Self::EquivalentObjectProperties(..) => "EquivalentObjectProperties",
            Self::DisjointObjectProperties(..) => "DisjointObjectProperties",
            Self::InverseObjectProperties(..) => "InverseObjectProperties",
            Self::ObjectPropertyDomain(..) => "ObjectPropertyDomain",
            Self::ObjectPropertyRange(..) => "ObjectPropertyRange",
            Self::FunctionalObjectProperty(..) => "FunctionalObjectProperty",
            Self::InverseFunctionalObjectProperty(..) => "InverseFunctionalObjectProperty",
            Self::ReflexiveObjectProperty(..) => "ReflexiveObjectProperty",
            Self::IrreflexiveObjectProperty(..) => "IrreflexiveObjectProperty",
            Self::SymmetricObjectProperty(..) => "SymmetricObjectProperty",
            Self::AsymmetricObjectProperty(..) => "AsymmetricObjectProperty",
            Self::TransitiveObjectProperty(..) => "TransitiveObjectProperty",
            Self::ClassAssertion(..) => "ClassAssertion",
            Self::ObjectPropertyAssertion(..) => "ObjectPropertyAssertion",
            Self::NegativeObjectPropertyAssertion(..) => "NegativeObjectPropertyAssertion",
            Self::SameIndividual(..) => "SameIndividual",
            Self::DifferentIndividuals(..) => "DifferentIndividuals",

            Self::DataPropertyAssertion(..) => "DataPropertyAssertion",
            Self::NegativeDataPropertyAssertion(..) => "NegativeDataPropertyAssertion",
            Self::DataPropertyDomain(..) => "DataPropertyDomain",
            Self::DataPropertyRange(..) => "DataPropertyRange",
            Self::FunctionalDataProperty(..) => "FunctionalDataProperty",
            Self::SubDataPropertyOf(..) => "SubDataPropertyOf",
            Self::EquivalentDataProperties(..) => "EquivalentDataProperties",
            Self::DisjointDataProperties(..) => "DisjointDataProperties",
            Self::DatatypeDefinition(..) => "DatatypeDefinition",
            Self::HasKey(..) => "HasKey",
            Self::DlSafeRule(..) => "DLSafeRule",
        }
    }

    pub fn is_tbox(&self) -> bool {
        matches!(
            self,
            Self::SubClassOf(..)
                | Self::EquivalentClasses(..)
                | Self::DisjointClasses(..)
                | Self::DatatypeDefinition(..)
        )
    }

    pub fn is_rbox(&self) -> bool {
        matches!(
            self,
            Self::SubObjectPropertyOf(..)
                | Self::EquivalentObjectProperties(..)
                | Self::DisjointObjectProperties(..)
                | Self::InverseObjectProperties(..)
                | Self::ObjectPropertyDomain(..)
                | Self::ObjectPropertyRange(..)
                | Self::FunctionalObjectProperty(..)
                | Self::InverseFunctionalObjectProperty(..)
                | Self::ReflexiveObjectProperty(..)
                | Self::IrreflexiveObjectProperty(..)
                | Self::SymmetricObjectProperty(..)
                | Self::AsymmetricObjectProperty(..)
                | Self::TransitiveObjectProperty(..)
                | Self::SubDataPropertyOf(..)
                | Self::EquivalentDataProperties(..)
                | Self::DisjointDataProperties(..)
                | Self::DataPropertyDomain(..)
                | Self::DataPropertyRange(..)
                | Self::FunctionalDataProperty(..)
        )
    }

    pub fn is_abox(&self) -> bool {
        matches!(
            self,
            Self::ClassAssertion(..)
                | Self::ObjectPropertyAssertion(..)
                | Self::NegativeObjectPropertyAssertion(..)
                | Self::SameIndividual(..)
                | Self::DifferentIndividuals(..)
                | Self::DataPropertyAssertion(..)
                | Self::NegativeDataPropertyAssertion(..)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::{ConceptName, RoleName};

    #[test]
    fn box_classification_partitions_axioms() {
        let c0 = Concept::named(ConceptName::from_raw(0));
        let c1 = Concept::named(ConceptName::from_raw(1));
        let r0 = Role::Atomic(RoleName::from_raw(0));
        let i0 = IndividualName::from_raw(0);
        let i1 = IndividualName::from_raw(1);

        let tbox = Axiom::SubClassOf(c0.clone(), c1.clone());
        let rbox = Axiom::TransitiveObjectProperty(r0);
        let abox = Axiom::ObjectPropertyAssertion(r0, i0, i1);

        assert!(tbox.is_tbox() && !tbox.is_rbox() && !tbox.is_abox());
        assert!(!rbox.is_tbox() && rbox.is_rbox() && !rbox.is_abox());
        assert!(!abox.is_tbox() && !abox.is_rbox() && abox.is_abox());
    }

    #[test]
    fn axiom_kind_matches_variant_name() {
        let r0 = Role::Atomic(RoleName::from_raw(0));
        assert_eq!(
            Axiom::TransitiveObjectProperty(r0).kind(),
            "TransitiveObjectProperty"
        );
        assert_eq!(
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r0), r0).kind(),
            "SubObjectPropertyOf"
        );
    }

    #[test]
    fn axiom_id_round_trip() {
        let id = AxiomId::from_raw(42);
        assert_eq!(id.as_u32(), 42);
        assert_eq!(format!("{id:?}"), "AxiomId(42)");
    }
}
