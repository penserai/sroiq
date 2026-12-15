//! Localized ABox connected-component incremental realization.
//!
//! ## Soundness Theorem
//!
//! Let `O = T ∪ R ∪ A` be a consistent OWL 2 DL ontology with:
//! - no nominals (`Concept::Nominal`),
//! - no universal / top object or data properties (`Role::Top`,
//!   `owl:topObjectProperty`, `owl:topDataProperty`),
//! - no `Axiom::HasKey` (which can merge named individuals across disconnected
//!   ABox components via shared data values), and
//! - no `Axiom::DlSafeRule` (which may join disconnected variables).
//!
//! Partition the ABox into `A = A_affected ⊔ A_rest` such that the individual
//! sets `Ind(A_affected)` and `Ind(A_rest)` are disjoint (i.e. `A_affected` is
//! a union of connected components of the undirected ABox individual graph of
//! `A_old ∪ A_new`). Because every remaining SROIQ(D) TBox/RBox constructor is
//! preserved under disjoint union of models `I_1 ⊔ I_2`:
//!
//! 1. `O` is consistent iff `T ∪ R ∪ A_affected` is consistent (given that
//!    `T ∪ R ∪ A_rest` is already consistent as a subset of consistent `O_old`).
//! 2. For every `a ∈ Ind(A_affected)` and named class `C`,
//!    `O ⊨ C(a) ⇔ T ∪ R ∪ A_affected ⊨ C(a)`.
//! 3. For every `b ∈ Ind(A_rest)` and named class `C`,
//!    `O ⊨ C(b) ⇔ O_old ⊨ C(b)`.
//!
//! Consequently, an ABox delta `Δ` touching a localized connected component
//! `K_Δ` can be realized on a compact local ontology containing only `T ∪ R`
//! and the `|K_Δ|` individuals, in time independent of the total ABox size.

use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;

use sroiq_syntax::{
    Axiom, Concept, ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, Interner,
    Ontology, Role, RoleName, SubRoleExpression,
};

use super::{Realization, RealizationDelta};

const TOP_OBJECT_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const TOP_DATA_PROPERTY_IRI: &str = "http://www.w3.org/2002/07/owl#topDataProperty";

/// Maximum affected component size allowed to use the localized fast path when
/// the component spans more than half the live individuals.
const LOCALIZED_MIN_LARGE_ABOX: usize = 16;
/// Maximum outgoing boundary cone size for intra-component directed-cone
/// incremental realization.
const MAX_DIRECTED_CONE_BOUNDARY: usize = 64;

fn concept_allows_directed_cone(c: &Concept) -> bool {
    // Positive Horn existential-conjunction fragment (no Bottom, Not, Or,
    // Nominal, Forall, AtMost, Role::Inverse, Role::Top, or Data restrictions).
    // Every concept in this fragment is monotone and preserved under the
    // `Dom ⊕ Nat` top-extension construction proved in Lean 4 (Theorem 2).
    match c {
        Concept::Top | Concept::Named(_) => true,
        Concept::And(parts) => parts.iter().all(concept_allows_directed_cone),
        Concept::Exists(Role::Atomic(_), filler)
        | Concept::AtLeast(_, Role::Atomic(_), filler) => concept_allows_directed_cone(filler),
        Concept::HasSelf(Role::Atomic(_)) => true,
        Concept::Bottom
        | Concept::Nominal(_)
        | Concept::Not(_)
        | Concept::Or(_)
        | Concept::Exists(..)
        | Concept::AtLeast(..)
        | Concept::HasSelf(..)
        | Concept::Forall(..)
        | Concept::AtMost(..)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

fn is_positive_atomic_abox_axiom(axiom: &Axiom) -> bool {
    matches!(
        axiom,
        Axiom::ClassAssertion(Concept::Named(_), _)
            | Axiom::ObjectPropertyAssertion(Role::Atomic(_), _, _)
            | Axiom::DataPropertyAssertion(..)
    )
}

fn collect_concept_roles(c: &Concept, out: &mut FxSet<RoleName>) {
    match c {
        Concept::Not(inner) => collect_concept_roles(inner, out),
        Concept::And(parts) | Concept::Or(parts) => {
            for p in parts {
                collect_concept_roles(p, out);
            }
        }
        Concept::Exists(r, filler)
        | Concept::Forall(r, filler)
        | Concept::AtLeast(_, r, filler)
        | Concept::AtMost(_, r, filler) => {
            if let Some(rn) = r.name() {
                out.insert(rn);
            }
            collect_concept_roles(filler, out);
        }
        Concept::HasSelf(r) => {
            if let Some(rn) = r.name() {
                out.insert(rn);
            }
        }
        _ => {}
    }
}

/// Precomputed directed influence metadata for intra-component leaf-cone
/// incremental realization (Theorem 2).
#[derive(Clone, Debug, Default)]
struct DirectedConeMeta {
    eligible: bool,
    /// Roles that can propagate forward to their object (via an active
    /// inverse partner or complex range axiom).
    non_forward_inert: FxSet<RoleName>,
    /// Required named range classes per role (including inherited super-role
    /// ranges). A boundary edge `r(a, b)` is forward-inert iff `r` is not in
    /// `non_forward_inert` and `b` already has every class in `role_ranges[r]`
    /// (directly or via `super_closure`).
    role_ranges: FxMap<RoleName, Vec<ConceptName>>,
    /// Direct + transitive named superclass closure from `SubClassOf` /
    /// `EquivalentClasses` axioms so `Realization`'s direct types can be
    /// checked against range classes in O(1).
    super_closure: FxMap<ConceptName, FxSet<ConceptName>>,
}

impl DirectedConeMeta {
    fn analyze(tbox_rbox: &[Axiom]) -> Self {
        let mut active_roles: FxSet<RoleName> = FxSet::default();
        let mut inverses: Vec<(RoleName, RoleName)> = Vec::new();
        let mut inverse_degree: FxMap<RoleName, usize> = FxMap::default();
        let mut rbox_participating_roles: FxSet<RoleName> = FxSet::default();
        let mut direct_sub_edges: Vec<(RoleName, RoleName)> = Vec::new();
        let mut chain_edges: Vec<(RoleName, RoleName)> = Vec::new();
        let mut sub_edges: Vec<(RoleName, RoleName)> = Vec::new();
        let mut non_forward_inert: FxSet<RoleName> = FxSet::default();
        let mut role_ranges: FxMap<RoleName, BTreeSet<ConceptName>> = FxMap::default();

        for ax in tbox_rbox {
            match ax {
                Axiom::SubClassOf(c, d) => {
                    if !concept_allows_directed_cone(c) || !concept_allows_directed_cone(d) {
                        return Self::default();
                    }
                    collect_concept_roles(c, &mut active_roles);
                    collect_concept_roles(d, &mut active_roles);
                }
                Axiom::EquivalentClasses(cs) => {
                    if !cs.iter().all(concept_allows_directed_cone) {
                        return Self::default();
                    }
                    for c in cs {
                        collect_concept_roles(c, &mut active_roles);
                    }
                }
                Axiom::SubObjectPropertyOf(lhs, rhs) => {
                    let Role::Atomic(sup) = *rhs else {
                        return Self::default();
                    };
                    match lhs {
                        SubRoleExpression::Role(Role::Atomic(sub)) => {
                            rbox_participating_roles.insert(*sub);
                            direct_sub_edges.push((*sub, sup));
                            sub_edges.push((*sub, sup));
                        }
                        SubRoleExpression::Chain(rs) => {
                            for r in rs {
                                let Role::Atomic(sub) = *r else {
                                    return Self::default();
                                };
                                rbox_participating_roles.insert(sub);
                                chain_edges.push((sub, sup));
                                sub_edges.push((sub, sup));
                            }
                        }
                        _ => return Self::default(),
                    }
                }
                Axiom::EquivalentObjectProperties(rs) => {
                    for w in rs.windows(2) {
                        let (Role::Atomic(a), Role::Atomic(b)) = (w[0], w[1]) else {
                            return Self::default();
                        };
                        rbox_participating_roles.insert(a);
                        rbox_participating_roles.insert(b);
                        direct_sub_edges.push((a, b));
                        direct_sub_edges.push((b, a));
                        sub_edges.push((a, b));
                        sub_edges.push((b, a));
                    }
                }
                Axiom::InverseObjectProperties(r1, r2) => {
                    let (Role::Atomic(a), Role::Atomic(b)) = (*r1, *r2) else {
                        return Self::default();
                    };
                    if a == b {
                        // Self-inverse = symmetric role!
                        return Self::default();
                    }
                    inverses.push((a, b));
                    inverses.push((b, a));
                    *inverse_degree.entry(a).or_default() += 1;
                    *inverse_degree.entry(b).or_default() += 1;
                }
                Axiom::ObjectPropertyDomain(Role::Atomic(rn), c) => {
                    if !concept_allows_directed_cone(c) {
                        return Self::default();
                    }
                    active_roles.insert(*rn);
                    collect_concept_roles(c, &mut active_roles);
                }
                Axiom::ObjectPropertyRange(Role::Atomic(rn), Concept::Named(d)) => {
                    active_roles.insert(*rn);
                    role_ranges.entry(*rn).or_default().insert(*d);
                }
                Axiom::TransitiveObjectProperty(Role::Atomic(rn)) => {
                    rbox_participating_roles.insert(*rn);
                }
                Axiom::ReflexiveObjectProperty(Role::Atomic(_)) => {}
                Axiom::SubDataPropertyOf(..)
                | Axiom::EquivalentDataProperties(_)
                | Axiom::DatatypeDefinition(..) => {}
                Axiom::DisjointClasses(_)
                | Axiom::ObjectPropertyDomain(..)
                | Axiom::ObjectPropertyRange(..)
                | Axiom::TransitiveObjectProperty(_)
                | Axiom::ReflexiveObjectProperty(_)
                | Axiom::FunctionalObjectProperty(_)
                | Axiom::InverseFunctionalObjectProperty(_)
                | Axiom::SymmetricObjectProperty(_)
                | Axiom::AsymmetricObjectProperty(_)
                | Axiom::IrreflexiveObjectProperty(_)
                | Axiom::DisjointObjectProperties(_)
                | Axiom::DataPropertyDomain(..)
                | Axiom::DataPropertyRange(..)
                | Axiom::FunctionalDataProperty(_)
                | Axiom::DisjointDataProperties(_)
                | Axiom::HasKey(..)
                | Axiom::DlSafeRule(_) => return Self::default(),
                _ => {}
            }
        }

        // Propagate `active_roles` downward along all `sub_edges` (direct sub-roles
        // and chain constituents) so if a super-role or chain head is active, every
        // sub-role/constituent that can derive it is also active.
        loop {
            let mut changed = false;
            for &(sub, sup) in &sub_edges {
                if active_roles.contains(&sup) && active_roles.insert(sub) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Propagate `role_ranges` downward along direct (non-chain) sub-role edges.
        loop {
            let mut changed = false;
            for &(sub, sup) in &direct_sub_edges {
                if let Some(sup_ranges) = role_ranges.get(&sup).cloned() {
                    let entry = role_ranges.entry(sub).or_default();
                    for d in sup_ranges {
                        if entry.insert(d) {
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Any role `r` whose inverse partner `inv` is active in the TBox/RBox,
        // participates as an LHS/transitive role in the RBox, or has >1 declared
        // inverse (preventing double-inverse conjugation) is marked `non_forward_inert`.
        for &(r, inv) in &inverses {
            if active_roles.contains(&inv)
                || rbox_participating_roles.contains(&inv)
                || inverse_degree.get(&inv).copied().unwrap_or(0) > 1
            {
                non_forward_inert.insert(r);
            }
        }

        // Any role participating in a role chain whose head carries a range axiom
        // (direct or inherited) could force a range assertion on a deeper node
        // inside `A_rest`, so mark it `non_forward_inert`.
        for &(sub, sup) in &chain_edges {
            if role_ranges.get(&sup).is_some_and(|rs| !rs.is_empty()) {
                non_forward_inert.insert(sub);
            }
        }

        // Propagate `non_forward_inert` downward along all `sub_edges`.
        loop {
            let mut changed = false;
            for &(sub, sup) in &sub_edges {
                if non_forward_inert.contains(&sup) && non_forward_inert.insert(sub) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Compute transitive named superclass closure from TBox axioms so
        // direct types in `Realization` can verify range satisfaction.
        let mut super_edges: Vec<(ConceptName, ConceptName)> = Vec::new();
        for ax in tbox_rbox {
            match ax {
                Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)) => {
                    super_edges.push((*a, *b));
                }
                Axiom::EquivalentClasses(cs) => {
                    for w in cs.windows(2) {
                        if let (Concept::Named(a), Concept::Named(b)) = (&w[0], &w[1]) {
                            super_edges.push((*a, *b));
                            super_edges.push((*b, *a));
                        }
                    }
                }
                _ => {}
            }
        }
        let mut super_closure: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        for &(a, b) in &super_edges {
            super_closure.entry(a).or_default().insert(b);
        }
        loop {
            let mut changed = false;
            let keys: Vec<ConceptName> = super_closure.keys().copied().collect();
            for k in keys {
                let current: Vec<ConceptName> = super_closure[&k].iter().copied().collect();
                let mut to_add = Vec::new();
                for sup in current {
                    if let Some(nexts) = super_closure.get(&sup) {
                        for &n in nexts {
                            if !super_closure[&k].contains(&n) {
                                to_add.push(n);
                            }
                        }
                    }
                }
                if !to_add.is_empty() {
                    let entry = super_closure.entry(k).or_default();
                    for n in to_add {
                        if entry.insert(n) {
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        Self {
            eligible: true,
            non_forward_inert,
            role_ranges: role_ranges
                .into_iter()
                .map(|(k, v)| (k, v.into_iter().collect()))
                .collect(),
            super_closure,
        }
    }
}

fn is_top_role(role: Role, interner: &Interner) -> bool {
    match role {
        Role::Top => true,
        Role::Atomic(r) | Role::Inverse(r) => {
            interner.resolve_role(r) == Some(TOP_OBJECT_PROPERTY_IRI)
        }
    }
}

fn is_top_data_property(dp: DataPropertyName, interner: &Interner) -> bool {
    interner.resolve_data_property(dp) == Some(TOP_DATA_PROPERTY_IRI)
}

/// True iff `concept` contains no nominals and no universal/top properties.
pub(super) fn is_component_isolated_concept(concept: &Concept, interner: &Interner) -> bool {
    match concept {
        Concept::Top | Concept::Bottom | Concept::Named(_) => true,
        Concept::Nominal(_) => false,
        Concept::Not(inner) => is_component_isolated_concept(inner, interner),
        Concept::And(cs) | Concept::Or(cs) => cs
            .iter()
            .all(|c| is_component_isolated_concept(c, interner)),
        Concept::Exists(r, c)
        | Concept::Forall(r, c)
        | Concept::AtLeast(_, r, c)
        | Concept::AtMost(_, r, c) => {
            !is_top_role(*r, interner) && is_component_isolated_concept(c, interner)
        }
        Concept::HasSelf(r) => !is_top_role(*r, interner),
        Concept::DataSomeValuesFrom(dp, _)
        | Concept::DataAllValuesFrom(dp, _)
        | Concept::DataHasValue(dp, _)
        | Concept::DataMinCardinality(_, dp, _)
        | Concept::DataMaxCardinality(_, dp, _) => !is_top_data_property(*dp, interner),
    }
}

/// True iff `axiom` preserves disjoint-union model isolation across ABox
/// connected components.
pub(super) fn is_component_isolated_axiom(axiom: &Axiom, interner: &Interner) -> bool {
    match axiom {
        Axiom::SubClassOf(c, d) => {
            is_component_isolated_concept(c, interner)
                && is_component_isolated_concept(d, interner)
        }
        Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => cs
            .iter()
            .all(|c| is_component_isolated_concept(c, interner)),
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            let lhs_ok = match lhs {
                SubRoleExpression::Role(r) => !is_top_role(*r, interner),
                SubRoleExpression::Chain(rs) => rs.iter().all(|r| !is_top_role(*r, interner)),
            };
            lhs_ok && !is_top_role(*rhs, interner)
        }
        Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
            rs.iter().all(|r| !is_top_role(*r, interner))
        }
        Axiom::InverseObjectProperties(r1, r2) => {
            !is_top_role(*r1, interner) && !is_top_role(*r2, interner)
        }
        Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
            !is_top_role(*r, interner) && is_component_isolated_concept(c, interner)
        }
        Axiom::FunctionalObjectProperty(r)
        | Axiom::InverseFunctionalObjectProperty(r)
        | Axiom::ReflexiveObjectProperty(r)
        | Axiom::IrreflexiveObjectProperty(r)
        | Axiom::SymmetricObjectProperty(r)
        | Axiom::AsymmetricObjectProperty(r)
        | Axiom::TransitiveObjectProperty(r) => !is_top_role(*r, interner),
        Axiom::ClassAssertion(c, _) => is_component_isolated_concept(c, interner),
        Axiom::ObjectPropertyAssertion(r, _, _)
        | Axiom::NegativeObjectPropertyAssertion(r, _, _) => !is_top_role(*r, interner),
        Axiom::SameIndividual(_) | Axiom::DifferentIndividuals(_) => true,
        Axiom::DataPropertyAssertion(dp, _, _)
        | Axiom::NegativeDataPropertyAssertion(dp, _, _) => !is_top_data_property(*dp, interner),
        Axiom::DataPropertyDomain(dp, c) => {
            !is_top_data_property(*dp, interner) && is_component_isolated_concept(c, interner)
        }
        Axiom::DataPropertyRange(dp, _) | Axiom::FunctionalDataProperty(dp) => {
            !is_top_data_property(*dp, interner)
        }
        Axiom::SubDataPropertyOf(dp1, dp2) => {
            !is_top_data_property(*dp1, interner) && !is_top_data_property(*dp2, interner)
        }
        Axiom::EquivalentDataProperties(dps) | Axiom::DisjointDataProperties(dps) => {
            dps.iter().all(|dp| !is_top_data_property(*dp, interner))
        }
        Axiom::DatatypeDefinition(_, _) => true,
        // HasKey can equate named individuals across disconnected ABox
        // components via shared literal values; DlSafeRule can join
        // disconnected variables. Conservatively disqualify both.
        Axiom::HasKey(..) | Axiom::DlSafeRule(_) => false,
    }
}

/// True iff every axiom in `ontology` satisfies component-isolation soundness.
pub(super) fn is_component_isolated_ontology(ontology: &Ontology) -> bool {
    let interner = ontology.interner();
    ontology
        .axioms_slice()
        .iter()
        .all(|ax| is_component_isolated_axiom(ax, interner))
}

/// True iff `axiom` is an ABox assertion (as opposed to TBox / RBox).
#[inline]
pub(super) fn is_abox_axiom(axiom: &Axiom) -> bool {
    matches!(
        axiom,
        Axiom::ClassAssertion(..)
            | Axiom::ObjectPropertyAssertion(..)
            | Axiom::NegativeObjectPropertyAssertion(..)
            | Axiom::SameIndividual(_)
            | Axiom::DifferentIndividuals(_)
            | Axiom::DataPropertyAssertion(..)
            | Axiom::NegativeDataPropertyAssertion(..)
    )
}

/// Push all individuals directly referenced by an ABox assertion into `out`.
pub(super) fn collect_abox_individuals(axiom: &Axiom, out: &mut Vec<IndividualName>) {
    match axiom {
        Axiom::ClassAssertion(_, a)
        | Axiom::DataPropertyAssertion(_, a, _)
        | Axiom::NegativeDataPropertyAssertion(_, a, _) => out.push(*a),
        Axiom::ObjectPropertyAssertion(_, a, b)
        | Axiom::NegativeObjectPropertyAssertion(_, a, b) => {
            out.push(*a);
            out.push(*b);
        }
        Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
            out.extend_from_slice(inds);
        }
        _ => {}
    }
}

/// Remap individual IDs inside an ABox assertion using `map`.
fn remap_abox_axiom(axiom: &Axiom, map: &FxMap<IndividualName, IndividualName>) -> Axiom {
    match axiom {
        Axiom::ClassAssertion(c, a) => Axiom::ClassAssertion(c.clone(), map[a]),
        Axiom::ObjectPropertyAssertion(r, a, b) => {
            Axiom::ObjectPropertyAssertion(*r, map[a], map[b])
        }
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
            Axiom::NegativeObjectPropertyAssertion(*r, map[a], map[b])
        }
        Axiom::SameIndividual(inds) => {
            Axiom::SameIndividual(inds.iter().map(|i| map[i]).collect())
        }
        Axiom::DifferentIndividuals(inds) => {
            Axiom::DifferentIndividuals(inds.iter().map(|i| map[i]).collect())
        }
        Axiom::DataPropertyAssertion(dp, a, lit) => {
            Axiom::DataPropertyAssertion(*dp, map[a], lit.clone())
        }
        Axiom::NegativeDataPropertyAssertion(dp, a, lit) => {
            Axiom::NegativeDataPropertyAssertion(*dp, map[a], lit.clone())
        }
        other => other.clone(),
    }
}

/// Extracted local ABox component ready for compact realization.
pub(super) struct LocalComponentProblem {
    /// Compact local ontology containing `T ∪ R ∪ A_affected` with only the
    /// `|K_Δ|` affected individuals interned.
    pub local_ontology: Ontology,
    /// Mapping from `local_ind.as_u32() as usize` back to global `IndividualName`.
    pub local_to_global: Vec<IndividualName>,
    /// All global individuals in the affected component `K_Δ`.
    pub affected_individuals: Vec<IndividualName>,
}

/// Persistent per-session ABox adjacency & realized-type index enabling
/// `O(|K_Δ|)` localized component extraction and `O(|K_Δ| log N)` realization
/// baseline updates.
#[derive(Clone, Debug)]
pub(super) struct AboxComponentIndex {
    /// Immutable TBox + RBox axioms shared across all localized deltas.
    tbox_rbox_axioms: Arc<Vec<Axiom>>,
    /// Live ABox axiom arena (`None` = deleted slot).
    slots: Vec<Option<Axiom>>,
    /// Reusable freed slot indices.
    free_slots: Vec<usize>,
    /// Multiset map from live ABox axiom to its active slot indices.
    axiom_slots: FxMap<Axiom, Vec<usize>>,
    /// Adjacency list: individual -> active slot indices mentioning it.
    ind_slots: FxMap<IndividualName, Vec<usize>>,
    /// Per-individual realized named classes from the current baseline.
    ind_types: FxMap<IndividualName, Vec<ConceptName>>,
    /// Per-individual directly asserted named classes with multiplicities,
    /// allowing `O(1)` verification that a boundary target `b ∈ A_rest`
    /// satisfies required range classes independently of `L` (both on add and delete).
    ind_asserted_classes: FxMap<IndividualName, FxMap<ConceptName, usize>>,
    /// Count of live ABox slots that are NOT positive atomic assertions
    /// (`ClassAssertion(Named)`, `ObjectPropertyAssertion(Atomic)`, or
    /// `DataPropertyAssertion`). Tier 2 requires `non_positive_abox_slots == 0`.
    non_positive_abox_slots: usize,
    /// Multiset counts of ABox axioms in `base_compiled.source_ontology`,
    /// cached once so remove-tombstone bounding runs in `O(|delta|)`.
    base_abox_counts: Arc<FxMap<Axiom, usize>>,
    /// Directed influence-cone metadata for intra-component leaf updates.
    directed_cone: Arc<DirectedConeMeta>,
}

impl AboxComponentIndex {
    /// Build the index once from `base_ontology`, the current live ontology
    /// (`base + overlay`), and its current baseline realization.
    pub(super) fn build(
        base_ontology: &Ontology,
        live_ontology: &Ontology,
        baseline: &Realization,
    ) -> Self {
        let mut base_abox_counts: FxMap<Axiom, usize> = FxMap::default();
        for ax in base_ontology.axioms_slice() {
            if is_abox_axiom(ax) {
                *base_abox_counts.entry(ax.clone()).or_default() += 1;
            }
        }
        let mut tbox_rbox = Vec::new();
        let mut slots = Vec::new();
        let mut axiom_slots: FxMap<Axiom, Vec<usize>> = FxMap::default();
        let mut ind_slots: FxMap<IndividualName, Vec<usize>> = FxMap::default();
        let mut ind_asserted_classes: FxMap<IndividualName, FxMap<ConceptName, usize>> =
            FxMap::default();
        let mut non_positive_abox_slots = 0usize;
        let mut tmp_inds = Vec::new();

        for ax in live_ontology.axioms_slice() {
            if is_abox_axiom(ax) {
                if !is_positive_atomic_abox_axiom(ax) {
                    non_positive_abox_slots += 1;
                }
                if let Axiom::ClassAssertion(Concept::Named(cls), ind) = ax {
                    *ind_asserted_classes
                        .entry(*ind)
                        .or_default()
                        .entry(*cls)
                        .or_default() += 1;
                }
                let slot_idx = slots.len();
                slots.push(Some(ax.clone()));
                axiom_slots.entry(ax.clone()).or_default().push(slot_idx);
                tmp_inds.clear();
                collect_abox_individuals(ax, &mut tmp_inds);
                for &ind in &tmp_inds {
                    ind_slots.entry(ind).or_default().push(slot_idx);
                }
            } else {
                tbox_rbox.push(ax.clone());
            }
        }

        let mut ind_types: FxMap<IndividualName, Vec<ConceptName>> = FxMap::default();
        for &(cls, ind) in &baseline.assertions {
            ind_types.entry(ind).or_default().push(cls);
        }

        let directed_cone = Arc::new(DirectedConeMeta::analyze(&tbox_rbox));

        Self {
            tbox_rbox_axioms: Arc::new(tbox_rbox),
            slots,
            free_slots: Vec::new(),
            axiom_slots,
            ind_slots,
            ind_types,
            ind_asserted_classes,
            non_positive_abox_slots,
            base_abox_counts: Arc::new(base_abox_counts),
            directed_cone,
        }
    }

    pub(super) fn base_multiplicity(&self, ax: &Axiom) -> usize {
        self.base_abox_counts.get(ax).copied().unwrap_or(0)
    }

    fn insert_axiom(&mut self, ax: Axiom) {
        if !is_positive_atomic_abox_axiom(&ax) {
            self.non_positive_abox_slots += 1;
        }
        if let Axiom::ClassAssertion(Concept::Named(cls), ind) = &ax {
            *self
                .ind_asserted_classes
                .entry(*ind)
                .or_default()
                .entry(*cls)
                .or_default() += 1;
        }
        let slot_idx = if let Some(free) = self.free_slots.pop() {
            self.slots[free] = Some(ax.clone());
            free
        } else {
            let idx = self.slots.len();
            self.slots.push(Some(ax.clone()));
            idx
        };
        let mut tmp_inds = Vec::new();
        collect_abox_individuals(&ax, &mut tmp_inds);
        self.axiom_slots.entry(ax).or_default().push(slot_idx);
        for ind in tmp_inds {
            self.ind_slots.entry(ind).or_default().push(slot_idx);
        }
    }

    fn remove_one_axiom(&mut self, ax: &Axiom) {
        let Some(slot_list) = self.axiom_slots.get_mut(ax) else {
            return;
        };
        let Some(slot_idx) = slot_list.pop() else {
            return;
        };
        if slot_list.is_empty() {
            self.axiom_slots.swap_remove(ax);
        }
        if let Some(removed) = self.slots[slot_idx].take() {
            if !is_positive_atomic_abox_axiom(&removed) {
                self.non_positive_abox_slots = self.non_positive_abox_slots.saturating_sub(1);
            }
            if let Axiom::ClassAssertion(Concept::Named(cls), ind) = &removed {
                if let Some(cls_map) = self.ind_asserted_classes.get_mut(ind) {
                    if let Some(cnt) = cls_map.get_mut(cls) {
                        *cnt = cnt.saturating_sub(1);
                        if *cnt == 0 {
                            cls_map.swap_remove(cls);
                        }
                    }
                    if cls_map.is_empty() {
                        self.ind_asserted_classes.swap_remove(ind);
                    }
                }
            }
            let mut tmp_inds = Vec::new();
            collect_abox_individuals(&removed, &mut tmp_inds);
            for ind in tmp_inds {
                if let Some(list) = self.ind_slots.get_mut(&ind) {
                    if let Some(pos) = list.iter().position(|&s| s == slot_idx) {
                        list.swap_remove(pos);
                    }
                    if list.is_empty() {
                        self.ind_slots.swap_remove(&ind);
                    }
                }
            }
            self.free_slots.push(slot_idx);
        }
    }

    /// Read-only extraction of the affected connected component `K_Δ` in
    /// `A_old ∪ A_new` and construction of the compact local ontology
    /// `T ∪ R ∪ A_affected_new`.
    ///
    /// Performs **zero mutations** on `self` so cancellation, inconsistency, or
    /// fallback leaves the index 100% intact. Returns `None` if the affected
    /// component is too large (≥50% of a non-trivial ABox) or touches an
    /// anonymous individual.
    pub(super) fn extract_local_component(
        &self,
        delta_adds: &[Axiom],
        delta_removes: &[Axiom],
        interner: &Interner,
    ) -> Option<LocalComponentProblem> {
        let mut seed_inds: FxSet<IndividualName> = FxSet::default();
        let mut tmp_inds = Vec::new();
        // Build temporary adjacency for `delta_adds` only (`O(|delta_adds|)`).
        let mut add_adj: FxMap<IndividualName, Vec<usize>> = FxMap::default();
        for (add_idx, ax) in delta_adds.iter().enumerate() {
            tmp_inds.clear();
            collect_abox_individuals(ax, &mut tmp_inds);
            for &ind in &tmp_inds {
                if !interner.is_named_individual(ind) {
                    return None;
                }
                seed_inds.insert(ind);
                add_adj.entry(ind).or_default().push(add_idx);
            }
        }
        for ax in delta_removes {
            tmp_inds.clear();
            collect_abox_individuals(ax, &mut tmp_inds);
            for &ind in &tmp_inds {
                if !interner.is_named_individual(ind) {
                    return None;
                }
                seed_inds.insert(ind);
            }
        }

        let total_live_inds = self.ind_slots.len().max(1);
        let max_component = if total_live_inds >= LOCALIZED_MIN_LARGE_ABOX {
            (total_live_inds / 2).max(16)
        } else {
            total_live_inds
        };

        let mut visited_inds: FxSet<IndividualName> = FxSet::default();
        let mut visited_slots: FxSet<usize> = FxSet::default();
        let mut visited_adds: FxSet<usize> = FxSet::default();
        let mut queue: VecDeque<IndividualName> = VecDeque::new();

        for &ind in &seed_inds {
            if visited_inds.insert(ind) {
                queue.push_back(ind);
            }
        }

        while let Some(ind) = queue.pop_front() {
            if visited_inds.len() > max_component {
                return self.extract_directed_cone(delta_adds, delta_removes, interner);
            }
            if let Some(slots) = self.ind_slots.get(&ind) {
                for &slot_idx in slots {
                    if !visited_slots.insert(slot_idx) {
                        continue;
                    }
                    if let Some(ax) = &self.slots[slot_idx] {
                        tmp_inds.clear();
                        collect_abox_individuals(ax, &mut tmp_inds);
                        for &other in &tmp_inds {
                            if !interner.is_named_individual(other) {
                                return None;
                            }
                            if visited_inds.insert(other) {
                                queue.push_back(other);
                            }
                        }
                    }
                }
            }
            if let Some(add_indices) = add_adj.get(&ind) {
                for &add_idx in add_indices {
                    if !visited_adds.insert(add_idx) {
                        continue;
                    }
                    tmp_inds.clear();
                    collect_abox_individuals(&delta_adds[add_idx], &mut tmp_inds);
                    for &other in &tmp_inds {
                        if !interner.is_named_individual(other) {
                            return None;
                        }
                        if visited_inds.insert(other) {
                            queue.push_back(other);
                        }
                    }
                }
            }
        }

        let mut affected_individuals: Vec<IndividualName> = visited_inds.iter().copied().collect();
        affected_individuals.sort_unstable();

        // Collect all surviving live ABox axioms inside `K_Δ`:
        // `(visited_slots \ delta_removes) ∪ delta_adds_in_K_Δ` (multiset).
        let mut remove_budget: FxMap<&Axiom, usize> = FxMap::default();
        for ax in delta_removes {
            *remove_budget.entry(ax).or_default() += 1;
        }
        let mut sorted_slots: Vec<usize> = visited_slots.into_iter().collect();
        sorted_slots.sort_unstable();

        // Build compact local ontology with ONLY the `|K_Δ|` affected
        // individuals interned.
        let mut local_interner = interner.clone_without_individuals();
        let mut global_to_local: FxMap<IndividualName, IndividualName> =
            FxMap::with_capacity_and_hasher(affected_individuals.len(), Default::default());
        let mut local_to_global: Vec<IndividualName> =
            Vec::with_capacity(affected_individuals.len());

        for &global_ind in &affected_individuals {
            let iri = interner.resolve_individual(global_ind)?;
            let local_ind = local_interner.intern_individual(iri);
            debug_assert_eq!(local_ind.as_u32() as usize, local_to_global.len());
            global_to_local.insert(global_ind, local_ind);
            local_to_global.push(global_ind);
        }

        let mut local_ontology = Ontology::with_interner(local_interner);
        for ax in self.tbox_rbox_axioms.iter() {
            local_ontology.add_axiom(ax.clone());
        }
        for slot_idx in sorted_slots {
            if let Some(ax) = &self.slots[slot_idx] {
                if let Some(budget) = remove_budget.get_mut(ax) {
                    if *budget > 0 {
                        *budget -= 1;
                        continue;
                    }
                }
                local_ontology.add_axiom(remap_abox_axiom(ax, &global_to_local));
            }
        }
        for ax in delta_adds {
            local_ontology.add_axiom(remap_abox_axiom(ax, &global_to_local));
        }

        Some(LocalComponentProblem {
            local_ontology,
            local_to_global,
            affected_individuals,
        })
    }

    /// Intra-component directed influence-cone extraction (Theorem 2).
    ///
    /// When `delta_adds ∪ delta_removes` touches only leaf individuals `L`
    /// (having zero incoming role edges from `A_rest`) and every outgoing
    /// boundary edge `(a, r, b)` from `a ∈ L` to `b ∈ A_rest` uses a
    /// forward-inert role whose range axioms are already satisfied by `b` in
    /// the baseline, `A_rest`'s realized classes are provably invariant.
    /// We construct a compact local ontology containing `T ∪ R`, `L`'s live
    /// assertions, and the outgoing role cone of the boundary targets (with
    /// their frozen baseline types), and patch ONLY `L`.
    fn extract_directed_cone(
        &self,
        delta_adds: &[Axiom],
        delta_removes: &[Axiom],
        interner: &Interner,
    ) -> Option<LocalComponentProblem> {
        if !self.directed_cone.eligible || self.non_positive_abox_slots > 0 {
            return None;
        }
        let mut leaf_inds: FxSet<IndividualName> = FxSet::default();
        for ax in delta_adds.iter().chain(delta_removes.iter()) {
            match ax {
                Axiom::ClassAssertion(Concept::Named(_), a) => {
                    if !interner.is_named_individual(*a) {
                        return None;
                    }
                    leaf_inds.insert(*a);
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(_), a, b) => {
                    if !interner.is_named_individual(*a) || !interner.is_named_individual(*b) {
                        return None;
                    }
                    leaf_inds.insert(*a);
                }
                _ => return None,
            }
        }
        if leaf_inds.is_empty() {
            return None;
        }

        // Verify every `a ∈ leaf_inds` has ZERO incoming role edges from
        // outside `leaf_inds` in `A_old ∪ A_new`, and every outgoing boundary
        // edge `(a, r, b)` to `b ∉ leaf_inds` is strictly forward-inert.
        let mut boundary_targets: FxSet<IndividualName> = FxSet::default();
        let mut leaf_slots: FxSet<usize> = FxSet::default();

        // Range pre-satisfaction MUST be witnessed by a surviving asserted named
        // class on `b ∈ A_rest` (not merely `ind_types[b]`, which could have been
        // derived solely from a boundary edge being retracted in `delta_removes`).
        let check_boundary_edge = |r: RoleName, b: IndividualName| -> bool {
            if self.directed_cone.non_forward_inert.contains(&r) {
                return false;
            }
            if let Some(req_ranges) = self.directed_cone.role_ranges.get(&r) {
                let b_asserted = self.ind_asserted_classes.get(&b);
                for req in req_ranges {
                    let satisfied = b_asserted.is_some_and(|cls_map| {
                        cls_map.keys().any(|t| {
                            t == req
                                || self
                                    .directed_cone
                                    .super_closure
                                    .get(t)
                                    .is_some_and(|sups| sups.contains(req))
                        })
                    });
                    if !satisfied {
                        return false;
                    }
                }
            }
            true
        };

        for &a in &leaf_inds {
            if let Some(slots) = self.ind_slots.get(&a) {
                for &slot_idx in slots {
                    if let Some(ax) = &self.slots[slot_idx] {
                        match ax {
                            Axiom::ClassAssertion(Concept::Named(_), s)
                            | Axiom::DataPropertyAssertion(_, s, _)
                                if *s == a =>
                            {
                                leaf_slots.insert(slot_idx);
                            }
                            Axiom::ObjectPropertyAssertion(Role::Atomic(rn), s, o) => {
                                if *o == a && !leaf_inds.contains(s) {
                                    // Incoming edge from outside `leaf_inds`!
                                    return None;
                                }
                                if *s == a {
                                    leaf_slots.insert(slot_idx);
                                    if !leaf_inds.contains(o) {
                                        if !check_boundary_edge(*rn, *o) {
                                            return None;
                                        }
                                        boundary_targets.insert(*o);
                                    }
                                }
                            }
                            _ => return None,
                        }
                    }
                }
            }
        }

        for ax in delta_adds {
            if let Axiom::ObjectPropertyAssertion(Role::Atomic(rn), s, o) = ax {
                if !leaf_inds.contains(o) {
                    if !check_boundary_edge(*rn, *o) {
                        return None;
                    }
                    boundary_targets.insert(*o);
                }
                if !leaf_inds.contains(s) {
                    return None;
                }
            }
        }

        // Collect the outgoing role cone `Out(boundary_targets)` in `A_rest`
        // (following ONLY outgoing ObjectPropertyAssertions, capped at
        // MAX_DIRECTED_CONE_BOUNDARY) and record any incoming edges into the cone
        // so we verify none of them enter via a `non_forward_inert` role.
        let mut cone_inds: FxSet<IndividualName> = boundary_targets.clone();
        let mut cone_queue: VecDeque<IndividualName> = boundary_targets.iter().copied().collect();
        let mut cone_edges: Vec<Axiom> = Vec::new();
        let mut seen_cone_slots: FxSet<usize> = FxSet::default();
        let mut incoming_to_cone: Vec<(IndividualName, RoleName)> = Vec::new();

        while let Some(u) = cone_queue.pop_front() {
            if cone_inds.len() > MAX_DIRECTED_CONE_BOUNDARY {
                return None;
            }
            if let Some(slots) = self.ind_slots.get(&u) {
                for &slot_idx in slots {
                    if let Some(ax) = &self.slots[slot_idx] {
                        match ax {
                            Axiom::ObjectPropertyAssertion(Role::Atomic(rn), s, o) => {
                                if *s == u
                                    && !leaf_inds.contains(o)
                                    && seen_cone_slots.insert(slot_idx)
                                {
                                    if !interner.is_named_individual(*o) {
                                        return None;
                                    }
                                    cone_edges.push(ax.clone());
                                    if cone_inds.insert(*o) {
                                        cone_queue.push_back(*o);
                                    }
                                }
                                if *o == u && !leaf_inds.contains(s) {
                                    incoming_to_cone.push((*s, *rn));
                                }
                            }
                            Axiom::ClassAssertion(Concept::Named(_), _)
                            | Axiom::DataPropertyAssertion(..) => {}
                            _ => return None,
                        }
                    }
                }
            }
        }

        // Every edge entering `Out(B)` from `A_rest \ Out(B)` must also be
        // non-inverse-active and non-chain-range-leaking so the `Dom ⊕ Nat`
        // top-extension preserves `O_cone` models inside `O_new`.
        for (src, rn) in incoming_to_cone {
            if !cone_inds.contains(&src)
                && !leaf_inds.contains(&src)
                && self.directed_cone.non_forward_inert.contains(&rn)
            {
                return None;
            }
        }

        // Build compact local ontology containing `leaf_inds ∪ cone_inds`.
        let mut affected_individuals: Vec<IndividualName> = leaf_inds.iter().copied().collect();
        affected_individuals.sort_unstable();

        let mut all_local_inds: Vec<IndividualName> = affected_individuals.clone();
        let mut sorted_cone: Vec<IndividualName> = cone_inds
            .into_iter()
            .filter(|i| !leaf_inds.contains(i))
            .collect();
        sorted_cone.sort_unstable();
        all_local_inds.extend_from_slice(&sorted_cone);

        let mut local_interner = interner.clone_without_individuals();
        let mut global_to_local: FxMap<IndividualName, IndividualName> =
            FxMap::with_capacity_and_hasher(all_local_inds.len(), Default::default());
        let mut local_to_global: Vec<IndividualName> = Vec::with_capacity(all_local_inds.len());

        for &global_ind in &all_local_inds {
            let iri = interner.resolve_individual(global_ind)?;
            let local_ind = local_interner.intern_individual(iri);
            global_to_local.insert(global_ind, local_ind);
            local_to_global.push(global_ind);
        }

        let mut local_ontology = Ontology::with_interner(local_interner);
        for ax in self.tbox_rbox_axioms.iter() {
            local_ontology.add_axiom(ax.clone());
        }

        // Add surviving live assertions on `leaf_inds`.
        let mut remove_budget: FxMap<&Axiom, usize> = FxMap::default();
        for ax in delta_removes {
            *remove_budget.entry(ax).or_default() += 1;
        }
        let mut sorted_leaf_slots: Vec<usize> = leaf_slots.into_iter().collect();
        sorted_leaf_slots.sort_unstable();
        for slot_idx in sorted_leaf_slots {
            if let Some(ax) = &self.slots[slot_idx] {
                if let Some(budget) = remove_budget.get_mut(ax) {
                    if *budget > 0 {
                        *budget -= 1;
                        continue;
                    }
                }
                local_ontology.add_axiom(remap_abox_axiom(ax, &global_to_local));
            }
        }
        for ax in delta_adds {
            local_ontology.add_axiom(remap_abox_axiom(ax, &global_to_local));
        }

        // Add frozen baseline types + outgoing edges for `cone_inds`.
        for &u in &sorted_cone {
            let local_u = global_to_local[&u];
            if let Some(types) = self.ind_types.get(&u) {
                for &cls in types {
                    local_ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(cls), local_u));
                }
            }
        }
        for ax in cone_edges {
            local_ontology.add_axiom(remap_abox_axiom(&ax, &global_to_local));
        }

        Some(LocalComponentProblem {
            local_ontology,
            local_to_global,
            affected_individuals,
        })
    }

    /// Commit `delta_adds` and `delta_removes` into the live index after local
    /// realization has succeeded.
    pub(super) fn commit_delta(&mut self, delta_adds: &[Axiom], delta_removes: &[Axiom]) {
        for ax in delta_adds {
            self.insert_axiom(ax.clone());
        }
        for ax in delta_removes {
            self.remove_one_axiom(ax);
        }
    }

    /// Patch `baseline` in-place for `affected_individuals` using
    /// `local_realization` (remapped via `local_to_global`) in
    /// `O(|K_Δ| * avg_types * log N)` and return the exact `RealizationDelta`.
    pub(super) fn patch_baseline(
        &mut self,
        baseline: &mut Realization,
        affected_individuals: &[IndividualName],
        local_to_global: &[IndividualName],
        local_realization: &Realization,
    ) -> RealizationDelta {
        let mut new_by_ind: FxMap<IndividualName, BTreeSet<ConceptName>> = FxMap::default();
        for &(cls, local_ind) in &local_realization.assertions {
            if let Some(&global_ind) = local_to_global.get(local_ind.as_u32() as usize) {
                new_by_ind.entry(global_ind).or_default().insert(cls);
            }
        }

        let mut delta = RealizationDelta::default();
        for &ind in affected_individuals {
            let old_classes = self.ind_types.swap_remove(&ind).unwrap_or_default();
            let old_set: FxSet<ConceptName> = old_classes.iter().copied().collect();
            let new_set = new_by_ind.swap_remove(&ind).unwrap_or_default();

            for &cls in &old_classes {
                if !new_set.contains(&cls) {
                    baseline.assertions.remove(&(cls, ind));
                    delta.removed.insert((cls, ind));
                }
            }
            for &cls in &new_set {
                if !old_set.contains(&cls) {
                    baseline.assertions.insert((cls, ind));
                    delta.added.insert((cls, ind));
                }
            }
            if !new_set.is_empty() {
                self.ind_types
                    .insert(ind, new_set.into_iter().collect());
            }
        }
        delta
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::precondition::AboxDelta;
    use crate::services::{ReasonerSession, realize};
    use sroiq_syntax::SubRoleExpression;

    fn build_two_cluster_ontology() -> Ontology {
        let mut ont = Ontology::new();
        let dept = ont.interner_mut().intern_concept("http://ex.org/Dept");
        let eng = ont.interner_mut().intern_concept("http://ex.org/Eng");
        let active = ont.interner_mut().intern_concept("http://ex.org/ActiveEng");
        let works_in = ont.interner_mut().intern_role("http://ex.org/worksIn");
        let reports_to = ont.interner_mut().intern_role("http://ex.org/reportsTo");

        ont.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(dept),
            Concept::named(eng),
        ]));
        ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(active),
            Concept::and([
                Concept::named(eng),
                Concept::exists(Role::Atomic(works_in), Concept::named(dept)),
            ]),
        ]));
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
            Role::Atomic(works_in),
        ));

        for k in 0..4 {
            let d = ont
                .interner_mut()
                .intern_individual(&format!("http://ex.org/d{k}"));
            let m = ont
                .interner_mut()
                .intern_individual(&format!("http://ex.org/m{k}"));
            let e = ont
                .interner_mut()
                .intern_individual(&format!("http://ex.org/e{k}"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(dept), d));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(works_in), m, d));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(eng), e));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), e, m));
        }
        ont
    }

    #[test]
    fn localized_add_remove_and_bridge_split_match_full_realize() {
        let ont = build_two_cluster_ontology();
        assert!(is_component_isolated_ontology(&ont));

        let eng = ont.interner().get_concept("http://ex.org/Eng").unwrap();
        let active = ont
            .interner()
            .get_concept("http://ex.org/ActiveEng")
            .unwrap();
        let reports_to = ont.interner().get_role("http://ex.org/reportsTo").unwrap();
        let m0 = ont.interner().get_individual("http://ex.org/m0").unwrap();
        let e0 = ont.interner().get_individual("http://ex.org/e0").unwrap();

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        // Add a new engineer reporting to m0 in cluster 0.
        let new_ind = session.intern_individuals(&["http://ex.org/e_new"])[0];
        let add_axioms = vec![
            Axiom::ClassAssertion(Concept::named(eng), new_ind),
            Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), new_ind, m0),
        ];
        let add_delta = session
            .apply_abox_delta(&AboxDelta {
                adds: add_axioms.clone(),
                removes: vec![],
            })
            .unwrap();
        assert!(add_delta.added.contains(&(active, new_ind)));

        // Verify incremental baseline matches a fresh full realize.
        let full_after_add = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full_after_add.assertions
        );

        // Remove the base bridge edge `reportsTo(e0, m0)` splitting cluster 0.
        let rm_bridge = Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), e0, m0);
        let split_delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![rm_bridge.clone()],
            })
            .unwrap();
        assert!(split_delta.removed.contains(&(active, e0)));
        assert!(!split_delta.removed.contains(&(active, new_ind)));

        let full_after_split = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full_after_split.assertions
        );

        // Restore bridge and remove `new_ind`.
        let _ = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![rm_bridge],
                removes: add_axioms,
            })
            .unwrap();
        let full_restored = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full_restored.assertions
        );
    }

    #[test]
    fn disqualifies_nominals_haskey_and_top_role() {
        let mut ont_nom = Ontology::new();
        let c = ont_nom.interner_mut().intern_concept("http://ex.org/C");
        let a = ont_nom.interner_mut().intern_individual("http://ex.org/a");
        ont_nom.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::nominal(a)));
        assert!(!is_component_isolated_ontology(&ont_nom));

        let mut ont_key = Ontology::new();
        let c = ont_key.interner_mut().intern_concept("http://ex.org/C");
        let p = ont_key
            .interner_mut()
            .intern_data_property("http://ex.org/id");
        ont_key.add_axiom(Axiom::HasKey(Concept::named(c), vec![], vec![p]));
        assert!(!is_component_isolated_ontology(&ont_key));

        let mut ont_top = Ontology::new();
        let c = ont_top.interner_mut().intern_concept("http://ex.org/C");
        ont_top.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Top, Concept::Top),
        ));
        assert!(!is_component_isolated_ontology(&ont_top));
    }

    #[test]
    fn local_inconsistency_falls_back_cleanly() {
        let ont = build_two_cluster_ontology();
        let dept = ont.interner().get_concept("http://ex.org/Dept").unwrap();
        let e0 = ont.interner().get_individual("http://ex.org/e0").unwrap();
        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        // Asserting `Dept(e0)` where `Eng(e0)` and `Disjoint(Dept, Eng)` makes
        // the ontology inconsistent; localized path must detect and fall back.
        let _ = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(dept), e0)],
                removes: vec![],
            })
            .unwrap();
        let full = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full.assertions
        );
    }

    #[test]
    fn directed_cone_handles_single_hub_leaf_updates_identically_to_full_realize() {
        // Single giant connected component: 40 individuals all linked to hub `univ0`.
        let mut ont = Ontology::new();
        let org = ont.interner_mut().intern_concept("http://hub.org/Org");
        let univ = ont.interner_mut().intern_concept("http://hub.org/Univ");
        let dept = ont.interner_mut().intern_concept("http://hub.org/Dept");
        let sub_org_cls = ont.interner_mut().intern_concept("http://hub.org/SubOrg");
        let sub_org = ont.interner_mut().intern_role("http://hub.org/subOrgOf");

        ont.add_axiom(Axiom::SubClassOf(Concept::named(univ), Concept::named(org)));
        ont.add_axiom(Axiom::SubClassOf(Concept::named(dept), Concept::named(org)));
        ont.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(sub_org),
            Concept::named(org),
        ));
        ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(sub_org)));
        ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(sub_org_cls),
            Concept::and([
                Concept::named(dept),
                Concept::exists(Role::Atomic(sub_org), Concept::named(univ)),
            ]),
        ]));

        let u0 = ont.interner_mut().intern_individual("http://hub.org/univ0");
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(univ), u0));
        for k in 0..40 {
            let d = ont
                .interner_mut()
                .intern_individual(&format!("http://hub.org/d{k}"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(dept), d));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(sub_org), d, u0));
        }

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        // Add a new leaf department linked to the single hub `u0` (undirected
        // BFS would span 100% of the graph; directed cone isolates just `{new_d, u0}`).
        let new_d = session.intern_individuals(&["http://hub.org/d_new"])[0];
        let adds = vec![
            Axiom::ClassAssertion(Concept::named(dept), new_d),
            Axiom::ObjectPropertyAssertion(Role::Atomic(sub_org), new_d, u0),
        ];
        let add_delta = session
            .apply_abox_delta(&AboxDelta {
                adds: adds.clone(),
                removes: vec![],
            })
            .unwrap();
        assert!(add_delta.added.contains(&(sub_org_cls, new_d)));

        let full_add = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full_add.assertions
        );

        let del_delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: adds,
            })
            .unwrap();
        assert!(del_delta.removed.contains(&(sub_org_cls, new_d)));
        let full_del = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full_del.assertions
        );
    }

    #[test]
    fn directed_cone_rejects_disjoint_or_backward_propagation() {
        // Adversarial counterexample #1: `B ⊑ C ⊔ D`, `Disjoint(A, ∃r.C)`.
        // Adding leaf `a : A, r(a, b)` forces `b : D` by contraposition even
        // though `r` has no inverse or range axiom. Tier 2 must NOT run here.
        let mut ont = Ontology::new();
        let a_cls = ont.interner_mut().intern_concept("http://adv.org/A");
        let b_cls = ont.interner_mut().intern_concept("http://adv.org/B");
        let c_cls = ont.interner_mut().intern_concept("http://adv.org/C");
        let d_cls = ont.interner_mut().intern_concept("http://adv.org/D");
        let r = ont.interner_mut().intern_role("http://adv.org/r");
        let filler = ont.interner_mut().intern_role("http://adv.org/link");

        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(b_cls),
            Concept::or([Concept::named(c_cls), Concept::named(d_cls)]),
        ));
        ont.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a_cls),
            Concept::exists(Role::Atomic(r), Concept::named(c_cls)),
        ]));

        let hub = ont.interner_mut().intern_individual("http://adv.org/hub");
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(b_cls), hub));
        for k in 0..24 {
            let n = ont
                .interner_mut()
                .intern_individual(&format!("http://adv.org/n{k}"));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(filler), n, hub));
        }

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        let leaf = session.intern_individuals(&["http://adv.org/leaf"])[0];
        let delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![
                    Axiom::ClassAssertion(Concept::named(a_cls), leaf),
                    Axiom::ObjectPropertyAssertion(Role::Atomic(r), leaf, hub),
                ],
                removes: vec![],
            })
            .unwrap();
        assert!(
            delta.added.contains(&(d_cls, hub)),
            "contrapositive backward propagation must derive D(hub)"
        );
        let full = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full.assertions
        );
    }

    #[test]
    fn directed_cone_rejects_sole_range_edge_deletion() {
        // Adversarial counterexample #2: `Range(r, D)`, `r(leaf, hub)` with NO
        // explicit `ClassAssertion(D, hub)`. Deleting `r(leaf, hub)` must
        // retract `D(hub)` instead of freezing `hub` as invariant.
        let mut ont = Ontology::new();
        let d_cls = ont.interner_mut().intern_concept("http://adv.org/D");
        let r = ont.interner_mut().intern_role("http://adv.org/r");
        let link = ont.interner_mut().intern_role("http://adv.org/link");

        ont.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(r),
            Concept::named(d_cls),
        ));

        let hub = ont.interner_mut().intern_individual("http://adv.org/hub");
        let leaf = ont.interner_mut().intern_individual("http://adv.org/leaf");
        let sole_edge = Axiom::ObjectPropertyAssertion(Role::Atomic(r), leaf, hub);
        ont.add_axiom(sole_edge.clone());
        for k in 0..24 {
            let n = ont
                .interner_mut()
                .intern_individual(&format!("http://adv.org/n{k}"));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(link), n, hub));
        }

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();
        assert!(
            session
                .incremental_realization
                .as_ref()
                .unwrap()
                .assertions
                .contains(&(d_cls, hub))
        );

        let delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![sole_edge],
            })
            .unwrap();
        assert!(
            delta.removed.contains(&(d_cls, hub)),
            "retracting the sole range-justifying boundary edge must retract D(hub)"
        );
        let full = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full.assertions
        );
    }

    #[test]
    fn directed_cone_rejects_chain_range_leakage() {
        // Adversarial counterexample #3: `r1 ∘ r2 ⊑ s`, `Range(s, D)`, `D(hub)`
        // asserted on `hub` (NOT on `c`), `r2(hub, c)`. Adding `r1(leaf, hub)`
        // derives `s(leaf, c)` and forces `D(c)` inside `A_rest`.
        let mut ont = Ontology::new();
        let d_cls = ont.interner_mut().intern_concept("http://adv.org/D");
        let r1 = ont.interner_mut().intern_role("http://adv.org/r1");
        let r2 = ont.interner_mut().intern_role("http://adv.org/r2");
        let s = ont.interner_mut().intern_role("http://adv.org/s");
        let link = ont.interner_mut().intern_role("http://adv.org/link");

        ont.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        ont.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(s),
            Concept::named(d_cls),
        ));

        let hub = ont.interner_mut().intern_individual("http://adv.org/hub");
        let c = ont.interner_mut().intern_individual("http://adv.org/c");
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(d_cls), hub));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r2), hub, c));
        for k in 0..24 {
            let n = ont
                .interner_mut()
                .intern_individual(&format!("http://adv.org/n{k}"));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(link), n, hub));
        }

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        let leaf = session.intern_individuals(&["http://adv.org/leaf"])[0];
        let delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![Axiom::ObjectPropertyAssertion(Role::Atomic(r1), leaf, hub)],
                removes: vec![],
            })
            .unwrap();
        assert!(
            delta.added.contains(&(d_cls, c)),
            "chain-head range axiom must propagate D(c) across A_rest"
        );
        let full = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full.assertions
        );
    }

    #[test]
    fn directed_cone_rejects_incoming_active_inverse_on_cone_target() {
        // Adversarial counterexample #4: `Inverse(hasMember, memberOf)`,
        // `∃r.(∃memberOf.Univ) ⊑ Special`. In `A_rest`, `hasMember(u0, hub)`
        // is an INCOMING edge on `hub` that implies `memberOf(hub, u0)`.
        // Adding `r(leaf, hub)` must derive `Special(leaf)`.
        let mut ont = Ontology::new();
        let univ = ont.interner_mut().intern_concept("http://adv.org/Univ");
        let special = ont.interner_mut().intern_concept("http://adv.org/Special");
        let r = ont.interner_mut().intern_role("http://adv.org/r");
        let has_member = ont.interner_mut().intern_role("http://adv.org/hasMember");
        let member_of = ont.interner_mut().intern_role("http://adv.org/memberOf");
        let link = ont.interner_mut().intern_role("http://adv.org/link");

        ont.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(has_member),
            Role::Atomic(member_of),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::exists(
                Role::Atomic(r),
                Concept::exists(Role::Atomic(member_of), Concept::named(univ)),
            ),
            Concept::named(special),
        ));

        let u0 = ont.interner_mut().intern_individual("http://adv.org/u0");
        let hub = ont.interner_mut().intern_individual("http://adv.org/hub");
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(univ), u0));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_member),
            u0,
            hub,
        ));
        for k in 0..24 {
            let n = ont
                .interner_mut()
                .intern_individual(&format!("http://adv.org/n{k}"));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(link), n, hub));
        }

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        let leaf = session.intern_individuals(&["http://adv.org/leaf"])[0];
        let delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![Axiom::ObjectPropertyAssertion(Role::Atomic(r), leaf, hub)],
                removes: vec![],
            })
            .unwrap();
        assert!(
            delta.added.contains(&(special, leaf)),
            "incoming inverse edge on cone target must derive Special(leaf)"
        );
        let full = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full.assertions
        );
    }

    #[test]
    fn directed_cone_rejects_inverse_conjugation_range_leakage() {
        // Adversarial counterexample #5 (uncovered during Lean 4 formalization!):
        // `Inverse(r0, r)`, `SubRole(r, r')`, `Inverse(r', s)`, `Range(s, D)`.
        // Semantically `r0 ≡ r⁻ ⊑ r'⁻ ≡ s`, so `r0(leaf, hub)` entails `D(hub)`.
        // Because `r` participates in `SubRole(r, r')`, `r0` is marked
        // `non_forward_inert` and Tier 2 declines cleanly.
        let mut ont = Ontology::new();
        let d_cls = ont.interner_mut().intern_concept("http://adv.org/D");
        let r0 = ont.interner_mut().intern_role("http://adv.org/r0");
        let r = ont.interner_mut().intern_role("http://adv.org/r");
        let rp = ont.interner_mut().intern_role("http://adv.org/rp");
        let s = ont.interner_mut().intern_role("http://adv.org/s");
        let link = ont.interner_mut().intern_role("http://adv.org/link");

        ont.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r0),
            Role::Atomic(r),
        ));
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Atomic(rp),
        ));
        ont.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(rp),
            Role::Atomic(s),
        ));
        ont.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(s),
            Concept::named(d_cls),
        ));

        let hub = ont.interner_mut().intern_individual("http://adv.org/hub");
        for k in 0..24 {
            let n = ont
                .interner_mut()
                .intern_individual(&format!("http://adv.org/n{k}"));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(link), n, hub));
        }

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        let _ = session.apply_abox_delta(&AboxDelta::default()).unwrap();

        let leaf = session.intern_individuals(&["http://adv.org/leaf"])[0];
        let delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![Axiom::ObjectPropertyAssertion(Role::Atomic(r0), leaf, hub)],
                removes: vec![],
            })
            .unwrap();
        assert!(
            delta.added.contains(&(d_cls, hub)),
            "inverse-conjugated range axiom must derive D(hub)"
        );
        let full = realize(&session.compiled().source_ontology).unwrap();
        assert_eq!(
            session.incremental_realization.as_ref().unwrap().assertions,
            full.assertions
        );
    }
}
