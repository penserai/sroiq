//! Commercial OWL API-style query services on [`ReasonerSession`].
//!
//! Covers:
//! - Class hierarchy navigation: [`ReasonerSession::unsatisfiable_classes`],
//!   [`ReasonerSession::equivalent_classes`], [`ReasonerSession::sub_classes`],
//!   [`ReasonerSession::super_classes`], [`ReasonerSession::disjoint_classes`],
//!   [`ReasonerSession::types_of`].
//! - Object-property (role) hierarchy navigation:
//!   [`ReasonerSession::equivalent_object_properties`],
//!   [`ReasonerSession::sub_object_properties`],
//!   [`ReasonerSession::super_object_properties`],
//!   [`ReasonerSession::inverse_object_properties`],
//!   [`ReasonerSession::disjoint_object_properties`].
//! - Data-property hierarchy navigation:
//!   [`ReasonerSession::equivalent_data_properties`],
//!   [`ReasonerSession::sub_data_properties`],
//!   [`ReasonerSession::super_data_properties`],
//!   [`ReasonerSession::disjoint_data_properties`].
//! - Individual equality, difference, and property values:
//!   [`ReasonerSession::is_same_individual`],
//!   [`ReasonerSession::same_individuals`],
//!   [`ReasonerSession::is_different_individual`],
//!   [`ReasonerSession::different_individuals`],
//!   [`ReasonerSession::is_related`],
//!   [`ReasonerSession::object_property_values`],
//!   [`ReasonerSession::is_data_related`],
//!   [`ReasonerSession::data_property_values`].
//! - Universal OWL API axiom entailment:
//!   [`ReasonerSession::is_entailed`],
//!   [`ReasonerSession::is_entailed_all`].

use std::collections::{BTreeSet, VecDeque};

use sroiq_syntax::{
    Axiom, Concept, ConceptName, DataPropertyName, DataRange, FxMap, FxSet, IndividualName,
    Literal, Role, RoleName, SubRoleExpression,
};

use super::{ReasonerSession, validate_query_concept, validate_query_individual};
use crate::reasoner::{Consistency, ReasonerError};

fn validate_query_role(
    interner: &sroiq_syntax::Interner,
    role: Role,
    context: &str,
) -> Result<(), ReasonerError> {
    if let Some(name) = role.name()
        && !interner.is_public_role(name)
    {
        return Err(ReasonerError::InvalidArgument(format!(
            "{context}: unknown or private role id {}",
            name.as_u32()
        )));
    }
    Ok(())
}

fn validate_query_data_property(
    interner: &sroiq_syntax::Interner,
    property: DataPropertyName,
    context: &str,
) -> Result<(), ReasonerError> {
    if (property.as_u32() as usize) >= interner.data_property_count() {
        return Err(ReasonerError::InvalidArgument(format!(
            "{context}: unknown data property id {}",
            property.as_u32()
        )));
    }
    Ok(())
}

/// Collect all distinct literals appearing in the ontology's data assertions
/// and `DataHasValue` / `DataOneOf` expressions.
fn collect_concept_literals(concept: &Concept, out: &mut Vec<Literal>) {
    match concept {
        Concept::DataHasValue(_, lit) => out.push(lit.clone()),
        Concept::DataSomeValuesFrom(_, dr)
        | Concept::DataAllValuesFrom(_, dr)
        | Concept::DataMinCardinality(_, _, dr)
        | Concept::DataMaxCardinality(_, _, dr) => collect_datarange_literals(dr, out),
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_concept_literals(inner, out),
        Concept::And(parts) | Concept::Or(parts) => {
            for p in parts {
                collect_concept_literals(p, out);
            }
        }
        Concept::Top | Concept::Bottom | Concept::Named(_) | Concept::Nominal(_) | Concept::HasSelf(_) => {}
    }
}

fn collect_datarange_literals(dr: &DataRange, out: &mut Vec<Literal>) {
    match dr {
        DataRange::OneOf(lits) => out.extend(lits.iter().cloned()),
        DataRange::Complement(inner) => collect_datarange_literals(inner, out),
        DataRange::Intersection(parts) | DataRange::Union(parts) => {
            for p in parts {
                collect_datarange_literals(p, out);
            }
        }
        DataRange::Datatype(_) | DataRange::Restriction { .. } => {}
    }
}

/// Build the transitive reduction (direct edges) of a strict DAG over `T`.
fn direct_neighbors<T: Copy + Ord + std::hash::Hash>(
    candidates: &BTreeSet<T>,
    strictly_between: impl Fn(T, T) -> bool,
) -> BTreeSet<T> {
    candidates
        .iter()
        .copied()
        .filter(|&cand| {
            !candidates
                .iter()
                .copied()
                .any(|other| other != cand && strictly_between(cand, other))
        })
        .collect()
}

impl ReasonerSession {
    fn public_concepts(&self) -> Vec<ConceptName> {
        let interner = self.compiled().source_ontology.interner();
        (0..interner.concept_count())
            .map(|raw| ConceptName::from_raw(raw as u32))
            .filter(|&c| interner.is_public_concept(c))
            .collect()
    }

    pub(super) fn public_named_individuals(&self) -> Vec<IndividualName> {
        let interner = self.compiled().source_ontology.interner();
        (0..interner.individual_count())
            .map(|raw| IndividualName::from_raw(raw as u32))
            .filter(|&ind| interner.is_named_individual(ind))
            .collect()
    }

    fn public_roles(&self) -> Vec<Role> {
        let interner = self.compiled().source_ontology.interner();
        let mut roles = Vec::with_capacity(interner.role_count() * 2);
        for raw in 0..interner.role_count() {
            let name = RoleName::from_raw(raw as u32);
            if interner.is_public_role(name) {
                roles.push(Role::Atomic(name));
                roles.push(Role::Inverse(name));
            }
        }
        roles
    }

    fn public_data_properties(&self) -> Vec<DataPropertyName> {
        let interner = self.compiled().source_ontology.interner();
        (0..interner.data_property_count())
            .map(|raw| DataPropertyName::from_raw(raw as u32))
            .collect()
    }

    // -----------------------------------------------------------------------
    // Class hierarchy queries
    // -----------------------------------------------------------------------

    /// Return all unsatisfiable public named classes in the ontology.
    ///
    /// On an inconsistent ontology, every public named class is unsatisfiable.
    pub fn unsatisfiable_classes(&self) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        match self.check_consistency() {
            Consistency::Inconsistent => Ok(self.public_concepts().into_iter().collect()),
            Consistency::Unknown => Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {
                let hierarchy = self.classify()?;
                Ok(hierarchy.unsatisfiable.into_iter().collect())
            }
        }
    }

    /// Return all public named classes entailed to be equivalent to `concept`.
    pub fn equivalent_classes(
        &self,
        concept: &Concept,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, concept, "equivalent_classes concept")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(self.public_concepts().into_iter().collect()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        if let Concept::Named(target) = concept {
            let hierarchy = self.classify()?;
            if hierarchy.unsatisfiable.contains(target) {
                return Ok(hierarchy.unsatisfiable.into_iter().collect());
            }
            for eq in &hierarchy.equivalence_classes {
                if eq.contains(target) {
                    return Ok(eq.iter().copied().collect());
                }
            }
            return Ok(BTreeSet::from([*target]));
        }
        if matches!(concept, Concept::Bottom) {
            return self.unsatisfiable_classes();
        }
        let mut out = BTreeSet::new();
        for c in self.public_concepts() {
            let named = Concept::Named(c);
            if self.is_subsumed_by(&named, concept)?.try_holds()?
                && self.is_subsumed_by(concept, &named)?.try_holds()?
            {
                out.insert(c);
            }
        }
        Ok(out)
    }

    /// Return strict public named subclasses of `concept`.
    ///
    /// - When `direct` is `true`, returns only the most-general strict
    ///   subclasses (immediate children in the class hierarchy).
    /// - When `direct` is `false`, returns all strict subclasses (including
    ///   unsatisfiable classes when `concept` is satisfiable).
    pub fn sub_classes(
        &self,
        concept: &Concept,
        direct: bool,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, concept, "sub_classes concept")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(BTreeSet::new()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        if matches!(concept, Concept::Bottom) {
            return Ok(BTreeSet::new());
        }
        if let Concept::Named(target) = concept {
            let hierarchy = self.classify()?;
            if hierarchy.unsatisfiable.contains(target) {
                return Ok(BTreeSet::new());
            }
            let eq_class: FxSet<ConceptName> = hierarchy
                .equivalence_classes
                .iter()
                .find(|eq| eq.contains(target))
                .map(|eq| eq.iter().copied().collect())
                .unwrap_or_else(|| FxSet::from_iter([*target]));
            let mut sub_edges: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
            for &(sub, sup) in &hierarchy.direct_subsumptions {
                sub_edges.entry(sup).or_default().push(sub);
            }
            let mut eq_map: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
            for eq in &hierarchy.equivalence_classes {
                for &c in eq {
                    eq_map.insert(c, eq.clone());
                }
            }
            if direct {
                let mut direct_subs = BTreeSet::new();
                for &member in &eq_class {
                    if let Some(children) = sub_edges.get(&member) {
                        for &child in children {
                            if !eq_class.contains(&child) {
                                if let Some(child_eq) = eq_map.get(&child) {
                                    direct_subs.extend(child_eq.iter().copied());
                                } else {
                                    direct_subs.insert(child);
                                }
                            }
                        }
                    }
                }
                return Ok(direct_subs);
            }
            let mut visited: FxSet<ConceptName> = eq_class.clone();
            let mut queue: VecDeque<ConceptName> = eq_class.iter().copied().collect();
            let mut all_subs = BTreeSet::new();
            while let Some(curr) = queue.pop_front() {
                if let Some(children) = sub_edges.get(&curr) {
                    for &child in children {
                        let members: Vec<ConceptName> = eq_map
                            .get(&child)
                            .cloned()
                            .unwrap_or_else(|| vec![child]);
                        for m in members {
                            if visited.insert(m) {
                                all_subs.insert(m);
                                queue.push_back(m);
                            }
                        }
                    }
                }
            }
            for &u in &hierarchy.unsatisfiable {
                all_subs.insert(u);
            }
            return Ok(all_subs);
        }

        // General complex concept expression
        let equiv = self.equivalent_classes(concept)?;
        let mut strict_subs = BTreeSet::new();
        for c in self.public_concepts() {
            if equiv.contains(&c) {
                continue;
            }
            if self.is_subsumed_by(&Concept::Named(c), concept)?.try_holds()? {
                strict_subs.insert(c);
            }
        }
        if !direct || strict_subs.len() <= 1 {
            return Ok(strict_subs);
        }
        let hierarchy = self.classify()?;
        let unsat: FxSet<ConceptName> = hierarchy.unsatisfiable.iter().copied().collect();
        let sat_subs: BTreeSet<ConceptName> = strict_subs
            .iter()
            .copied()
            .filter(|c| !unsat.contains(c))
            .collect();
        if sat_subs.is_empty() {
            return Ok(strict_subs);
        }
        let closed_supers = closed_super_map(&hierarchy);
        Ok(direct_neighbors(&sat_subs, |cand, other| {
            // `other` sits strictly above `cand` (closer to `concept`).
            closed_supers
                .get(&cand)
                .is_some_and(|s| s.contains(&other))
                && !closed_supers
                    .get(&other)
                    .is_some_and(|s| s.contains(&cand))
        }))
    }

    /// Return strict public named superclasses of `concept`.
    ///
    /// - When `direct` is `true`, returns only the most-specific strict
    ///   superclasses (immediate parents in the class hierarchy).
    /// - When `direct` is `false`, returns all strict superclasses.
    pub fn super_classes(
        &self,
        concept: &Concept,
        direct: bool,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, concept, "super_classes concept")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(BTreeSet::new()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        if matches!(concept, Concept::Top) {
            return Ok(BTreeSet::new());
        }
        if let Concept::Named(target) = concept {
            let hierarchy = self.classify()?;
            let eq_class: FxSet<ConceptName> = if hierarchy.unsatisfiable.contains(target) {
                hierarchy.unsatisfiable.iter().copied().collect()
            } else {
                hierarchy
                    .equivalence_classes
                    .iter()
                    .find(|eq| eq.contains(target))
                    .map(|eq| eq.iter().copied().collect())
                    .unwrap_or_else(|| FxSet::from_iter([*target]))
            };
            if hierarchy.unsatisfiable.contains(target) {
                let sat_classes: BTreeSet<ConceptName> = self
                    .public_concepts()
                    .into_iter()
                    .filter(|c| !eq_class.contains(c))
                    .collect();
                if !direct {
                    return Ok(sat_classes);
                }
                let closed_supers = closed_super_map(&hierarchy);
                return Ok(direct_neighbors(&sat_classes, |cand, other| {
                    // `other` is strictly below `cand` (closer to ⊥).
                    closed_supers
                        .get(&other)
                        .is_some_and(|s| s.contains(&cand))
                        && !closed_supers
                            .get(&cand)
                            .is_some_and(|s| s.contains(&other))
                }));
            }
            let mut sup_edges: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
            for &(sub, sup) in &hierarchy.direct_subsumptions {
                sup_edges.entry(sub).or_default().push(sup);
            }
            let mut eq_map: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
            for eq in &hierarchy.equivalence_classes {
                for &c in eq {
                    eq_map.insert(c, eq.clone());
                }
            }
            if direct {
                let mut direct_sups = BTreeSet::new();
                for &member in &eq_class {
                    if let Some(parents) = sup_edges.get(&member) {
                        for &parent in parents {
                            if !eq_class.contains(&parent) {
                                if let Some(parent_eq) = eq_map.get(&parent) {
                                    direct_sups.extend(parent_eq.iter().copied());
                                } else {
                                    direct_sups.insert(parent);
                                }
                            }
                        }
                    }
                }
                return Ok(direct_sups);
            }
            let mut visited: FxSet<ConceptName> = eq_class.clone();
            let mut queue: VecDeque<ConceptName> = eq_class.iter().copied().collect();
            let mut all_sups = BTreeSet::new();
            while let Some(curr) = queue.pop_front() {
                if let Some(parents) = sup_edges.get(&curr) {
                    for &parent in parents {
                        let members: Vec<ConceptName> = eq_map
                            .get(&parent)
                            .cloned()
                            .unwrap_or_else(|| vec![parent]);
                        for m in members {
                            if visited.insert(m) {
                                all_sups.insert(m);
                                queue.push_back(m);
                            }
                        }
                    }
                }
            }
            return Ok(all_sups);
        }

        // General complex concept expression
        let equiv = self.equivalent_classes(concept)?;
        let mut strict_sups = BTreeSet::new();
        for c in self.public_concepts() {
            if equiv.contains(&c) {
                continue;
            }
            if self.is_subsumed_by(concept, &Concept::Named(c))?.try_holds()? {
                strict_sups.insert(c);
            }
        }
        if !direct || strict_sups.len() <= 1 {
            return Ok(strict_sups);
        }
        let hierarchy = self.classify()?;
        let closed_supers = closed_super_map(&hierarchy);
        Ok(direct_neighbors(&strict_sups, |cand, other| {
            // `other` is strictly below `cand` (closer to `concept`).
            closed_supers
                .get(&other)
                .is_some_and(|s| s.contains(&cand))
                && !closed_supers
                    .get(&cand)
                    .is_some_and(|s| s.contains(&other))
        }))
    }

    /// Return all public named classes `A` entailed to be disjoint with
    /// `concept` (i.e. `O ⊨ A ⊓ concept ⊑ ⊥`).
    pub fn disjoint_classes(
        &self,
        concept: &Concept,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, concept, "disjoint_classes concept")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(self.public_concepts().into_iter().collect()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        if !self.is_satisfiable(concept)?.try_is_satisfiable()? {
            return Ok(self.public_concepts().into_iter().collect());
        }
        let mut out = BTreeSet::new();
        for c in self.public_concepts() {
            let conj = Concept::and(vec![Concept::Named(c), concept.clone()]);
            if !self.is_satisfiable(&conj)?.try_is_satisfiable()? {
                out.insert(c);
            }
        }
        Ok(out)
    }

    /// Return all public named types of `individual`.
    ///
    /// - When `direct` is `true`, returns only direct (most-specific) types.
    /// - When `direct` is `false`, returns all upward-entailed named types.
    pub fn types_of(
        &self,
        individual: IndividualName,
        direct: bool,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, individual, "types_of individual")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(self.public_concepts().into_iter().collect()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let realization = self.realize()?;
        let direct_types: BTreeSet<ConceptName> = realization
            .assertions
            .iter()
            .filter_map(|&(c, ind)| (ind == individual).then_some(c))
            .collect();
        if direct || direct_types.is_empty() {
            return Ok(direct_types);
        }
        let hierarchy = self.classify()?;
        let closed_supers = closed_super_map(&hierarchy);
        let mut all_types = direct_types.clone();
        for c in &direct_types {
            if let Some(supers) = closed_supers.get(c) {
                all_types.extend(supers.iter().copied());
            }
        }
        Ok(all_types)
    }

    // -----------------------------------------------------------------------
    // Object property (role) hierarchy queries
    // -----------------------------------------------------------------------

    fn role_subsumed_by(&self, sub: Role, sup: Role) -> bool {
        if sub == sup || sup == Role::Top {
            return true;
        }
        let rbox = &self.compiled().rbox;
        rbox.closure.is_super(sup, sub, &rbox.equivalence)
    }

    /// Return all public object-property expressions (atomic and inverse)
    /// equivalent to `role` in the compiled RBox (or all public roles if the
    /// ontology is inconsistent).
    pub fn equivalent_object_properties(
        &self,
        role: Role,
    ) -> Result<BTreeSet<Role>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_role(interner, role, "equivalent_object_properties role")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(self.public_roles().into_iter().collect()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let mut out = BTreeSet::new();
        for cand in self.public_roles() {
            if self.role_subsumed_by(cand, role) && self.role_subsumed_by(role, cand) {
                out.insert(cand);
            }
        }
        out.insert(role);
        Ok(out)
    }

    /// Return strict sub-properties of `role` from the public object-property
    /// expressions (`direct = true` for immediate children, `false` for all).
    pub fn sub_object_properties(
        &self,
        role: Role,
        direct: bool,
    ) -> Result<BTreeSet<Role>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_role(interner, role, "sub_object_properties role")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(BTreeSet::new()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let strict_subs: BTreeSet<Role> = self
            .public_roles()
            .into_iter()
            .filter(|&cand| self.role_subsumed_by(cand, role) && !self.role_subsumed_by(role, cand))
            .collect();
        if !direct || strict_subs.len() <= 1 {
            return Ok(strict_subs);
        }
        Ok(direct_neighbors(&strict_subs, |cand, other| {
            self.role_subsumed_by(cand, other) && !self.role_subsumed_by(other, cand)
        }))
    }

    /// Return strict super-properties of `role` from the public object-property
    /// expressions (`direct = true` for immediate parents, `false` for all).
    pub fn super_object_properties(
        &self,
        role: Role,
        direct: bool,
    ) -> Result<BTreeSet<Role>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_role(interner, role, "super_object_properties role")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(BTreeSet::new()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let strict_sups: BTreeSet<Role> = self
            .public_roles()
            .into_iter()
            .filter(|&cand| self.role_subsumed_by(role, cand) && !self.role_subsumed_by(cand, role))
            .collect();
        if !direct || strict_sups.len() <= 1 {
            return Ok(strict_sups);
        }
        Ok(direct_neighbors(&strict_sups, |cand, other| {
            self.role_subsumed_by(other, cand) && !self.role_subsumed_by(cand, other)
        }))
    }

    /// Return all public object-property expressions equivalent to `role⁻`.
    pub fn inverse_object_properties(&self, role: Role) -> Result<BTreeSet<Role>, ReasonerError> {
        self.equivalent_object_properties(role.invert())
    }

    fn are_object_properties_disjoint_structural(&self, r: Role, s: Role) -> bool {
        let pair_matches = |p: Role, q: Role| {
            (self.role_subsumed_by(r, p) && self.role_subsumed_by(s, q))
                || (self.role_subsumed_by(r, q) && self.role_subsumed_by(s, p))
                || (self.role_subsumed_by(r.invert(), p) && self.role_subsumed_by(s.invert(), q))
                || (self.role_subsumed_by(r.invert(), q) && self.role_subsumed_by(s.invert(), p))
        };
        for (_, axiom) in self.compiled().source_ontology.axioms() {
            match axiom {
                Axiom::DisjointObjectProperties(roles) => {
                    for i in 0..roles.len() {
                        for j in (i + 1)..roles.len() {
                            if pair_matches(roles[i], roles[j]) {
                                return true;
                            }
                        }
                    }
                }
                Axiom::AsymmetricObjectProperty(p) => {
                    if pair_matches(*p, p.invert()) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn are_object_properties_disjoint(&self, r: Role, s: Role) -> Result<bool, ReasonerError> {
        if self.are_object_properties_disjoint_structural(r, s) {
            return Ok(true);
        }
        if self
            .is_subsumed_by(&Concept::exists(r, Concept::Top), &Concept::Bottom)?
            .try_holds()?
            || self
                .is_subsumed_by(&Concept::exists(s, Concept::Top), &Concept::Bottom)?
                .try_holds()?
        {
            return Ok(true);
        }
        Ok(false)
    }

    /// Return all public object-property expressions entailed to be disjoint
    /// with `role`.
    pub fn disjoint_object_properties(&self, role: Role) -> Result<BTreeSet<Role>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_role(interner, role, "disjoint_object_properties role")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(self.public_roles().into_iter().collect()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let mut out = BTreeSet::new();
        for cand in self.public_roles() {
            if self.are_object_properties_disjoint(role, cand)? {
                out.insert(cand);
            }
        }
        Ok(out)
    }

    // -----------------------------------------------------------------------
    // Data property hierarchy queries
    // -----------------------------------------------------------------------

    fn data_property_supers_closed(&self, property: DataPropertyName) -> FxSet<DataPropertyName> {
        let absorption = &self.compiled().absorption;
        let mut seen = FxSet::default();
        let mut queue = VecDeque::new();
        seen.insert(property);
        queue.push_back(property);
        while let Some(curr) = queue.pop_front() {
            for sup in absorption.data_property_supers_of(curr) {
                if seen.insert(sup) {
                    queue.push_back(sup);
                }
            }
        }
        seen
    }

    fn data_property_subsumed_by(&self, sub: DataPropertyName, sup: DataPropertyName) -> bool {
        sub == sup || self.data_property_supers_closed(sub).contains(&sup)
    }

    fn are_data_properties_disjoint(&self, a: DataPropertyName, b: DataPropertyName) -> bool {
        let supers_a = self.data_property_supers_closed(a);
        let supers_b = self.data_property_supers_closed(b);
        self.compiled()
            .absorption
            .disjoint_data_pairs()
            .any(|(p, q)| {
                (supers_a.contains(&p) && supers_b.contains(&q))
                    || (supers_a.contains(&q) && supers_b.contains(&p))
            })
    }

    /// Return all data properties entailed to be equivalent to `property`
    /// (always includes `property`; returns all data properties on an
    /// inconsistent ontology).
    pub fn equivalent_data_properties(
        &self,
        property: DataPropertyName,
    ) -> Result<BTreeSet<DataPropertyName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_data_property(interner, property, "equivalent_data_properties property")?;
        match self.check_consistency() {
            Consistency::Inconsistent => {
                return Ok(self.public_data_properties().into_iter().collect());
            }
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let mut out = BTreeSet::new();
        for cand in self.public_data_properties() {
            if self.data_property_subsumed_by(cand, property)
                && self.data_property_subsumed_by(property, cand)
            {
                out.insert(cand);
            }
        }
        out.insert(property);
        Ok(out)
    }

    /// Return strict sub-properties of `property` (`direct = true` for
    /// immediate children, `false` for all strict sub-properties).
    pub fn sub_data_properties(
        &self,
        property: DataPropertyName,
        direct: bool,
    ) -> Result<BTreeSet<DataPropertyName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_data_property(interner, property, "sub_data_properties property")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(BTreeSet::new()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let strict_subs: BTreeSet<DataPropertyName> = self
            .public_data_properties()
            .into_iter()
            .filter(|&cand| {
                self.data_property_subsumed_by(cand, property)
                    && !self.data_property_subsumed_by(property, cand)
            })
            .collect();
        if !direct || strict_subs.len() <= 1 {
            return Ok(strict_subs);
        }
        Ok(direct_neighbors(&strict_subs, |cand, other| {
            self.data_property_subsumed_by(cand, other)
                && !self.data_property_subsumed_by(other, cand)
        }))
    }

    /// Return strict super-properties of `property` (`direct = true` for
    /// immediate parents, `false` for all strict super-properties).
    pub fn super_data_properties(
        &self,
        property: DataPropertyName,
        direct: bool,
    ) -> Result<BTreeSet<DataPropertyName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_data_property(interner, property, "super_data_properties property")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(BTreeSet::new()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let strict_sups: BTreeSet<DataPropertyName> = self
            .public_data_properties()
            .into_iter()
            .filter(|&cand| {
                self.data_property_subsumed_by(property, cand)
                    && !self.data_property_subsumed_by(cand, property)
            })
            .collect();
        if !direct || strict_sups.len() <= 1 {
            return Ok(strict_sups);
        }
        Ok(direct_neighbors(&strict_sups, |cand, other| {
            self.data_property_subsumed_by(other, cand)
                && !self.data_property_subsumed_by(cand, other)
        }))
    }

    /// Return all data properties entailed to be disjoint with `property`.
    pub fn disjoint_data_properties(
        &self,
        property: DataPropertyName,
    ) -> Result<BTreeSet<DataPropertyName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_data_property(interner, property, "disjoint_data_properties property")?;
        match self.check_consistency() {
            Consistency::Inconsistent => {
                return Ok(self.public_data_properties().into_iter().collect());
            }
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let mut out = BTreeSet::new();
        for cand in self.public_data_properties() {
            if self.are_data_properties_disjoint(property, cand) {
                out.insert(cand);
            }
        }
        Ok(out)
    }

    // -----------------------------------------------------------------------
    // Individual equality, difference, and object-property value queries
    // -----------------------------------------------------------------------

    /// Test whether `O ⊨ a ≈ b`.
    ///
    /// Exact SROIQ reduction: `a ≈ b` holds in every model iff `{b}(a)` holds.
    pub fn is_same_individual(
        &self,
        a: IndividualName,
        b: IndividualName,
    ) -> Result<bool, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, a, "is_same_individual a")?;
        validate_query_individual(interner, b, "is_same_individual b")?;
        if a == b {
            return Ok(true);
        }
        if let Some(rl) = self.rl_program_if_exact(None)? {
            return Ok(rl.is_inconsistent() || rl.are_same_individual(a, b));
        }
        self.is_instance_of(a, &Concept::nominal(b))
    }

    /// Return all named individuals `b` entailed to equal `individual`
    /// (`O ⊨ individual ≈ b`). Always includes `individual` itself.
    pub fn same_individuals(
        &self,
        individual: IndividualName,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, individual, "same_individuals individual")?;
        if let Some(rl) = self.rl_program_if_exact(None)? {
            if rl.is_inconsistent() {
                return Ok(self.public_named_individuals().into_iter().collect());
            }
            let rep = rl.canonical_individual(individual);
            let mut out: BTreeSet<IndividualName> = rl
                .equiv_named_members(rep)
                .into_iter()
                .filter(|&m| interner.is_named_individual(m))
                .collect();
            out.insert(individual);
            return Ok(out);
        }
        match self.check_consistency() {
            Consistency::Inconsistent => {
                return Ok(self.public_named_individuals().into_iter().collect());
            }
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let mut out = BTreeSet::from([individual]);
        for other in self.public_named_individuals() {
            if other != individual && self.is_same_individual(individual, other)? {
                out.insert(other);
            }
        }
        Ok(out)
    }

    /// Test whether `O ⊨ a ≠ b`.
    ///
    /// Exact SROIQ reduction: `a ≠ b` holds in every model iff `(¬{b})(a)` holds.
    pub fn is_different_individual(
        &self,
        a: IndividualName,
        b: IndividualName,
    ) -> Result<bool, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, a, "is_different_individual a")?;
        validate_query_individual(interner, b, "is_different_individual b")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(true),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        if a == b {
            return Ok(false);
        }
        self.is_instance_of(a, &Concept::not(Concept::nominal(b)))
    }

    /// Return all named individuals `b` entailed to be distinct from
    /// `individual` (`O ⊨ individual ≠ b`).
    pub fn different_individuals(
        &self,
        individual: IndividualName,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, individual, "different_individuals individual")?;
        match self.check_consistency() {
            Consistency::Inconsistent => {
                return Ok(self.public_named_individuals().into_iter().collect());
            }
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        let mut out = BTreeSet::new();
        for other in self.public_named_individuals() {
            if other != individual && self.is_different_individual(individual, other)? {
                out.insert(other);
            }
        }
        Ok(out)
    }

    /// Test whether `O ⊨ role(subject, object)`.
    ///
    /// Exact SROIQ reduction: `role(subject, object)` holds in every model iff
    /// `(∃role.{object})(subject)` holds. Accelerated by the session's
    /// RBox-DFA asserted closure and saturated base-model non-entailment filter.
    pub fn is_related(
        &self,
        subject: IndividualName,
        role: Role,
        object: IndividualName,
    ) -> Result<bool, ReasonerError> {
        self.fast_is_related(subject, role, object)
    }

    /// Return all named individuals `object` entailed to satisfy
    /// `O ⊨ role(subject, object)`.
    pub fn object_property_values(
        &self,
        subject: IndividualName,
        role: Role,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        self.fast_object_property_values(subject, role)
    }

    // -----------------------------------------------------------------------
    // Data property value queries
    // -----------------------------------------------------------------------

    /// Test whether `O ⊨ property(subject, value)`.
    ///
    /// Exact SROIQ reduction: `property(subject, value)` holds in every model
    /// iff `(∃property.{value})(subject)` holds.
    pub fn is_data_related(
        &self,
        subject: IndividualName,
        property: DataPropertyName,
        value: &Literal,
    ) -> Result<bool, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, subject, "is_data_related subject")?;
        validate_query_data_property(interner, property, "is_data_related property")?;
        self.is_instance_of(subject, &Concept::DataHasValue(property, value.clone()))
    }

    /// Return all known ontology literals `value` entailed to satisfy
    /// `O ⊨ property(subject, value)`, sorted deterministically.
    pub fn data_property_values(
        &self,
        subject: IndividualName,
        property: DataPropertyName,
    ) -> Result<Vec<Literal>, ReasonerError> {
        let mut batch = self.data_property_values_batch(&[subject], property, None)?;
        Ok(batch.swap_remove(&subject).unwrap_or_default())
    }

    /// Batch variant of [`ReasonerSession::data_property_values`] evaluating
    /// `O ⊨ property(subject, value)` across multiple `subjects` with a single
    /// source-ontology metadata scan and binary-splitting joint
    /// `NegativeDataPropertyAssertion` consistency refutations.
    pub fn data_property_values_batch(
        &self,
        subjects: &[IndividualName],
        property: DataPropertyName,
        token: Option<&crate::CancellationToken>,
    ) -> Result<FxMap<IndividualName, Vec<Literal>>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_data_property(interner, property, "data_property_values property")?;
        if subjects.is_empty() {
            return Ok(FxMap::default());
        }
        let mut unique_subjects: Vec<IndividualName> = Vec::with_capacity(subjects.len());
        let mut subject_set: FxSet<IndividualName> = FxSet::default();
        for &subject in subjects {
            validate_query_individual(interner, subject, "data_property_values subject")?;
            if subject_set.insert(subject) {
                unique_subjects.push(subject);
            }
        }
        if let Some(tok) = token
            && tok.is_cancelled()
        {
            return Err(ReasonerError::Cancelled);
        }

        let consistency = self.check_consistency();
        match consistency {
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent | Consistency::Inconsistent => {}
        }

        // Collect all candidate literals, data-property hierarchy edges,
        // functional data properties, and direct assertions for all requested
        // subjects in a single pass over the source ontology.
        let mut candidates = Vec::new();
        let mut sub_edges: FxMap<DataPropertyName, Vec<DataPropertyName>> = FxMap::default();
        let mut super_edges: FxMap<DataPropertyName, Vec<DataPropertyName>> = FxMap::default();
        let mut functional_props: FxSet<DataPropertyName> = FxSet::default();
        let mut subject_assertions: FxMap<IndividualName, Vec<(DataPropertyName, Literal)>> =
            FxMap::default();

        for (_, axiom) in self.compiled().source_ontology.axioms() {
            match axiom {
                Axiom::DataPropertyAssertion(p, ind, lit) => {
                    candidates.push(lit.clone());
                    if subject_set.contains(ind) {
                        subject_assertions
                            .entry(*ind)
                            .or_default()
                            .push((*p, lit.clone()));
                    }
                }
                Axiom::NegativeDataPropertyAssertion(_, _, lit) => {
                    candidates.push(lit.clone());
                }
                Axiom::SubDataPropertyOf(sub, sup) => {
                    sub_edges.entry(*sup).or_default().push(*sub);
                    super_edges.entry(*sub).or_default().push(*sup);
                }
                Axiom::EquivalentDataProperties(props) => {
                    for &a in props {
                        for &b in props {
                            if a != b {
                                sub_edges.entry(a).or_default().push(b);
                                super_edges.entry(a).or_default().push(b);
                            }
                        }
                    }
                }
                Axiom::FunctionalDataProperty(p) => {
                    functional_props.insert(*p);
                }
                Axiom::ClassAssertion(c, _)
                | Axiom::ObjectPropertyDomain(_, c)
                | Axiom::ObjectPropertyRange(_, c)
                | Axiom::DataPropertyDomain(_, c)
                | Axiom::HasKey(c, _, _) => collect_concept_literals(c, &mut candidates),
                Axiom::SubClassOf(a, b) => {
                    collect_concept_literals(a, &mut candidates);
                    collect_concept_literals(b, &mut candidates);
                }
                Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                    for c in cs {
                        collect_concept_literals(c, &mut candidates);
                    }
                }
                Axiom::DataPropertyRange(_, dr) | Axiom::DatatypeDefinition(_, dr) => {
                    collect_datarange_literals(dr, &mut candidates);
                }
                _ => {}
            }
        }
        candidates.sort_by(|a, b| {
            (a.datatype.iri(), &a.lexical, &a.lang).cmp(&(b.datatype.iri(), &b.lexical, &b.lang))
        });
        candidates.dedup();

        let mut results: FxMap<IndividualName, Vec<Literal>> = FxMap::default();
        // Ex falso quodlibet: on an inconsistent ontology every candidate is entailed.
        if consistency == Consistency::Inconsistent {
            for subject in unique_subjects {
                results.insert(subject, candidates.clone());
            }
            return Ok(results);
        }

        // Transitive sub-property closure of `property` (including `property` itself).
        let mut sub_props: FxSet<DataPropertyName> = FxSet::default();
        let mut stack = vec![property];
        while let Some(curr) = stack.pop() {
            if sub_props.insert(curr)
                && let Some(children) = sub_edges.get(&curr)
            {
                stack.extend(children.iter().copied());
            }
        }

        // `property` is functional if it or any of its super-properties is functional.
        let mut is_functional = false;
        if !functional_props.is_empty() {
            let mut seen_supers: FxSet<DataPropertyName> = FxSet::default();
            let mut sup_stack = vec![property];
            while let Some(curr) = sup_stack.pop() {
                if functional_props.contains(&curr) {
                    is_functional = true;
                    break;
                }
                if seen_supers.insert(curr)
                    && let Some(parents) = super_edges.get(&curr)
                {
                    sup_stack.extend(parents.iter().copied());
                }
            }
        }

        let registry = sroiq_syntax::datatype::CheckerRegistry::new();
        let is_total_eq_literal = |lit: &Literal| -> bool {
            use sroiq_syntax::datatype::Datatype;
            if lit.is_valid_language_string() {
                return true;
            }
            if lit.lang.is_some() {
                return false;
            }
            if lit.datatype == Datatype::PlainLiteral {
                return sroiq_syntax::datatype::plain_literal_parts(&lit.lexical).is_some();
            }
            let supported = matches!(
                lit.datatype,
                Datatype::Boolean
                    | Datatype::String
                    | Datatype::NormalizedString
                    | Datatype::Token
                    | Datatype::Name
                    | Datatype::NcName
                    | Datatype::NmToken
                    | Datatype::Language
                    | Datatype::Integer
                    | Datatype::Long
                    | Datatype::Int
                    | Datatype::Short
                    | Datatype::Byte
                    | Datatype::UnsignedLong
                    | Datatype::UnsignedInt
                    | Datatype::UnsignedShort
                    | Datatype::UnsignedByte
                    | Datatype::NonNegativeInteger
                    | Datatype::PositiveInteger
                    | Datatype::NonPositiveInteger
                    | Datatype::NegativeInteger
                    | Datatype::Decimal
            );
            supported
                && registry
                    .checker_for(&lit.datatype)
                    .is_some_and(|checker| checker.is_valid_lexical(&lit.lexical))
        };

        // Precompute canonical total-equality keys once for all candidate literals.
        let candidate_canons: Vec<Option<Literal>> = candidates
            .iter()
            .map(|lit| {
                if is_functional && is_total_eq_literal(lit) {
                    Some(registry.canonicalize_value(lit))
                } else {
                    None
                }
            })
            .collect();

        let mut remaining_pairs: Vec<(IndividualName, usize)> = Vec::new();
        for &subject in &unique_subjects {
            let mut asserted_for_prop: Vec<Literal> = Vec::new();
            if let Some(entries) = subject_assertions.get(&subject) {
                for (p, lit) in entries {
                    if sub_props.contains(p) {
                        asserted_for_prop.push(lit.clone());
                    }
                }
            }
            let functional_witness_canon: Option<Literal> = if is_functional {
                asserted_for_prop
                    .iter()
                    .find(|lit| is_total_eq_literal(lit))
                    .map(|lit| registry.canonicalize_value(lit))
            } else {
                None
            };
            let mut out = Vec::new();
            for (cand_idx, lit) in candidates.iter().enumerate() {
                if asserted_for_prop.contains(lit) {
                    out.push(lit.clone());
                    continue;
                }
                if let Some(ref witness_canon) = functional_witness_canon
                    && let Some(ref cand_canon) = candidate_canons[cand_idx]
                    && cand_canon != witness_canon
                {
                    continue;
                }
                remaining_pairs.push((subject, cand_idx));
            }
            results.insert(subject, out);
        }

        // Cross-subject joint batch denial with binary splitting: a single
        // `Consistent` verdict refutes thousands of non-entailed `(subject, lit)`
        // pairs simultaneously, while any truly entailed pair (e.g. via
        // `owl:sameAs` or `DataHasValue`) is isolated in O(k log N) calls.
        const CHUNK_SIZE: usize = 4_096;
        for chunk in remaining_pairs.chunks(CHUNK_SIZE) {
            let mut pending: Vec<(usize, usize)> = vec![(0, chunk.len())];
            while let Some((start, end)) = pending.pop() {
                if let Some(tok) = token
                    && tok.is_cancelled()
                {
                    return Err(ReasonerError::Cancelled);
                }
                if end - start == 1 {
                    let (subject, cand_idx) = chunk[start];
                    let lit = &candidates[cand_idx];
                    let holds = match token {
                        Some(tok) => self.is_instance_of_with_cancel(
                            subject,
                            &Concept::DataHasValue(property, lit.clone()),
                            tok,
                        )?,
                        None => self.is_data_related(subject, property, lit)?,
                    };
                    if holds {
                        results.entry(subject).or_default().push(lit.clone());
                    }
                    continue;
                }
                let augmentations: Vec<Axiom> = chunk[start..end]
                    .iter()
                    .map(|&(subject, cand_idx)| {
                        Axiom::NegativeDataPropertyAssertion(
                            property,
                            subject,
                            candidates[cand_idx].clone(),
                        )
                    })
                    .collect();
                let extended = self
                    .compiled()
                    .extend_with_batch_augmentation_with_source_sync(&augmentations);
                let mut reasoner =
                    crate::reasoner::AlchReasoner::for_compiled(std::sync::Arc::new(extended))
                        .with_forall_mode(self.forall_mode)
                        .with_population_reasoning(self.population_reasoning)
                        .with_reasoning_limits(self.reasoning_limits)
                        .with_process_admission(std::sync::Arc::clone(&self.process_admission));
                let verdict = match token {
                    Some(tok) => reasoner.check_consistency_with_cancel(tok)?,
                    None => reasoner.check_consistency(),
                };
                if matches!(verdict, Consistency::Consistent) {
                    continue;
                }
                let mid = start + (end - start) / 2;
                pending.push((mid, end));
                pending.push((start, mid));
            }
        }

        for out in results.values_mut() {
            out.sort_by(|a, b| {
                (a.datatype.iri(), &a.lexical, &a.lang).cmp(&(b.datatype.iri(), &b.lexical, &b.lang))
            });
            out.dedup();
        }
        Ok(results)
    }

    // -----------------------------------------------------------------------
    // Universal OWL API axiom entailment checking
    // -----------------------------------------------------------------------

    /// Test whether the ontology entails `axiom` (`O ⊨ axiom`).
    ///
    /// Mirrors the standard OWL API `OWLReasoner::isEntailed(OWLAxiom)` contract.
    /// On an inconsistent ontology, every valid axiom is entailed.
    pub fn is_entailed(&self, axiom: &Axiom) -> Result<bool, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(true),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        match axiom {
            Axiom::SubClassOf(sub, sup) => self.is_subsumed_by(sub, sup)?.try_holds(),
            Axiom::EquivalentClasses(parts) => {
                if parts.len() < 2 {
                    return Ok(true);
                }
                for window in parts.windows(2) {
                    if !self.is_subsumed_by(&window[0], &window[1])?.try_holds()? {
                        return Ok(false);
                    }
                }
                self.is_subsumed_by(parts.last().unwrap(), &parts[0])?
                    .try_holds()
            }
            Axiom::DisjointClasses(parts) => {
                for i in 0..parts.len() {
                    for j in (i + 1)..parts.len() {
                        let conj = Concept::and(vec![parts[i].clone(), parts[j].clone()]);
                        if self.is_satisfiable(&conj)?.try_is_satisfiable()? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            Axiom::ClassAssertion(concept, ind) => self.is_instance_of(*ind, concept),
            Axiom::ObjectPropertyAssertion(role, s, o) => self.is_related(*s, *role, *o),
            Axiom::NegativeObjectPropertyAssertion(role, s, o) => {
                validate_query_individual(interner, *s, "is_entailed subject")?;
                validate_query_role(interner, *role, "is_entailed role")?;
                validate_query_individual(interner, *o, "is_entailed object")?;
                self.is_instance_of(*s, &Concept::not(Concept::exists(*role, Concept::nominal(*o))))
            }
            Axiom::SameIndividual(inds) => {
                if inds.len() < 2 {
                    return Ok(true);
                }
                for &other in &inds[1..] {
                    if !self.is_same_individual(inds[0], other)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Axiom::DifferentIndividuals(inds) => {
                for i in 0..inds.len() {
                    for j in (i + 1)..inds.len() {
                        if !self.is_different_individual(inds[i], inds[j])? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            Axiom::DataPropertyAssertion(prop, ind, lit) => self.is_data_related(*ind, *prop, lit),
            Axiom::NegativeDataPropertyAssertion(prop, ind, lit) => {
                validate_query_individual(interner, *ind, "is_entailed subject")?;
                validate_query_data_property(interner, *prop, "is_entailed data property")?;
                self.is_instance_of(*ind, &Concept::not(Concept::DataHasValue(*prop, lit.clone())))
            }
            Axiom::ObjectPropertyDomain(role, domain) => {
                validate_query_role(interner, *role, "is_entailed domain role")?;
                self.is_subsumed_by(&Concept::exists(*role, Concept::Top), domain)?
                    .try_holds()
            }
            Axiom::ObjectPropertyRange(role, range) => {
                validate_query_role(interner, *role, "is_entailed range role")?;
                self.is_subsumed_by(&Concept::Top, &Concept::forall(*role, range.clone()))?
                    .try_holds()
            }
            Axiom::FunctionalObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed functional role")?;
                self.is_subsumed_by(&Concept::Top, &Concept::at_most(1, *role, Concept::Top))?
                    .try_holds()
            }
            Axiom::InverseFunctionalObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed inverse functional role")?;
                self.is_subsumed_by(
                    &Concept::Top,
                    &Concept::at_most(1, role.invert(), Concept::Top),
                )?
                .try_holds()
            }
            Axiom::ReflexiveObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed reflexive role")?;
                self.is_subsumed_by(&Concept::Top, &Concept::HasSelf(*role))?
                    .try_holds()
            }
            Axiom::IrreflexiveObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed irreflexive role")?;
                self.is_subsumed_by(&Concept::HasSelf(*role), &Concept::Bottom)?
                    .try_holds()
            }
            Axiom::DataPropertyDomain(prop, domain) => {
                validate_query_data_property(interner, *prop, "is_entailed data domain")?;
                let absorption = &self.compiled().absorption;
                let mut declared_domains = Vec::new();
                for sup in self.data_property_supers_closed(*prop) {
                    declared_domains.extend(absorption.domain_of_data(sup).iter().cloned());
                }
                if !declared_domains.is_empty()
                    && self
                        .is_subsumed_by(&Concept::and(declared_domains), domain)?
                        .try_holds()?
                {
                    return Ok(true);
                }
                self.is_subsumed_by(
                    &Concept::DataSomeValuesFrom(
                        *prop,
                        DataRange::Datatype(sroiq_syntax::Datatype::RdfsLiteral),
                    ),
                    domain,
                )?
                .try_holds()
            }
            Axiom::DataPropertyRange(prop, range) => {
                validate_query_data_property(interner, *prop, "is_entailed data range")?;
                self.is_subsumed_by(
                    &Concept::Top,
                    &Concept::DataAllValuesFrom(*prop, range.clone()),
                )?
                .try_holds()
            }
            Axiom::FunctionalDataProperty(prop) => {
                validate_query_data_property(interner, *prop, "is_entailed functional data")?;
                if self.compiled().absorption.is_functional_data(*prop) {
                    return Ok(true);
                }
                self.is_subsumed_by(
                    &Concept::Top,
                    &Concept::DataMaxCardinality(
                        1,
                        *prop,
                        DataRange::Datatype(sroiq_syntax::Datatype::RdfsLiteral),
                    ),
                )?
                .try_holds()
            }
            Axiom::SubObjectPropertyOf(sub, sup) => {
                validate_query_role(interner, *sup, "is_entailed super role")?;
                match sub {
                    SubRoleExpression::Role(r) => {
                        validate_query_role(interner, *r, "is_entailed sub role")?;
                        Ok(self.role_subsumed_by(*r, *sup))
                    }
                    SubRoleExpression::Chain(chain) => {
                        for &r in chain {
                            validate_query_role(interner, r, "is_entailed chain role")?;
                        }
                        if *sup == Role::Top {
                            return Ok(true);
                        }
                        let rbox = &self.compiled().rbox;
                        Ok(rbox.dfas.accepts(*sup, chain, &rbox.equivalence))
                    }
                }
            }
            Axiom::EquivalentObjectProperties(roles) => {
                for &r in roles {
                    validate_query_role(interner, r, "is_entailed equiv role")?;
                }
                if roles.len() < 2 {
                    return Ok(true);
                }
                for window in roles.windows(2) {
                    if !self.role_subsumed_by(window[0], window[1]) {
                        return Ok(false);
                    }
                }
                Ok(self.role_subsumed_by(*roles.last().unwrap(), roles[0]))
            }
            Axiom::InverseObjectProperties(r, s) => {
                validate_query_role(interner, *r, "is_entailed inverse role lhs")?;
                validate_query_role(interner, *s, "is_entailed inverse role rhs")?;
                Ok(self.role_subsumed_by(*r, s.invert()) && self.role_subsumed_by(s.invert(), *r))
            }
            Axiom::SymmetricObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed symmetric role")?;
                Ok(self.role_subsumed_by(*role, role.invert()))
            }
            Axiom::TransitiveObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed transitive role")?;
                if *role == Role::Top {
                    return Ok(true);
                }
                let rbox = &self.compiled().rbox;
                Ok(rbox.dfas.accepts(*role, &[*role, *role], &rbox.equivalence))
            }
            Axiom::SubDataPropertyOf(sub, sup) => {
                validate_query_data_property(interner, *sub, "is_entailed sub data property")?;
                validate_query_data_property(interner, *sup, "is_entailed super data property")?;
                Ok(self.data_property_subsumed_by(*sub, *sup))
            }
            Axiom::EquivalentDataProperties(props) => {
                for &p in props {
                    validate_query_data_property(interner, p, "is_entailed equiv data property")?;
                }
                if props.len() < 2 {
                    return Ok(true);
                }
                for window in props.windows(2) {
                    if !self.data_property_subsumed_by(window[0], window[1]) {
                        return Ok(false);
                    }
                }
                Ok(self.data_property_subsumed_by(*props.last().unwrap(), props[0]))
            }
            Axiom::DisjointDataProperties(props) => {
                for &p in props {
                    validate_query_data_property(
                        interner,
                        p,
                        "is_entailed disjoint data property",
                    )?;
                }
                for i in 0..props.len() {
                    for j in (i + 1)..props.len() {
                        if !self.are_data_properties_disjoint(props[i], props[j]) {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            Axiom::DisjointObjectProperties(roles) => {
                for &r in roles {
                    validate_query_role(interner, r, "is_entailed disjoint object property")?;
                }
                for i in 0..roles.len() {
                    for j in (i + 1)..roles.len() {
                        if !self.are_object_properties_disjoint(roles[i], roles[j])? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            Axiom::AsymmetricObjectProperty(role) => {
                validate_query_role(interner, *role, "is_entailed asymmetric object property")?;
                self.are_object_properties_disjoint(*role, role.invert())
            }
            _ => Err(ReasonerError::InvalidArgument(format!(
                "is_entailed: unsupported axiom kind {}",
                axiom.kind()
            ))),
        }
    }

    /// Test whether the ontology entails every axiom in `axioms`.
    pub fn is_entailed_all(&self, axioms: &[Axiom]) -> Result<bool, ReasonerError> {
        for axiom in axioms {
            if !self.is_entailed(axiom)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn closed_super_map(
    hierarchy: &crate::services::ClassHierarchy,
) -> FxMap<ConceptName, FxSet<ConceptName>> {
    let mut adj: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
    for &(sub, sup) in &hierarchy.direct_subsumptions {
        adj.entry(sub).or_default().push(sup);
    }
    for eq in &hierarchy.equivalence_classes {
        for &a in eq {
            let entry = adj.entry(a).or_default();
            for &b in eq {
                if a != b {
                    entry.push(b);
                }
            }
        }
    }
    let mut closed = FxMap::default();
    for &c in &hierarchy.concepts {
        let mut seen = FxSet::default();
        let mut queue = VecDeque::new();
        seen.insert(c);
        queue.push_back(c);
        while let Some(curr) = queue.pop_front() {
            if let Some(nexts) = adj.get(&curr) {
                for &next in nexts {
                    if seen.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
        closed.insert(c, seen);
    }
    closed
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Ontology, SubRoleExpression};

    #[test]
    fn class_hierarchy_queries_cover_direct_transitive_equiv_disjoint_and_types() {
        let mut o = Ontology::new();
        let animal = o.interner_mut().intern_concept("Animal");
        let mammal = o.interner_mut().intern_concept("Mammal");
        let dog = o.interner_mut().intern_concept("Dog");
        let canine = o.interner_mut().intern_concept("Canine");
        let plant = o.interner_mut().intern_concept("Plant");
        let unsat = o.interner_mut().intern_concept("Unsat");
        let fido = o.interner_mut().intern_individual("fido");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(dog), Concept::named(mammal)),
            Axiom::SubClassOf(Concept::named(mammal), Concept::named(animal)),
            Axiom::EquivalentClasses(vec![Concept::named(dog), Concept::named(canine)]),
            Axiom::DisjointClasses(vec![Concept::named(animal), Concept::named(plant)]),
            Axiom::SubClassOf(Concept::named(unsat), Concept::Bottom),
            Axiom::ClassAssertion(Concept::named(dog), fido),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        assert_eq!(
            session.unsatisfiable_classes().unwrap(),
            BTreeSet::from([unsat])
        );
        assert_eq!(
            session.equivalent_classes(&Concept::named(dog)).unwrap(),
            BTreeSet::from([dog, canine])
        );
        assert_eq!(
            session.sub_classes(&Concept::named(animal), true).unwrap(),
            BTreeSet::from([mammal])
        );
        assert_eq!(
            session.sub_classes(&Concept::named(animal), false).unwrap(),
            BTreeSet::from([mammal, dog, canine, unsat])
        );
        assert_eq!(
            session.super_classes(&Concept::named(dog), true).unwrap(),
            BTreeSet::from([mammal])
        );
        assert_eq!(
            session.super_classes(&Concept::named(dog), false).unwrap(),
            BTreeSet::from([mammal, animal])
        );
        assert_eq!(
            session.disjoint_classes(&Concept::named(dog)).unwrap(),
            BTreeSet::from([plant, unsat])
        );
        assert_eq!(
            session.types_of(fido, true).unwrap(),
            BTreeSet::from([dog, canine])
        );
        assert_eq!(
            session.types_of(fido, false).unwrap(),
            BTreeSet::from([dog, canine, mammal, animal])
        );
    }

    #[test]
    fn object_property_hierarchy_queries_handle_subroles_equivalences_and_inverses() {
        let mut o = Ontology::new();
        let has_ancestor = o.interner_mut().intern_role("hasAncestor");
        let has_parent = o.interner_mut().intern_role("hasParent");
        let has_mother = o.interner_mut().intern_role("hasMother");
        let has_mom = o.interner_mut().intern_role("hasMom");
        let is_parent_of = o.interner_mut().intern_role("isParentOf");

        o.extend_axioms([
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_mother)),
                Role::Atomic(has_parent),
            ),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_parent)),
                Role::Atomic(has_ancestor),
            ),
            Axiom::EquivalentObjectProperties(vec![
                Role::Atomic(has_mother),
                Role::Atomic(has_mom),
            ]),
            Axiom::InverseObjectProperties(Role::Atomic(has_parent), Role::Atomic(is_parent_of)),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        assert_eq!(
            session
                .equivalent_object_properties(Role::Atomic(has_mother))
                .unwrap(),
            BTreeSet::from([Role::Atomic(has_mother), Role::Atomic(has_mom)])
        );
        assert_eq!(
            session
                .inverse_object_properties(Role::Atomic(has_parent))
                .unwrap(),
            BTreeSet::from([Role::Atomic(is_parent_of), Role::Inverse(has_parent)])
        );
        assert_eq!(
            session
                .sub_object_properties(Role::Atomic(has_ancestor), true)
                .unwrap(),
            BTreeSet::from([Role::Atomic(has_parent), Role::Inverse(is_parent_of)])
        );
        assert_eq!(
            session
                .sub_object_properties(Role::Atomic(has_ancestor), false)
                .unwrap(),
            BTreeSet::from([
                Role::Atomic(has_parent),
                Role::Inverse(is_parent_of),
                Role::Atomic(has_mother),
                Role::Atomic(has_mom),
            ])
        );
        assert_eq!(
            session
                .super_object_properties(Role::Atomic(has_mother), true)
                .unwrap(),
            BTreeSet::from([Role::Atomic(has_parent), Role::Inverse(is_parent_of)])
        );
        assert_eq!(
            session
                .super_object_properties(Role::Atomic(has_mother), false)
                .unwrap(),
            BTreeSet::from([
                Role::Atomic(has_parent),
                Role::Inverse(is_parent_of),
                Role::Atomic(has_ancestor),
            ])
        );
    }

    #[test]
    fn individual_equality_difference_and_property_values_use_full_sroiq_inference() {
        let mut o = Ontology::new();
        let cat = o.interner_mut().intern_concept("Cat");
        let dog = o.interner_mut().intern_concept("Dog");
        let has_father = o.interner_mut().intern_role("hasFather");
        let has_parent = o.interner_mut().intern_role("hasParent");
        let has_grandparent = o.interner_mut().intern_role("hasGrandparent");
        let is_parent_of = o.interner_mut().intern_role("isParentOf");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let robert = o.interner_mut().intern_individual("robert");
        let charlie = o.interner_mut().intern_individual("charlie");
        let whiskers = o.interner_mut().intern_individual("whiskers");

        o.extend_axioms([
            // Functional role forces bob ≈ robert!
            Axiom::FunctionalObjectProperty(Role::Atomic(has_father)),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_father)),
                Role::Atomic(has_parent),
            ),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![
                    Role::Atomic(has_parent),
                    Role::Atomic(has_parent),
                ]),
                Role::Atomic(has_grandparent),
            ),
            Axiom::InverseObjectProperties(Role::Atomic(has_parent), Role::Atomic(is_parent_of)),
            Axiom::DisjointClasses(vec![Concept::named(cat), Concept::named(dog)]),
            Axiom::ClassAssertion(Concept::named(dog), alice),
            Axiom::ClassAssertion(Concept::named(cat), whiskers),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_father), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_father), alice, robert),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), robert, charlie),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // Functional role infers bob ≈ robert
        assert!(session.is_same_individual(bob, robert).unwrap());
        assert_eq!(
            session.same_individuals(bob).unwrap(),
            BTreeSet::from([bob, robert])
        );

        // Disjoint classes infer alice ≠ whiskers
        assert!(session.is_different_individual(alice, whiskers).unwrap());
        assert!(
            session
                .different_individuals(alice)
                .unwrap()
                .contains(&whiskers)
        );
        assert!(!session.is_different_individual(alice, alice).unwrap());

        // Role chain + functional equality infers hasGrandparent(alice, charlie)
        assert!(
            session
                .is_related(alice, Role::Atomic(has_grandparent), charlie)
                .unwrap()
        );
        assert_eq!(
            session
                .object_property_values(alice, Role::Atomic(has_grandparent))
                .unwrap(),
            BTreeSet::from([charlie])
        );

        // Inverse property + functional equality infers isParentOf(bob, alice) AND isParentOf(robert, alice)
        assert_eq!(
            session
                .object_property_values(bob, Role::Atomic(is_parent_of))
                .unwrap(),
            BTreeSet::from([alice])
        );
        assert_eq!(
            session
                .object_property_values(alice, Role::Atomic(has_parent))
                .unwrap(),
            BTreeSet::from([bob, robert])
        );
    }

    #[test]
    fn data_property_values_and_universal_is_entailed_cover_sroiq_axioms() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let adult = o.interner_mut().intern_concept("Adult");
        let minor = o.interner_mut().intern_concept("Minor");
        let has_id = o.interner_mut().intern_data_property("hasId");
        let has_primary_id = o.interner_mut().intern_data_property("hasPrimaryId");
        let has_parent = o.interner_mut().intern_role("hasParent");
        let has_ancestor = o.interner_mut().intern_role("hasAncestor");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        let lit_42 = Literal::typed("42", sroiq_syntax::Datatype::Integer);
        let lit_99 = Literal::typed("99", sroiq_syntax::Datatype::Integer);

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(adult), Concept::named(person)),
            Axiom::DisjointClasses(vec![Concept::named(adult), Concept::named(minor)]),
            Axiom::SubDataPropertyOf(has_primary_id, has_id),
            Axiom::DataPropertyDomain(has_id, Concept::named(person)),
            Axiom::FunctionalDataProperty(has_primary_id),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_parent)),
                Role::Atomic(has_ancestor),
            ),
            Axiom::TransitiveObjectProperty(Role::Atomic(has_ancestor)),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_parent), Concept::named(person)),
            Axiom::ClassAssertion(Concept::named(adult), alice),
            Axiom::ClassAssertion(Concept::named(minor), bob),
            Axiom::DataPropertyAssertion(has_primary_id, alice, lit_42.clone()),
            Axiom::DataPropertyAssertion(has_primary_id, bob, lit_99.clone()),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), bob, carol),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // Data property value inference (including sub-data-property propagation)
        assert!(session.is_data_related(alice, has_id, &lit_42).unwrap());
        assert!(!session.is_data_related(alice, has_id, &lit_99).unwrap());
        assert_eq!(
            session.data_property_values(alice, has_id).unwrap(),
            vec![lit_42.clone()]
        );

        // Universal is_entailed across TBox, RBox, ABox, and Datatype axioms
        let entailed = [
            Axiom::SubClassOf(Concept::named(adult), Concept::named(person)),
            Axiom::DisjointClasses(vec![Concept::named(adult), Concept::named(minor)]),
            Axiom::ClassAssertion(Concept::named(person), alice),
            Axiom::DifferentIndividuals(vec![alice, bob]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_ancestor), alice, carol),
            Axiom::DataPropertyAssertion(has_id, alice, lit_42.clone()),
            Axiom::NegativeDataPropertyAssertion(has_primary_id, alice, lit_99.clone()),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_parent), Concept::named(person)),
            Axiom::DataPropertyDomain(has_primary_id, Concept::named(person)),
            Axiom::FunctionalDataProperty(has_primary_id),
            Axiom::TransitiveObjectProperty(Role::Atomic(has_ancestor)),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![
                    Role::Atomic(has_parent),
                    Role::Atomic(has_parent),
                ]),
                Role::Atomic(has_ancestor),
            ),
        ];
        for ax in &entailed {
            assert!(
                session
                    .is_entailed(ax)
                    .unwrap_or_else(|e| panic!("is_entailed failed on {ax:?}: {e:?}")),
                "expected entailed: {ax:?}"
            );
        }
        assert!(session.is_entailed_all(&entailed).unwrap());

        // Non-entailed axioms return false
        assert!(
            !session
                .is_entailed(&Axiom::SubClassOf(
                    Concept::named(person),
                    Concept::named(adult)
                ))
                .unwrap()
        );
        assert!(
            !session
                .is_entailed(&Axiom::ObjectPropertyAssertion(
                    Role::Atomic(has_parent),
                    alice,
                    carol
                ))
                .unwrap()
        );
    }

    #[test]
    fn data_property_hierarchy_queries_cover_equiv_sub_super_and_disjoint() {
        let mut o = Ontology::new();
        let has_id = o.interner_mut().intern_data_property("hasId");
        let has_gov_id = o.interner_mut().intern_data_property("hasGovId");
        let has_ssn = o.interner_mut().intern_data_property("hasSsn");
        let has_tax_id = o.interner_mut().intern_data_property("hasTaxId");
        let has_nickname = o.interner_mut().intern_data_property("hasNickname");
        let person = o.interner_mut().intern_concept("Person");

        o.extend_axioms([
            Axiom::SubDataPropertyOf(has_ssn, has_gov_id),
            Axiom::SubDataPropertyOf(has_gov_id, has_id),
            Axiom::EquivalentDataProperties(vec![has_ssn, has_tax_id]),
            Axiom::DisjointDataProperties(vec![has_id, has_nickname]),
            Axiom::DataPropertyDomain(has_id, Concept::named(person)),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        assert_eq!(
            session.equivalent_data_properties(has_ssn).unwrap(),
            BTreeSet::from([has_ssn, has_tax_id])
        );
        assert_eq!(
            session.sub_data_properties(has_id, true).unwrap(),
            BTreeSet::from([has_gov_id])
        );
        assert_eq!(
            session.sub_data_properties(has_id, false).unwrap(),
            BTreeSet::from([has_gov_id, has_ssn, has_tax_id])
        );
        assert_eq!(
            session.super_data_properties(has_ssn, true).unwrap(),
            BTreeSet::from([has_gov_id])
        );
        assert_eq!(
            session.super_data_properties(has_ssn, false).unwrap(),
            BTreeSet::from([has_gov_id, has_id])
        );
        assert_eq!(
            session.disjoint_data_properties(has_ssn).unwrap(),
            BTreeSet::from([has_nickname])
        );
        assert_eq!(
            session.disjoint_data_properties(has_nickname).unwrap(),
            BTreeSet::from([has_id, has_gov_id, has_ssn, has_tax_id])
        );

        // Transitive SubDataPropertyOf, inherited DataPropertyDomain, and DisjointDataProperties entailment
        assert!(
            session
                .is_entailed(&Axiom::SubDataPropertyOf(has_ssn, has_id))
                .unwrap()
        );
        assert!(
            session
                .is_entailed(&Axiom::DataPropertyDomain(has_ssn, Concept::named(person)))
                .unwrap()
        );
        assert!(
            session
                .is_entailed(&Axiom::DisjointDataProperties(vec![has_tax_id, has_nickname]))
                .unwrap()
        );
        assert!(
            !session
                .is_entailed(&Axiom::DisjointDataProperties(vec![has_ssn, has_gov_id]))
                .unwrap()
        );
    }

    #[test]
    fn object_property_disjointness_and_asymmetry_entailment() {
        let mut o = Ontology::new();
        let has_parent = o.interner_mut().intern_role("hasParent");
        let has_mother = o.interner_mut().intern_role("hasMother");
        let has_spouse = o.interner_mut().intern_role("hasSpouse");

        o.extend_axioms([
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_mother)),
                Role::Atomic(has_parent),
            ),
            Axiom::AsymmetricObjectProperty(Role::Atomic(has_parent)),
            Axiom::DisjointObjectProperties(vec![
                Role::Atomic(has_parent),
                Role::Atomic(has_spouse),
            ]),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // Inherited asymmetry and disjointness on sub-property hasMother
        assert!(
            session
                .is_entailed(&Axiom::AsymmetricObjectProperty(Role::Atomic(has_mother)))
                .unwrap()
        );
        assert!(
            session
                .is_entailed(&Axiom::DisjointObjectProperties(vec![
                    Role::Atomic(has_mother),
                    Role::Atomic(has_spouse),
                ]))
                .unwrap()
        );
        assert!(
            session
                .is_entailed(&Axiom::DisjointObjectProperties(vec![
                    Role::Atomic(has_mother),
                    Role::Inverse(has_parent),
                ]))
                .unwrap()
        );
        assert!(
            !session
                .is_entailed(&Axiom::AsymmetricObjectProperty(Role::Atomic(has_spouse)))
                .unwrap()
        );

        let disj_mother = session
            .disjoint_object_properties(Role::Atomic(has_mother))
            .unwrap();
        assert!(disj_mother.contains(&Role::Atomic(has_spouse)));
        assert!(disj_mother.contains(&Role::Inverse(has_parent)));
        assert!(disj_mother.contains(&Role::Inverse(has_mother)));
        assert!(!disj_mother.contains(&Role::Atomic(has_parent)));
    }

    #[test]
    fn data_property_values_fast_paths_preserve_canonical_equality_and_inferred_values() {
        let mut o = Ontology::new();
        let temp = o.interner_mut().intern_data_property("temp");
        let note = o.interner_mut().intern_data_property("note");
        let a = o.interner_mut().intern_individual("a");
        let a_alias = o.interner_mut().intern_individual("a_alias");
        let b = o.interner_mut().intern_individual("b");
        let c = o.interner_mut().intern_individual("c");
        let tagged = o.interner_mut().intern_concept("Tagged");

        let one_int = Literal::typed("1", sroiq_syntax::Datatype::Integer);
        let one_dec = Literal::typed("1.0", sroiq_syntax::Datatype::Decimal);
        let two_int = Literal::typed("2", sroiq_syntax::Datatype::Integer);
        let note_en = Literal::typed("cold@en", sroiq_syntax::Datatype::PlainLiteral);
        let note_es = Literal::typed("frio@es", sroiq_syntax::Datatype::PlainLiteral);
        let note_fr = Literal::typed("froid@fr", sroiq_syntax::Datatype::PlainLiteral);

        o.extend_axioms([
            Axiom::FunctionalDataProperty(temp),
            Axiom::SubClassOf(
                Concept::named(tagged),
                Concept::data_has_value(note, note_fr.clone()),
            ),
            Axiom::SameIndividual(vec![a, a_alias]),
            Axiom::ClassAssertion(Concept::named(tagged), a),
            Axiom::DataPropertyAssertion(temp, a, one_int.clone()),
            Axiom::DataPropertyAssertion(temp, b, one_dec.clone()),
            Axiom::DataPropertyAssertion(temp, c, two_int.clone()),
            Axiom::DataPropertyAssertion(note, a, note_en.clone()),
            Axiom::DataPropertyAssertion(note, a_alias, note_es.clone()),
            Axiom::DataPropertyAssertion(note, c, note_en.clone()),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // FunctionalDataProperty: `"1"^^xsd:integer` and `"1.0"^^xsd:decimal` are
        // value-equal so BOTH are returned, while `"2"^^xsd:integer` and notes are pruned.
        let a_temps = session.data_property_values(a, temp).unwrap();
        assert!(a_temps.contains(&one_int));
        assert!(a_temps.contains(&one_dec));
        assert!(!a_temps.contains(&two_int));
        assert!(!a_temps.contains(&note_en));

        // Non-functional with inferred values via SameIndividual + DataHasValue:
        // batch negative denial clashes and falls back to exact per-literal checks.
        let a_notes = session.data_property_values(a, note).unwrap();
        assert_eq!(a_notes.len(), 3);
        assert!(a_notes.contains(&note_en));
        assert!(a_notes.contains(&note_es));
        assert!(a_notes.contains(&note_fr));

        // Non-functional with no extra inferred values: batch negative denial succeeds in 1 call.
        let c_notes = session.data_property_values(c, note).unwrap();
        assert_eq!(c_notes, vec![note_en]);
    }
}
