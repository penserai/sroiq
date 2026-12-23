//! Horn-SHIF consequence-based classification (scaffold + fragment gate).
//!
//! See `docs/design/sroiq-reasoner/SHIF_CONSEQUENCE_CLASSIFICATION.md`. The goal
//! is to classify GALEN-shaped ontologies by FORWARD consequence saturation
//! (like the EL classifier in [`crate::el`], extended to inverse + functional
//! roles), reading the hierarchy off the saturated structure and coupling the
//! tableau only for the non-Horn residue — reproducing Konclude's ~0.1s GALEN
//! classification instead of sroiq's 263K backward tableau probes (17.85s).
//!
//! This module currently provides the **fragment gate**: which axioms the
//! consequence saturation will handle (EL + role hierarchy/transitivity +
//! Inverse + Functional, all Horn), vs the residue (`⊔`, cardinality, `∀`,
//! `¬`, nominals, self, datatypes) that must route to the tableau. The
//! consequence rules + tableau coupling land in subsequent stages, each gated
//! byte-identical to the matrix (`shif_matches_matrix`).

use crate::locality::{Module, Signature, extract_module};
use crate::services::{
    ClassHierarchy, ClassifyAlgo, SubsumptionResult, classify_with_algo,
    classify_with_algo_and_cancel,
};
use rayon::prelude::*;
use sroiq_rbox::compile_rbox;
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, Interner,
    Ontology, Role, RoleName, SubRoleExpression,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// A definition with a large near-miss population is not selective enough to
/// justify contextual provenance retention. The diagnostic fails closed for
/// those definitions and leaves completeness to exact fallback paths.
const MAX_CONTEXTUAL_DEFINITION_CANDIDATES: usize = 64;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TaxonomyInertResidueReport {
    pub residue_axioms: usize,
    pub nominal_enumerations: usize,
    pub different_individual_axioms: usize,
    pub union_domain_range_axioms: usize,
    pub named_universal_axioms: usize,
    pub named_universal_source_inactive_axioms: usize,
    pub named_universal_source_active_axioms: usize,
    pub named_universal_active_redundant_axioms: usize,
    pub nominal_individuals_isolated: bool,
    pub nominal_enumerations_disjoint: bool,
    pub nominal_enumerations_independent: bool,
    pub abox_closed: bool,
    pub union_roles_edge_inactive: bool,
    pub universal_roles_edge_inactive: bool,
    pub universal_sources_edge_inactive: bool,
    pub named_universals_redundant: bool,
    pub supported_residue: bool,
    pub certified: bool,
}

fn nominal_enumeration(concept: &Concept) -> Option<BTreeSet<IndividualName>> {
    match concept {
        Concept::Nominal(individual) => Some(BTreeSet::from([*individual])),
        Concept::Or(parts) => parts
            .iter()
            .map(|part| match part {
                Concept::Nominal(individual) => Some(*individual),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

fn singleton_nominal(concept: &Concept) -> Option<IndividualName> {
    match concept {
        Concept::Nominal(individual) => Some(*individual),
        Concept::Or(parts) if parts.len() == 1 => singleton_nominal(&parts[0]),
        _ => None,
    }
}

fn named_nominal_enumeration(parts: &[Concept]) -> Option<(ConceptName, BTreeSet<IndividualName>)> {
    if parts.len() != 2 {
        return None;
    }
    match (&parts[0], &parts[1]) {
        (Concept::Named(name), enumeration) | (enumeration, Concept::Named(name)) => {
            nominal_enumeration(enumeration).map(|individuals| (*name, individuals))
        }
        _ => None,
    }
}

fn collect_edge_generating_roles(concept: &Concept, active: &mut FxSet<RoleName>) {
    match concept {
        Concept::Exists(role, filler) | Concept::AtLeast(1.., role, filler) => {
            if let Some(name) = role.name() {
                active.insert(name);
            }
            collect_edge_generating_roles(filler, active);
        }
        Concept::HasSelf(role) => {
            if let Some(name) = role.name() {
                active.insert(name);
            }
        }
        Concept::Not(inner) | Concept::Forall(_, inner) | Concept::AtMost(_, _, inner) => {
            collect_edge_generating_roles(inner, active);
        }
        Concept::And(parts) | Concept::Or(parts) => {
            for part in parts {
                collect_edge_generating_roles(part, active);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::AtLeast(0, _, _)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

fn role_is_active(role: Role, active: &FxSet<RoleName>) -> bool {
    role.name().is_none_or(|name| active.contains(&name))
}

fn activate_role(role: Role, active: &mut FxSet<RoleName>) -> bool {
    role.name().is_some_and(|name| active.insert(name))
}

fn active_edge_roles_ignoring(
    ontology: &Ontology,
    ignored_axioms: &BTreeSet<AxiomId>,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<FxSet<RoleName>, crate::cancel::Cancelled> {
    let mut active = FxSet::default();
    for (id, axiom) in ontology.axioms() {
        check_cancel(cancel)?;
        if ignored_axioms.contains(&id) {
            continue;
        }
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => {
                collect_edge_generating_roles(lhs, &mut active);
                collect_edge_generating_roles(rhs, &mut active);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                for part in parts {
                    collect_edge_generating_roles(part, &mut active);
                }
            }
            Axiom::ObjectPropertyDomain(_, concept)
            | Axiom::ObjectPropertyRange(_, concept)
            | Axiom::ClassAssertion(concept, _)
            | Axiom::DataPropertyDomain(_, concept) => {
                collect_edge_generating_roles(concept, &mut active);
            }
            Axiom::ObjectPropertyAssertion(role, _, _) | Axiom::ReflexiveObjectProperty(role) => {
                if let Some(name) = role.name() {
                    active.insert(name);
                }
            }
            _ => {}
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (_, axiom) in ontology.axioms() {
            check_cancel(cancel)?;
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                    if role_is_active(*lhs, &active) {
                        changed |= activate_role(*rhs, &mut active);
                    }
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
                    if chain.iter().all(|role| role_is_active(*role, &active)) {
                        changed |= activate_role(*rhs, &mut active);
                    }
                }
                Axiom::EquivalentObjectProperties(roles) => {
                    if roles.iter().any(|role| role_is_active(*role, &active)) {
                        for role in roles {
                            changed |= activate_role(*role, &mut active);
                        }
                    }
                }
                Axiom::InverseObjectProperties(left, right) => {
                    if role_is_active(*left, &active) || role_is_active(*right, &active) {
                        changed |= activate_role(*left, &mut active);
                        changed |= activate_role(*right, &mut active);
                    }
                }
                _ => {}
            }
        }
    }
    Ok(active)
}

fn union_roles_edge_inactive_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<bool, crate::cancel::Cancelled> {
    let mut ignored_axioms = BTreeSet::new();
    let mut union_roles = FxSet::default();
    for (id, axiom) in ontology.axioms() {
        check_cancel(cancel)?;
        let ignored = match axiom {
            Axiom::EquivalentClasses(parts) => named_nominal_enumeration(parts).is_some(),
            Axiom::DifferentIndividuals(_) => true,
            Axiom::ObjectPropertyDomain(Role::Atomic(role), Concept::Or(_))
            | Axiom::ObjectPropertyRange(Role::Atomic(role), Concept::Or(_)) => {
                union_roles.insert(*role);
                true
            }
            Axiom::SubClassOf(Concept::Named(_), Concept::Forall(Role::Atomic(_), filler)) => {
                matches!(filler.as_ref(), Concept::Named(_))
            }
            _ => false,
        };
        if ignored {
            ignored_axioms.insert(id);
        }
    }
    if union_roles.is_empty() {
        return Ok(true);
    }
    let active = active_edge_roles_ignoring(ontology, &ignored_axioms, cancel)?;
    Ok(union_roles.is_disjoint(&active))
}

/// Sufficient, deliberately narrow certificate that the non-Horn residue
/// cannot change the named-class taxonomy of a consistent ontology.
///
/// It admits only isolated named nominal enumerations / inequalities and
/// union-valued role domains/ranges and named universal restrictions that
/// cannot fire in the closed Horn projection. The latter requires either an
/// edge-inactive role, no required edge source classified under the universal
/// LHS, or an exact proof that the universal is already redundant. Isolated
/// enumerations can only require their named classes to be non-empty; after a
/// full-source consistency check, disjoint-union model extension preserves all
/// named TBox countermodels. An edge-inactive role can be interpreted empty,
/// making its union domain/range axiom vacuous.
#[must_use]
pub fn taxonomy_inert_residue_report(ontology: &Ontology) -> TaxonomyInertResidueReport {
    taxonomy_inert_residue_report_with_cancel(ontology, None).expect("uncancellable")
}

fn taxonomy_inert_residue_report_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<TaxonomyInertResidueReport, crate::cancel::Cancelled> {
    check_cancel(cancel)?;
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut report = TaxonomyInertResidueReport::default();
    let mut allowed_residue: BTreeSet<AxiomId> = BTreeSet::new();
    let mut isolated_individuals: FxSet<IndividualName> = FxSet::default();
    let mut enumerations: Vec<(ConceptName, BTreeSet<IndividualName>)> = Vec::new();
    let mut union_roles: FxSet<RoleName> = FxSet::default();
    let mut universal_roles: FxSet<RoleName> = FxSet::default();
    let mut named_universals: Vec<(ConceptName, RoleName, ConceptName)> = Vec::new();
    report.supported_residue = true;

    for (id, axiom) in ontology.axioms() {
        check_cancel(cancel)?;
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            continue;
        }
        report.residue_axioms += 1;
        let supported = match axiom {
            Axiom::EquivalentClasses(parts) => {
                if let Some((name, individuals)) = named_nominal_enumeration(parts) {
                    report.nominal_enumerations += 1;
                    isolated_individuals.extend(individuals.iter().copied());
                    enumerations.push((name, individuals));
                    true
                } else {
                    false
                }
            }
            Axiom::DifferentIndividuals(individuals) => {
                report.different_individual_axioms += 1;
                isolated_individuals.extend(individuals.iter().copied());
                true
            }
            Axiom::ObjectPropertyDomain(Role::Atomic(role), Concept::Or(_))
            | Axiom::ObjectPropertyRange(Role::Atomic(role), Concept::Or(_)) => {
                report.union_domain_range_axioms += 1;
                union_roles.insert(*role);
                true
            }
            Axiom::SubClassOf(Concept::Named(lhs), Concept::Forall(Role::Atomic(role), filler))
                if matches!(filler.as_ref(), Concept::Named(_)) =>
            {
                report.named_universal_axioms += 1;
                universal_roles.insert(*role);
                let Concept::Named(filler) = filler.as_ref() else {
                    unreachable!("guarded named universal filler")
                };
                named_universals.push((*lhs, *role, *filler));
                true
            }
            _ => false,
        };
        if supported {
            allowed_residue.insert(id);
        } else {
            report.supported_residue = false;
        }
    }
    if report.residue_axioms == 0 {
        report.supported_residue = false;
    }

    report.nominal_enumerations_disjoint = true;
    let mut enumeration_names: FxSet<ConceptName> = FxSet::default();
    for (index, (name, individuals)) in enumerations.iter().enumerate() {
        if !enumeration_names.insert(*name)
            || enumerations[index + 1..]
                .iter()
                .any(|(_, other)| !individuals.is_disjoint(other))
        {
            report.nominal_enumerations_disjoint = false;
            break;
        }
    }

    // Two finite enumerations connected by the Horn projection can acquire a
    // reverse inclusion from cardinality alone (e.g. two singleton classes
    // with E1 ⊑ E2 become equivalent). Reject every such dependency. The SHIF
    // saturation gives the complete transitive relation for this projection,
    // including non-syntactic domain/range and existential consequences.
    report.nominal_enumerations_independent = true;
    if enumerations.len() > 1 {
        let projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        let Some((supers, _)) = crate::el::classify_s_map_with_cancel(&projection, cancel) else {
            return Err(crate::cancel::Cancelled);
        };
        'outer: for (name, _) in &enumerations {
            let index = name.as_u32() as usize;
            for (other, _) in &enumerations {
                if name != other && supers.get(index).is_some_and(|row| row.contains(other)) {
                    report.nominal_enumerations_independent = false;
                    break 'outer;
                }
            }
        }
    }

    report.nominal_individuals_isolated = true;
    report.abox_closed = true;
    if !isolated_individuals.is_empty() {
        for (id, axiom) in ontology.axioms() {
            check_cancel(cancel)?;
            if allowed_residue.contains(&id) {
                continue;
            }
            if matches!(
                axiom,
                Axiom::ClassAssertion(..)
                    | Axiom::ObjectPropertyAssertion(..)
                    | Axiom::NegativeObjectPropertyAssertion(..)
                    | Axiom::SameIndividual(..)
                    | Axiom::DataPropertyAssertion(..)
                    | Axiom::NegativeDataPropertyAssertion(..)
            ) {
                report.abox_closed = false;
            }
            let mut signature = Signature::new();
            signature.extend_with_axiom(axiom);
            if signature
                .individuals
                .iter()
                .any(|individual| isolated_individuals.contains(individual))
            {
                report.nominal_individuals_isolated = false;
                break;
            }
        }
    }

    let active = active_edge_roles_ignoring(ontology, &allowed_residue, cancel)?;
    report.union_roles_edge_inactive = union_roles.is_disjoint(&active);
    report.universal_roles_edge_inactive = universal_roles.is_disjoint(&active);
    report.universal_sources_edge_inactive = named_universals.is_empty();
    report.named_universals_redundant = named_universals.is_empty();
    if report.universal_roles_edge_inactive {
        report.named_universal_source_inactive_axioms = named_universals.len();
    }
    if !named_universals.is_empty() && !report.universal_roles_edge_inactive {
        let projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        let Some((supers, _, edge_sources)) =
            crate::el::classify_s_edge_sources_with_cancel(&projection, cancel)
        else {
            return Err(crate::cancel::Cancelled);
        };
        let active_named_universals: Vec<(ConceptName, RoleName, ConceptName)> = named_universals
            .iter()
            .copied()
            .filter(|(lhs, role, _)| {
                supers.iter().enumerate().any(|(raw, row)| {
                    let source = ConceptName::from_raw(raw as u32);
                    row.contains(lhs) && edge_sources.contains(&(*role, source))
                })
            })
            .collect();
        report.named_universal_source_active_axioms = active_named_universals.len();
        report.named_universal_source_inactive_axioms =
            named_universals.len() - report.named_universal_source_active_axioms;
        report.universal_sources_edge_inactive = report.named_universal_source_active_axioms == 0;
        if !report.universal_sources_edge_inactive {
            // The diagnostic projection retains named universals for the
            // sound source-local join. Redundancy must be checked against a
            // projection with those candidate axioms removed; otherwise each
            // universal would prove itself and unsoundly certify active
            // residue.
            let mut redundancy_projection = Ontology::with_interner(projection.interner().clone());
            for (_, axiom) in projection.axioms() {
                check_cancel(cancel)?;
                if !matches!(axiom, Axiom::SubClassOf(_, Concept::Forall(_, _))) {
                    redundancy_projection.add_axiom(axiom.clone());
                }
            }
            if let Ok(session) =
                crate::services::ReasonerSession::from_ontology(redundancy_projection)
            {
                report.named_universals_redundant = true;
                for &(lhs, role, filler) in &active_named_universals {
                    check_cancel(cancel)?;
                    let sub = Concept::named(lhs);
                    let sup = Concept::forall(Role::Atomic(role), Concept::named(filler));
                    let verdict = match cancel {
                        Some(token) => session.is_subsumed_by_with_cancel(&sub, &sup, token),
                        None => session.is_subsumed_by(&sub, &sup),
                    };
                    if matches!(verdict, Ok(SubsumptionResult::Subsumed)) {
                        report.named_universal_active_redundant_axioms += 1;
                    } else {
                        report.named_universals_redundant = false;
                    }
                }
            }
        }
    }
    report.certified = report.supported_residue
        && report.nominal_individuals_isolated
        && report.nominal_enumerations_disjoint
        && report.nominal_enumerations_independent
        && report.abox_closed
        && report.union_roles_edge_inactive
        && (report.universal_roles_edge_inactive
            || report.universal_sources_edge_inactive
            || report.named_universals_redundant);
    Ok(report)
}

/// Classify `ontology` by Horn-SHIF forward consequence saturation.
///
/// Delegates to the EL completion engine ([`crate::el::classify`]),
/// which has been extended with these sound SHIF consequence rules:
/// - role **range**, forward (via a fresh-filler rewrite in
///   `normalize`: `∃r.B` with `range(r) ⊑ Rc` becomes `∃r.F`, `F ⊑ B`,
///   `F ⊑ Rc`),
/// - role **domain** (`X` with an `r`-successor ⟹ `X ⊑ domain(r)`),
/// - the sound **inverse rule** (range-via-inverse: `b ∈ R(r,X)` with
///   `r ≡ s⁻` and `range(s) ⊑ Rc` ⟹ `Rc ∈ S(X)`).
///
/// This bypasses the EL-only profile gate, admitting SHIF-shaped
/// ontologies whose inverse/complex-role interaction passes
/// [`horn_completion_safe`]. Constructs not yet handled by the saturation —
/// `∃r⁻.B` existentials, functional-role unification, and the non-Horn
/// residue — are skipped SOUNDLY (an axiom drop can only lose a
/// subsumption, never invent one). Sources that need edge-local inverse
/// predecessor contexts are routed to the complete tableau until the
/// saturation can represent those contexts directly.
pub fn classify(ontology: &Ontology) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let (in_fragment, total) = shif_horn_fraction(ontology);
    if in_fragment != total
        || crate::builtins::blocks_horn_shif(ontology)
        || !horn_completion_safe(ontology)
    {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "ontology is outside the supported Horn-SHIF classification fragment".to_owned(),
        ));
    }
    Ok(classify_validated(ontology))
}

/// Classify only the Horn-SHIF projection of `ontology` for differential
/// diagnostics. This is sound but generally incomplete for the source
/// ontology and must not be used as a production verdict. It exists to
/// measure whether a small residue changes the named taxonomy before a
/// complete coupling strategy is implemented.
pub fn classify_horn_projection_diagnostic(
    ontology: &Ontology,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    // Dense inverse vocabularies can contain a small, active complex-role
    // cone even when the global contextual-provenance cutoff is exceeded.
    // Keep the diagnostic a sound lower bound, but replace every row that can
    // observe that cone from exact bottom-locality modules when the existing
    // fail-closed caps admit it. This also exposes correction admission
    // telemetry on real sources without changing production dispatch.
    if let Some(corrected) = classify_unsafe_horn_corrected_opt_with_cancel(
        &projection,
        module_axiom_cap(ontology.axioms().count()),
        None,
    )
    .expect("uncancellable Horn projection correction")
    {
        return Ok(corrected);
    }
    Ok(classify_validated(&projection))
}

/// Sound source-local refinement of the diagnostic Horn projection.
///
/// Each requested row is evaluated inside the union of its exact bottom
/// locality modules. The local diagnostic remains a sound lower bound, and
/// every mapped-back inclusion is therefore a source entailment. Replaying
/// those inclusions through the global Horn projection can recover downstream
/// rows without retaining contextual inverse provenance for unrelated roots.
pub fn classify_horn_projection_rows_diagnostic(
    ontology: &Ontology,
    roots: &[ConceptName],
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let public_count = ontology.interner().concept_count();
    if roots
        .iter()
        .any(|root| root.as_u32() as usize >= public_count)
    {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "projection repair root is outside the source concept vocabulary".to_owned(),
        ));
    }
    let extractor = IndexedLocalityExtractor::new(ontology);
    let union_axioms: BTreeSet<AxiomId> = roots
        .par_iter()
        .flat_map_iter(|root| extractor.extract(ontology, *root).axioms.into_iter())
        .collect();
    tracing::debug!(
        target: "sroiq::shif",
        repair_roots = roots.len(),
        repair_union_axioms = union_axioms.len(),
        "source-local Horn projection repair module"
    );
    if union_axioms.is_empty() {
        return classify_horn_projection_diagnostic(ontology);
    }
    let local = reinterned_module(
        ontology,
        &Module {
            axioms: union_axioms,
            signature: Signature::new(),
        },
    );
    tracing::debug!(
        target: "sroiq::shif",
        local_axioms = local.len(),
        local_concepts = local.interner().concept_count(),
        local_roles = local.interner().role_count(),
        "re-interned source-local Horn projection repair module"
    );
    let local_hierarchy = classify_horn_projection_diagnostic(&local)?;
    let exact = ModuleResult::from_reinterned(
        &local_hierarchy,
        local.interner(),
        ontology.interner(),
        public_count,
    );

    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    for root in roots {
        if let Some(supers) = exact.supers.get(root) {
            for &sup in supers {
                if sup != *root {
                    projection.add_axiom(Axiom::SubClassOf(
                        Concept::named(*root),
                        Concept::named(sup),
                    ));
                }
            }
        }
        if exact.unsat.contains(root) {
            projection.add_axiom(Axiom::SubClassOf(Concept::named(*root), Concept::Bottom));
        }
    }
    Ok(classify_validated(&projection))
}

/// Sound row-local repair using only modules whose discarded residue is
/// independently projection-certified. Each distinct bottom-locality module
/// is re-interned, its Horn projection is saturated with contextual provenance
/// enabled for every normalized node, and only the requested source rows are
/// mapped back. This remains diagnostic until every residue-tainted row is
/// certified; uncertified rows stay at the ordinary sound projection lower
/// bound.
pub fn classify_horn_projection_certified_rows_diagnostic(
    ontology: &Ontology,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let public_count = ontology.interner().concept_count();
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let total_residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(_, axiom)| !axiom_in_fragment(axiom, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    let projected_named_unions = projected_named_union_residue(ontology, &total_residue);
    let hard_residue: BTreeSet<AxiomId> = total_residue
        .difference(&projected_named_unions)
        .copied()
        .collect();
    if hard_residue.is_empty() {
        return classify_horn_projection_diagnostic(ontology);
    }

    let candidates = residue_taint_candidates(ontology, &hard_residue, public_count);
    let extractor = IndexedLocalityExtractor::new(ontology);
    let tainted: Vec<(ConceptName, Module)> = candidates
        .par_iter()
        .filter_map(|&root| {
            let module = extractor.extract(ontology, root);
            (!module.axioms.is_disjoint(&hard_residue)).then_some((root, module))
        })
        .collect();
    let mut modules: BTreeMap<BTreeSet<AxiomId>, Vec<ConceptName>> = BTreeMap::new();
    for (root, module) in tainted {
        modules.entry(module.axioms).or_default().push(root);
    }

    let tainted_rows: usize = modules.values().map(Vec::len).sum();
    let repaired: Vec<(Vec<ConceptName>, ModuleResult)> = modules
        .into_par_iter()
        .filter_map(|(axioms, roots)| {
            let module = Module {
                axioms,
                signature: Signature::new(),
            };
            let local = reinterned_module(ontology, &module);
            if !sound_projection_certificate_report(&local).certified {
                return None;
            }
            let mut local_projection = in_fragment_projection(&local);
            refine_projected_union_cases(&mut local_projection, &local, None)
                .expect("uncancellable local union refinement");
            let hierarchy = crate::el::classify_validated_with_full_contextual(&local_projection);
            let result = ModuleResult::from_reinterned(
                &hierarchy,
                local_projection.interner(),
                ontology.interner(),
                public_count,
            );
            Some((roots, result))
        })
        .collect();

    let repaired_rows: usize = repaired.iter().map(|(roots, _)| roots.len()).sum();
    tracing::debug!(
        target: "sroiq::shif",
        tainted_rows,
        repaired_rows,
        repaired_module_fingerprints = repaired.len(),
        "certified row-local contextual projection repair"
    );
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    for (roots, result) in repaired {
        for root in roots {
            if let Some(supers) = result.supers.get(&root) {
                for &sup in supers {
                    if root != sup {
                        projection.add_axiom(Axiom::SubClassOf(
                            Concept::named(root),
                            Concept::named(sup),
                        ));
                    }
                }
            }
            if result.unsat.contains(&root) {
                projection.add_axiom(Axiom::SubClassOf(Concept::named(root), Concept::Bottom));
            }
        }
    }
    Ok(classify_validated(&projection))
}

/// Sound diagnostic projection with contextual inverse/chain provenance
/// retained only for the requested named source rows.
///
/// Unlike [`classify_horn_projection_rows_diagnostic`], this executes against
/// the global Horn projection and therefore avoids locality extraction and
/// re-interning. The allowlist bounds contextual path state without weakening
/// ordinary global Horn consequences.
pub fn classify_horn_projection_contextual_rows_diagnostic(
    ontology: &Ontology,
    roots: &[ConceptName],
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let public_count = ontology.interner().concept_count();
    if roots
        .iter()
        .any(|root| root.as_u32() as usize >= public_count)
    {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "projection contextual root is outside the source concept vocabulary".to_owned(),
        ));
    }
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    Ok(crate::el::classify_validated_with_contextual_sources(
        &projection,
        roots,
    ))
}

fn contextual_support_roots_with_cancel(
    projection: &Ontology,
    roots: &[ConceptName],
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Vec<ConceptName>, crate::cancel::Cancelled> {
    let unsafe_roles = horn_completion_unsafe_roles(projection);
    let Some((_, _, edges)) = crate::el::classify_s_edges_with_cancel(projection, cancel) else {
        return Err(crate::cancel::Cancelled);
    };
    let mut outgoing: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
    for (role, source, target) in edges {
        if unsafe_roles.contains(&role) {
            outgoing.entry(source).or_default().push(target);
        }
    }
    let mut support: FxSet<ConceptName> = roots.iter().copied().collect();
    let mut queue: VecDeque<ConceptName> = roots.iter().copied().collect();
    while let Some(source) = queue.pop_front() {
        if let Some(targets) = outgoing.get(&source) {
            for &target in targets {
                if support.insert(target) {
                    queue.push_back(target);
                }
            }
        }
    }
    let mut support: Vec<ConceptName> = support.into_iter().collect();
    support.sort_unstable();
    Ok(support)
}

fn contextual_support_roots(projection: &Ontology, roots: &[ConceptName]) -> Vec<ConceptName> {
    contextual_support_roots_with_cancel(projection, roots, None)
        .expect("uncancellable support saturation")
}

/// Source-scoped contextual diagnostic expanded through canonical successors
/// on inverse/complex roles. Contextual facts needed by a queried root can be
/// derived first in one of its canonical filler rows; this bounded graph walk
/// admits those support rows without enabling provenance for unrelated role
/// components.
pub fn classify_horn_projection_contextual_support_diagnostic(
    ontology: &Ontology,
    roots: &[ConceptName],
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let public_count = ontology.interner().concept_count();
    if roots
        .iter()
        .any(|root| root.as_u32() as usize >= public_count)
    {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "projection contextual root is outside the source concept vocabulary".to_owned(),
        ));
    }
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    let support = contextual_support_roots(&projection, roots);
    tracing::debug!(
        target: "sroiq::shif",
        requested_roots = roots.len(),
        contextual_support_roots = support.len(),
        "canonical unsafe-role contextual support closure"
    );
    Ok(crate::el::classify_validated_with_contextual_sources(
        &projection,
        &support,
    ))
}

const EXACT_CONTEXTUAL_ROW_MODULE_AXIOM_CAP: usize = 16_384;
const EXACT_CONTEXTUAL_ROW_MODULE_CONCEPT_CAP: usize = 8_192;
const EXACT_CONTEXTUAL_MODULE_CACHE_CAP: usize = 4;

#[derive(Clone, Debug, Default)]
struct ExactContextualModuleResult {
    concepts: BTreeSet<ConceptName>,
    unsatisfiable: BTreeSet<ConceptName>,
    successors: BTreeMap<ConceptName, Vec<ConceptName>>,
}

impl ExactContextualModuleResult {
    fn from_hierarchy(hierarchy: &ClassHierarchy, local: &Ontology, source: &Ontology) -> Self {
        let to_source = |name: ConceptName| {
            local
                .interner()
                .resolve_concept(name)
                .and_then(|iri| source.interner().get_concept(iri))
        };
        let concepts = (0..local.interner().concept_count())
            .filter_map(|raw| to_source(ConceptName::from_raw(raw as u32)))
            .collect();
        let unsatisfiable = hierarchy
            .unsatisfiable
            .iter()
            .filter_map(|&name| to_source(name))
            .collect();
        let mut successors: BTreeMap<ConceptName, Vec<ConceptName>> = BTreeMap::new();
        for &(left, right) in &hierarchy.direct_subsumptions {
            if let (Some(left), Some(right)) = (to_source(left), to_source(right)) {
                successors.entry(left).or_default().push(right);
            }
        }
        for class in &hierarchy.equivalence_classes {
            let source_class: Vec<_> = class.iter().filter_map(|&name| to_source(name)).collect();
            for &left in &source_class {
                successors
                    .entry(left)
                    .or_default()
                    .extend(source_class.iter().copied().filter(|&right| left != right));
            }
        }
        for row in successors.values_mut() {
            row.sort_unstable();
            row.dedup();
        }
        Self {
            concepts,
            unsatisfiable,
            successors,
        }
    }

    fn decide(&self, sub: ConceptName, sup: ConceptName) -> SubsumptionResult {
        if sub == sup || self.unsatisfiable.contains(&sub) {
            return SubsumptionResult::Subsumed;
        }
        let mut seen = BTreeSet::new();
        let mut pending = vec![sub];
        while let Some(current) = pending.pop() {
            if current == sup {
                return SubsumptionResult::Subsumed;
            }
            if seen.insert(current)
                && let Some(next) = self.successors.get(&current)
            {
                pending.extend(next.iter().copied());
            }
        }
        SubsumptionResult::NotSubsumed
    }
}

/// Per-classification cache for exact locality modules. The full sorted axiom
/// ID vector is the key, so cache reuse never depends on a collision-prone
/// digest. Four entries cover the repeated large-module families seen in
/// GALEN while keeping retained hierarchies explicitly bounded.
#[derive(Debug, Default)]
pub(crate) struct ExactContextualModuleCache {
    entries: VecDeque<(Vec<AxiomId>, ExactContextualModuleResult)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ExactContextualDecision {
    pub verdict: SubsumptionResult,
    pub cache_hit: bool,
}

impl ExactContextualModuleCache {
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// A cached hierarchy can only be a useful fast path when the query
    /// touches a concept retained by at least one certified module. Returning
    /// `false` is deliberately only an optimization decision: the caller
    /// falls through to the ordinary candidate/tableau path, so isolated
    /// names that would happen to extract the same axiom key remain sound.
    fn may_decide(&self, sub: ConceptName, sup: ConceptName) -> bool {
        self.entries
            .iter()
            .any(|(_, result)| result.concepts.contains(&sub) || result.concepts.contains(&sup))
    }

    fn decide(
        &self,
        key: &[AxiomId],
        sub: ConceptName,
        sup: ConceptName,
    ) -> Option<SubsumptionResult> {
        self.entries
            .iter()
            .find(|(candidate, _)| candidate.as_slice() == key)
            .map(|(_, result)| result.decide(sub, sup))
    }

    fn insert(&mut self, key: Vec<AxiomId>, result: ExactContextualModuleResult) {
        if self.entries.iter().any(|(candidate, _)| candidate == &key) {
            return;
        }
        if self.entries.len() == EXACT_CONTEXTUAL_MODULE_CACHE_CAP {
            self.entries.pop_front();
        }
        self.entries.push_back((key, result));
    }
}

/// Query only already-certified module hierarchies. Queries disjoint from all
/// cached module concepts bypass locality extraction entirely. A plausible
/// miss performs extraction but never starts completion and never consumes an
/// exact-row attempt; callers can therefore place it before speculative model
/// search without making unrelated taxonomy regions pay the extraction cost.
pub(crate) fn cached_exact_contextual_named_subsumption_opt_with_cancel(
    ontology: &Ontology,
    sub: ConceptName,
    sup: ConceptName,
    cache: &std::sync::Mutex<ExactContextualModuleCache>,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<SubsumptionResult>, crate::cancel::Cancelled> {
    check_cancel(cancel)?;
    let plausible = {
        let cache = cache
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        !cache.is_empty() && cache.may_decide(sub, sup)
    };
    if !plausible {
        return Ok(None);
    }
    if ontology.interner().resolve_concept(sub).is_none()
        || ontology.interner().resolve_concept(sup).is_none()
    {
        return Ok(None);
    }
    let signature = Signature::new().with_concept(sub).with_concept(sup);
    let module =
        crate::locality::extract_module_with_check(ontology, signature, || check_cancel(cancel))?;
    if module.axioms.len() > EXACT_CONTEXTUAL_ROW_MODULE_AXIOM_CAP
        || module.signature.concepts.len() > EXACT_CONTEXTUAL_ROW_MODULE_CONCEPT_CAP
    {
        return Ok(None);
    }
    let key: Vec<AxiomId> = module.axioms.iter().copied().collect();
    let verdict = cache
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .decide(&key, sub, sup);
    if let Some(verdict) = verdict {
        tracing::debug!(
            target: "sroiq::shif",
            module_axioms = module.axioms.len(),
            module_concepts = module.signature.concepts.len(),
            ?verdict,
            "reused exact contextual locality-module hierarchy before model search"
        );
    }
    Ok(verdict)
}

/// Decide one named subsumption from an exact, bounded Horn-SHIF locality
/// module.
///
/// The Horn completion's dense-schema guard exists solely because an
/// inverse/complex-role edge can need edge-local predecessor provenance.  We
/// discover the active origin/filler frontier without replaying it, then
/// resume the same fixpoint with only matched source rows admitted. Recursive
/// replay closes newly activated rows to a fixpoint, so large canonical
/// unsafe-role support closures do not require an arbitrary source-count cap
/// or a second full saturation. Edge-local filler records without a matching
/// origin remain inert bookkeeping: their ordinary local consequences have
/// already been applied, and there is no deferred predecessor join to replay.
/// The contextual frontier is deliberately restricted to the locality caps
/// below so its retained provenance cannot grow on the unrestricted source
/// ontology.
///
/// The bottom-locality module is extracted for both query names, so its answer
/// is equivalent to the source answer.  Explicit power-of-two caps bound the
/// otherwise dense completion state; exceeding any cap returns `None`.
#[cfg(test)]
pub(crate) fn exact_contextual_named_subsumption_opt_with_cancel(
    ontology: &Ontology,
    sub: ConceptName,
    sup: ConceptName,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<SubsumptionResult>, crate::cancel::Cancelled> {
    exact_contextual_named_subsumption_opt_with_cache_and_cancel(ontology, sub, sup, None, cancel)
        .map(|decision| decision.map(|decision| decision.verdict))
}

pub(crate) fn exact_contextual_named_subsumption_opt_with_cache_and_cancel(
    ontology: &Ontology,
    sub: ConceptName,
    sup: ConceptName,
    cache: Option<&std::sync::Mutex<ExactContextualModuleCache>>,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ExactContextualDecision>, crate::cancel::Cancelled> {
    check_cancel(cancel)?;
    let Some(sub_iri) = ontology.interner().resolve_concept(sub) else {
        return Ok(None);
    };
    let Some(sup_iri) = ontology.interner().resolve_concept(sup) else {
        return Ok(None);
    };
    let signature = Signature::new().with_concept(sub).with_concept(sup);
    let module =
        crate::locality::extract_module_with_check(ontology, signature, || check_cancel(cancel))?;
    if module.axioms.len() > EXACT_CONTEXTUAL_ROW_MODULE_AXIOM_CAP {
        tracing::debug!(
            target: "sroiq::shif",
            module_axioms = module.axioms.len(),
            cap = EXACT_CONTEXTUAL_ROW_MODULE_AXIOM_CAP,
            "exact contextual row declined at the module axiom cap"
        );
        return Ok(None);
    }
    if module.signature.concepts.len() > EXACT_CONTEXTUAL_ROW_MODULE_CONCEPT_CAP {
        tracing::debug!(
            target: "sroiq::shif",
            module_axioms = module.axioms.len(),
            module_concepts = module.signature.concepts.len(),
            cap = EXACT_CONTEXTUAL_ROW_MODULE_CONCEPT_CAP,
            "exact contextual row declined at the module concept cap"
        );
        return Ok(None);
    }
    let module_key: Option<Vec<AxiomId>> = cache
        .is_some()
        .then(|| module.axioms.iter().copied().collect());
    if let (Some(cache), Some(key)) = (cache, module_key.as_deref()) {
        let cached = cache
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .decide(key, sub, sup);
        if let Some(verdict) = cached {
            tracing::debug!(
                target: "sroiq::shif",
                module_axioms = module.axioms.len(),
                module_concepts = module.signature.concepts.len(),
                ?verdict,
                "reused exact contextual locality-module hierarchy"
            );
            return Ok(Some(ExactContextualDecision {
                verdict,
                cache_hit: true,
            }));
        }
    }
    check_cancel(cancel)?;
    let mut local = reinterned_module_with_check(ontology, &module, || check_cancel(cancel))?;
    // A locality module can legitimately contain no axiom mentioning one or
    // both query names.  Preserve the seed signature explicitly so the empty
    // module can still certify the exact open-world non-subsumption.
    local.interner_mut().intern_concept(sub_iri);
    local.interner_mut().intern_concept(sup_iri);
    if local.interner().concept_count() > EXACT_CONTEXTUAL_ROW_MODULE_CONCEPT_CAP {
        tracing::debug!(
            target: "sroiq::shif",
            module_axioms = local.len(),
            module_concepts = local.interner().concept_count(),
            cap = EXACT_CONTEXTUAL_ROW_MODULE_CONCEPT_CAP,
            "exact contextual row declined at the module concept cap"
        );
        return Ok(None);
    }
    if crate::builtins::blocks_horn_shif(&local) {
        tracing::debug!(
            target: "sroiq::shif",
            module_axioms = local.len(),
            module_concepts = local.interner().concept_count(),
            "exact contextual row declined because built-ins block Horn-SHIF completion"
        );
        return Ok(None);
    }
    let (in_fragment, total) = shif_horn_fraction(&local);
    if in_fragment != total {
        tracing::debug!(
            target: "sroiq::shif",
            module_axioms = local.len(),
            module_concepts = local.interner().concept_count(),
            in_fragment,
            total,
            "exact contextual row declined outside the Horn-SHIF fragment"
        );
        return Ok(None);
    }
    let hierarchy = if horn_completion_safe(&local) {
        classify_validated_with_cancel(&local, cancel)?
    } else {
        crate::el::classify_validated_with_resumed_contextual_probe_and_cancel(
            &local,
            &[],
            &[],
            cancel,
        )?
    };
    let result = ExactContextualModuleResult::from_hierarchy(&hierarchy, &local, ontology);
    let verdict = result.decide(sub, sup);
    if let (Some(cache), Some(key)) = (cache, module_key) {
        cache
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .insert(key, result);
    }
    tracing::debug!(
        target: "sroiq::shif",
        module_axioms = local.len(),
        module_concepts = local.interner().concept_count(),
        ?verdict,
        "exact frontier-contextual Horn-SHIF row decided subsumption"
    );
    Ok(Some(ExactContextualDecision {
        verdict,
        cache_hit: false,
    }))
}

/// Fully generic diagnostic: discover inverse/complex-role near misses, close
/// their canonical unsafe-role support graph, and retain contextual provenance
/// for that union in one global Horn saturation.
pub fn classify_horn_projection_auto_contextual_diagnostic(
    ontology: &Ontology,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let pairs = inverse_context_near_miss_pairs(ontology);
    let mut by_definition: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
    for &(root, defined) in &pairs {
        by_definition.entry(defined).or_default().insert(root);
    }
    let mut roots: Vec<ConceptName> = by_definition
        .values()
        .filter(|roots| roots.len() <= MAX_CONTEXTUAL_DEFINITION_CANDIDATES)
        .flat_map(|roots| roots.iter().copied())
        .collect();
    roots.sort_unstable();
    roots.dedup();
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    let support = contextual_support_roots(&projection, &roots);
    tracing::debug!(
        target: "sroiq::shif",
        discovered_roots = roots.len(),
        contextual_support_roots = support.len(),
        "automatic contextual support frontier"
    );
    Ok(crate::el::classify_validated_with_contextual_sources(
        &projection,
        &support,
    ))
}

/// Automatic diagnostic: a non-recursive provenance pass discovers edges
/// where an origin and edge-local filler can interact, then resumes the same
/// saturation with contextual replay scoped to those source rows.
pub fn classify_horn_projection_probe_contextual_diagnostic(
    ontology: &Ontology,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    let (cardinality_uppers, cardinality_generators) = named_cardinality_equality_plan(ontology);
    Ok(crate::el::classify_validated_with_resumed_contextual_probe(
        &projection,
        &cardinality_uppers,
        &cardinality_generators,
    ))
}

/// Diagnostic projection with row-local qualified-cardinality equality
/// consequences, but without contextual inverse provenance. This isolates the
/// taxonomy contribution of capacity-forced witness merging.
pub fn classify_horn_projection_cardinality_equalities_diagnostic(
    ontology: &Ontology,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None)
        .expect("uncancellable union refinement");
    let report = refine_projected_cardinality_equalities(&mut projection, ontology, None)
        .expect("uncancellable row-local cardinality equality refinement");
    tracing::debug!(
        target: "sroiq::shif",
        ?report,
        "row-local cardinality equality diagnostic"
    );
    Ok(crate::el::classify_validated(&projection))
}

pub(crate) fn classify_validated(ontology: &Ontology) -> ClassHierarchy {
    classify_validated_with_cancel(ontology, None).expect("uncancellable validated SHIF input")
}

pub(crate) fn classify_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::cancel::Cancelled> {
    crate::el::classify_validated_with_cancel(ontology, cancel)
}

/// A role usable by the Horn-SHIF saturation: **atomic only**. The `I`
/// of the implemented fragment is *declared* inverses — the
/// `InverseObjectProperties(r, s)` axiom feeds `prog.inverse` and the
/// range-via-inverse propagation. Syntactic `Role::Inverse` in any
/// engine-consumed position (existentials, role hierarchy, chains,
/// domain/range, transitivity) was previously ACCEPTED by this gate but
/// silently SKIPPED by the normaliser's atomic-only arms — a silently
/// incomplete hierarchy on the default classify path (evaluation §5.2).
/// Rejecting here routes such axioms to the residue coupling / tableau
/// instead.
pub fn is_role_in_shif(r: Role) -> bool {
    matches!(r, Role::Atomic(_))
}

/// A concept in the Horn-SHIF fragment: the EL constructors (`⊤`, `⊥`, named,
/// `⊓`, `∃r.C`) but with inverse roles allowed in existentials. Everything that
/// introduces nondeterminism or cardinality — `⊔`, `¬`, `∀`, `≤n`/`≥n`,
/// nominals, self, datatypes — is the tableau residue, NOT in-fragment.
pub fn is_concept_in_shif_horn(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Bottom | Concept::Named(_) => true,
        Concept::And(parts) => parts.iter().all(is_concept_in_shif_horn),
        Concept::Exists(r, inner) => is_role_in_shif(*r) && is_concept_in_shif_horn(inner),
        // Residue → tableau (not consequence-saturable here).
        Concept::Or(_)
        | Concept::Not(_)
        | Concept::Forall(_, _)
        | Concept::AtLeast(_, _, _)
        | Concept::AtMost(_, _, _)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

/// Is `axiom` handled by the Horn-SHIF consequence saturation? Extends
/// [`crate::profile::is_axiom_in_el`] with inverse-role usage and the
/// Inverse/Functional/InverseFunctional role axioms (the `I` + `F` of SHIF).
/// Axioms outside this are the residue routed to the tableau.
pub fn is_axiom_in_shif_horn(axiom: &Axiom) -> bool {
    match axiom {
        // `⊤`-LHS GCIs are lowered by `el::normalize` into `prog.top_subsumers`,
        // propagating to every seeded concept and individual in the completion.
        Axiom::SubClassOf(lhs, rhs) => {
            is_concept_in_shif_horn(lhs) && is_concept_in_shif_horn(rhs)
        }
        Axiom::EquivalentClasses(parts) => parts.iter().all(is_concept_in_shif_horn),
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            if *rhs == Role::Top {
                return true;
            }
            let lhs_ok = match lhs {
                SubRoleExpression::Role(r) => is_role_in_shif(*r),
                SubRoleExpression::Chain(rs) => rs.iter().all(|r| is_role_in_shif(*r)),
            };
            lhs_ok && is_role_in_shif(*rhs)
        }
        Axiom::EquivalentObjectProperties(rs) => rs.iter().all(|r| is_role_in_shif(*r)),
        Axiom::TransitiveObjectProperty(r) | Axiom::ReflexiveObjectProperty(r) => {
            is_role_in_shif(*r)
        }
        Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
            is_role_in_shif(*r) && is_concept_in_shif_horn(c)
        }
        // The SHIF additions over EL: inverse + functional roles.
        Axiom::InverseObjectProperties(a, b) => is_role_in_shif(*a) && is_role_in_shif(*b),
        // Symmetry is the Horn role inclusion `r⁻ ⊑ r` (equivalently
        // `r ≡ r⁻`). The EL/SHIF program lowers it to a self-inverse
        // declaration, so it is consequence-saturable rather than residue.
        Axiom::SymmetricObjectProperty(r) => is_role_in_shif(*r),
        Axiom::FunctionalObjectProperty(r) | Axiom::InverseFunctionalObjectProperty(r) => {
            is_role_in_shif(*r)
        }
        // DisjointClasses introduces `⊓ ⊑ ⊥` clash semantics — Horn-safe (the
        // saturation can record disjointness as a clash trigger).
        Axiom::DisjointClasses(parts) => parts.iter().all(is_concept_in_shif_horn),
        Axiom::ClassAssertion(c, _) => is_concept_in_shif_horn(c),
        Axiom::ObjectPropertyAssertion(r, _, _) => is_role_in_shif(*r),
        Axiom::SameIndividual(_) => true,
        // Residue: nondeterminism, asymmetry, negative/data assertions, keys.
        Axiom::DisjointObjectProperties(_)
        | Axiom::IrreflexiveObjectProperty(_)
        | Axiom::AsymmetricObjectProperty(_)
        | Axiom::NegativeObjectPropertyAssertion(_, _, _)
        | Axiom::DifferentIndividuals(_)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..)
        | Axiom::DatatypeDefinition(..)
        | Axiom::HasKey(..)
        | Axiom::DlSafeRule(..) => false,
    }
}

/// Admit the small ABox-only extension whose canonical completion is still
/// decided by the Horn-SHIF saturation. Universal assertions are edge-local
/// Horn rules on one named source node; unconstrained positive data assertions
/// extend the concrete interpretation independently after literal validation.
/// Every other residue remains fail-closed.
pub(crate) fn horn_abox_consistency_extension_admissible(ontology: &Ontology) -> bool {
    let mut has_data_assertions = false;
    for (_, axiom) in ontology.axioms() {
        if is_axiom_in_shif_horn(axiom) {
            continue;
        }
        match axiom {
            Axiom::ClassAssertion(Concept::Forall(Role::Atomic(_), filler), _)
                if matches!(filler.as_ref(), Concept::Named(_)) => {}
            Axiom::DataPropertyAssertion(..)
            | Axiom::DataPropertyRange(..)
            | Axiom::DataPropertyDomain(_, Concept::Named(_))
            | Axiom::FunctionalDataProperty(_) => has_data_assertions = true,
            _ => return false,
        }
    }
    !has_data_assertions || data_projection_report(ontology).certified_taxonomy_safe
}

/// The same deliberately closed ABox extension is taxonomy-inert once the
/// complete source ontology is known consistent.  Because every non-SHIF
/// axiom must be an assertion on a named individual, the residue cannot
/// constrain a fresh counterexample to a named-class subsumption.  In
/// particular, any nominal/has-value bridge from the TBox into those named
/// individuals is itself non-SHIF and makes the recognizer fail closed.
fn horn_abox_taxonomy_extension_admissible(ontology: &Ontology) -> bool {
    horn_abox_consistency_extension_admissible(ontology)
}

/// Build an equisatisfiable Horn source for the closed-enumeration pattern
/// emitted by several biomedical ontologies.  Every member of `E ≡ {a..n}`
/// must already be asserted as an `E`; `E` may then occur only as the source
/// of Horn inclusions (or in a disjointness guard).  Shrinking `E` to exactly
/// those named denotations preserves all retained axioms.  Explicit
/// inequalities are removable only when the nominal identity certificate
/// proves that no role/key/equality interaction can force a forbidden merge.
/// Inactive union domains/ranges and source-inactive universals are vacuous.
/// Any other occurrence or residue shape fails closed.
pub(crate) fn horn_nominal_consistency_projection(ontology: &Ontology) -> Option<Ontology> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut enumerations: BTreeMap<ConceptName, BTreeSet<IndividualName>> = BTreeMap::new();
    let mut different_individuals: FxSet<IndividualName> = FxSet::default();

    for (_, axiom) in ontology.axioms() {
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            continue;
        }
        match axiom {
            Axiom::EquivalentClasses(parts) => {
                let (name, individuals) = named_nominal_enumeration(parts)?;
                if individuals.is_empty() || enumerations.insert(name, individuals).is_some() {
                    return None;
                }
            }
            Axiom::DifferentIndividuals(individuals) => {
                different_individuals.extend(individuals.iter().copied());
            }
            Axiom::ObjectPropertyDomain(Role::Atomic(_), Concept::Or(_))
            | Axiom::ObjectPropertyRange(Role::Atomic(_), Concept::Or(_)) => {}
            Axiom::SubClassOf(Concept::Named(_), Concept::Forall(Role::Atomic(_), filler))
                if matches!(filler.as_ref(), Concept::Named(_)) => {}
            _ => return None,
        }
    }
    if enumerations.is_empty() {
        return None;
    }

    let inert = taxonomy_inert_residue_report(ontology);
    if !inert.nominal_enumerations_disjoint
        || !inert.nominal_enumerations_independent
        || !inert.union_roles_edge_inactive
        || inert.named_universal_source_active_axioms != 0
        || !positive_nominal_projection_report(ontology).certified_identity_safe
    {
        return None;
    }

    let enumeration_individuals: FxSet<IndividualName> = enumerations
        .values()
        .flat_map(|individuals| individuals.iter().copied())
        .collect();
    if !different_individuals.is_subset(&enumeration_individuals) {
        return None;
    }

    let enumeration_names: FxSet<ConceptName> = enumerations.keys().copied().collect();
    let mut asserted_members: FxMap<ConceptName, FxSet<IndividualName>> = FxMap::default();
    for (_, axiom) in ontology.axioms() {
        let mut signature = Signature::new();
        signature.extend_with_axiom(axiom);
        if !enumeration_names
            .iter()
            .any(|name| signature.has_concept(*name))
        {
            continue;
        }
        let allowed = match axiom {
            Axiom::EquivalentClasses(parts) => named_nominal_enumeration(parts)
                .is_some_and(|(name, members)| enumerations.get(&name) == Some(&members)),
            Axiom::ClassAssertion(Concept::Named(name), individual) => enumerations
                .get(name)
                .is_some_and(|members| members.contains(individual)),
            Axiom::SubClassOf(Concept::Named(name), rhs) if enumerations.contains_key(name) => {
                let mut rhs_signature = Signature::new();
                rhs_signature.extend_with_axiom(&Axiom::SubClassOf(rhs.clone(), Concept::Top));
                !enumeration_names
                    .iter()
                    .any(|candidate| rhs_signature.has_concept(*candidate))
            }
            Axiom::DisjointClasses(parts) => {
                parts.iter().all(|part| matches!(part, Concept::Named(_)))
            }
            _ => false,
        };
        if !allowed {
            return None;
        }
        if let Axiom::ClassAssertion(Concept::Named(name), individual) = axiom {
            asserted_members
                .entry(*name)
                .or_default()
                .insert(*individual);
        }
    }
    if enumerations.iter().any(|(name, members)| {
        asserted_members
            .get(name)
            .is_none_or(|asserted| !members.iter().all(|member| asserted.contains(member)))
    }) {
        return None;
    }

    let mut projection = Ontology::with_interner(ontology.interner().clone());
    for (_, axiom) in ontology.axioms() {
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            projection.add_axiom(axiom.clone());
        }
    }
    Some(projection)
}

/// `(in_fragment, total)` axiom counts — how much of `ontology` the Horn-SHIF
/// consequence saturation can handle directly (the rest is tableau residue).
/// A high fraction predicts a large classification speedup (the residue stays
/// tiny). Used by the staged build to validate the GALEN payoff before wiring
/// the rules.
#[must_use]
pub fn shif_horn_fraction(ontology: &Ontology) -> (usize, usize) {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut in_frag = 0usize;
    let mut total = 0usize;
    for (_, ax) in ontology.axioms() {
        total += 1;
        if axiom_in_fragment(ax, &no_inverse_ifp) {
            in_frag += 1;
        }
    }
    (in_frag, total)
}

fn collect_witness_roles(concept: &Concept, roles: &mut FxSet<RoleName>) {
    match concept {
        Concept::Exists(role, filler) | Concept::AtLeast(1.., role, filler) => {
            if let Some(role) = role.name() {
                roles.insert(role);
            }
            collect_witness_roles(filler, roles);
        }
        Concept::HasSelf(role) => {
            if let Some(role) = role.name() {
                roles.insert(role);
            }
        }
        Concept::Not(inner) | Concept::Forall(_, inner) | Concept::AtMost(_, _, inner) => {
            collect_witness_roles(inner, roles);
        }
        Concept::And(parts) | Concept::Or(parts) => {
            for part in parts {
                collect_witness_roles(part, roles);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..)
        | Concept::AtLeast(0, _, _) => {}
    }
}

/// Whether the current canonical-successor completion is complete for the
/// ontology's inverse/complex-role interaction.
///
/// A canonical `R(r, A) = B` edge means that every `A` has some `r` successor
/// of type `B`; it does *not* mean that every `B` has an inverse edge back to
/// every `A`.  Materialising that reverse edge would be unsound.  When both
/// sides of a declared inverse generate witnesses inside a role component that
/// also contains a chain or transitivity axiom, however, omitting the
/// edge-local inverse witness can lose named subsumptions. Sparse inverse
/// schemas are now completed by the contextual predecessor provenance in the
/// Horn saturation. Dense schemas retain the exact-module/tableau fallback so
/// provenance storage cannot become quadratic.
#[must_use]
pub fn horn_completion_safe(ontology: &Ontology) -> bool {
    horn_completion_unsafe_roles(ontology).is_empty()
        || sparse_contextual_inverse_completion_enabled(ontology)
}

fn sparse_contextual_inverse_completion_enabled(ontology: &Ontology) -> bool {
    let mut inverse_roles: FxSet<RoleName> = FxSet::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::InverseObjectProperties(left, right) => {
                if let Some(role) = left.name() {
                    inverse_roles.insert(role);
                }
                if let Some(role) = right.name() {
                    inverse_roles.insert(role);
                }
            }
            Axiom::SymmetricObjectProperty(role) => {
                if let Some(role) = role.name() {
                    inverse_roles.insert(role);
                }
            }
            _ => {}
        }
    }
    !inverse_roles.is_empty() && inverse_roles.len() <= crate::el::MAX_CONTEXTUAL_INVERSE_ROLES
}

/// Roles in an inverse-connected complex component for which the canonical
/// completion can lose edge-local predecessor consequences.
fn horn_completion_unsafe_roles(ontology: &Ontology) -> FxSet<RoleName> {
    let role_count = ontology.interner().role_count();
    if role_count == 0 {
        return FxSet::default();
    }
    let mut inverse_pairs = Vec::new();
    let mut sub_roles = Vec::new();
    let mut functional_roles: FxSet<RoleName> = FxSet::default();
    let mut inverse_functional_roles: FxSet<RoleName> = FxSet::default();
    let mut complex_roles: FxSet<RoleName> = FxSet::default();
    let mut witness_roles: FxSet<RoleName> = FxSet::default();

    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => {
                collect_witness_roles(lhs, &mut witness_roles);
                collect_witness_roles(rhs, &mut witness_roles);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                for part in parts {
                    collect_witness_roles(part, &mut witness_roles);
                }
            }
            Axiom::ClassAssertion(concept, _) => {
                collect_witness_roles(concept, &mut witness_roles);
            }
            Axiom::ObjectPropertyAssertion(role, _, _) => {
                if let Some(role) = role.name() {
                    witness_roles.insert(role);
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(left), right) => {
                if let (Some(left), Some(right)) = (left.name(), right.name()) {
                    sub_roles.push((left, right));
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), target) => {
                let Some(target) = target.name() else {
                    continue;
                };
                complex_roles.insert(target);
                for role in chain.iter().filter_map(|role| role.name()) {
                    complex_roles.insert(role);
                }
            }
            Axiom::EquivalentObjectProperties(roles) => {
                if let Some(first) = roles.iter().find_map(|role| role.name()) {
                    for role in roles.iter().filter_map(|role| role.name()) {
                        sub_roles.push((first, role));
                        sub_roles.push((role, first));
                    }
                }
            }
            Axiom::InverseObjectProperties(left, right) => {
                if let (Some(left), Some(right)) = (left.name(), right.name()) {
                    inverse_pairs.push((left, right));
                }
            }
            Axiom::TransitiveObjectProperty(role) => {
                if let Some(role) = role.name() {
                    complex_roles.insert(role);
                }
            }
            Axiom::FunctionalObjectProperty(role) => {
                if let Some(role) = role.name() {
                    functional_roles.insert(role);
                }
            }
            Axiom::InverseFunctionalObjectProperty(role) => {
                if let Some(role) = role.name() {
                    inverse_functional_roles.insert(role);
                }
            }
            _ => {}
        }
    }
    // An edge inherits complex behaviour only from its super-roles. Do not
    // collapse the undirected role component: GALEN's dense hierarchy places
    // many harmless inverse pairs in the same connected component as a chain,
    // although no edge of those pairs can participate in that chain.
    let mut changed = true;
    while changed {
        changed = false;
        for &(sub, sup) in &sub_roles {
            if complex_roles.contains(&sup) {
                changed |= complex_roles.insert(sub);
            }
        }
    }
    // IFP(r) is Functional(r^-). For every declared inverse partner, the
    // existing directional back-edge merge therefore covers the pair.
    for &(left, right) in &inverse_pairs {
        if inverse_functional_roles.contains(&left) {
            functional_roles.insert(right);
        }
        if inverse_functional_roles.contains(&right) {
            functional_roles.insert(left);
        }
    }
    // Functionality is inherited by sub-roles: r ⊑ f and Functional(f)
    // makes every r-successor pair subject to the same merge rule.
    let mut changed = true;
    while changed {
        changed = false;
        for &(sub, sup) in &sub_roles {
            if functional_roles.contains(&sup) {
                changed |= functional_roles.insert(sub);
            }
        }
    }
    let mut unsafe_roles: FxSet<RoleName> = FxSet::default();
    for (left, right) in inverse_pairs {
        if (complex_roles.contains(&left) || complex_roles.contains(&right))
            && witness_roles.contains(&left)
            && witness_roles.contains(&right)
            && !functional_roles.contains(&left)
            && !functional_roles.contains(&right)
        {
            tracing::debug!(
                target: "sroiq::shif",
                left = ontology.interner().resolve_role(left).unwrap_or("?"),
                right = ontology.interner().resolve_role(right).unwrap_or("?"),
                left_complex = complex_roles.contains(&left),
                right_complex = complex_roles.contains(&right),
                "non-functional inverse witness pair requires completion review"
            );
            unsafe_roles.insert(left);
            unsafe_roles.insert(right);
        }
    }
    unsafe_roles
}

/// `InverseFunctionalObjectProperty` roles with **no** declared
/// `InverseObjectProperties` partner. The saturation expresses `IFP(r)`
/// as `Functional(s)` for a declared inverse `s` (see the el normaliser);
/// without one the axiom is inexpressible there and must be treated as
/// residue rather than silently dropped (evaluation §5.2).
#[must_use]
pub fn ifp_roles_without_declared_inverse(ontology: &Ontology) -> FxSet<RoleName> {
    let mut ifp: FxSet<RoleName> = FxSet::default();
    let mut declared: FxSet<RoleName> = FxSet::default();
    for (_, ax) in ontology.axioms() {
        match ax {
            Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)) => {
                ifp.insert(*r);
            }
            Axiom::InverseObjectProperties(Role::Atomic(a), Role::Atomic(b)) => {
                declared.insert(*a);
                declared.insert(*b);
            }
            _ => {}
        }
    }
    ifp.retain(|r| !declared.contains(r));
    ifp
}

/// "Saturate once, probe only the residue" — the told-seeding slice of
/// the pay-as-you-go coupling (evaluation §4.2 / mega-review Phase 19):
/// run the Horn-SHIF saturation over the in-fragment PROJECTION of
/// `ontology` and return its closed named-subsumption pairs plus its
/// proven-unsatisfiable concepts. Sound to treat as probe-free verdicts:
/// the projection is a SUBSET of the axioms, so everything the (sound)
/// saturation derives is entailed by the full ontology. The SROIQ
/// classifier seeds `ToldFacts` with these, so the Horn core's
/// subsumptions never cost a tableau probe.
///
/// Empty when nothing is in-fragment (the saturation would derive
/// nothing) — the caller skips seeding.
/// Closed named-subsumption pairs + proven-unsatisfiable concepts.
pub(crate) type ToldSeed = (Vec<(ConceptName, ConceptName)>, Vec<ConceptName>);

#[cfg(test)]
pub(crate) fn horn_told_seed(ontology: &Ontology) -> ToldSeed {
    horn_told_seed_with_cancel(ontology, None).expect("uncancellable")
}

/// [`horn_told_seed`] with cooperative cancellation: `None` on cancel.
/// The session classifier overlaps this with its satisfiability sweep and
/// awaits both before subsumption queries. A source-model certificate can make
/// the sweep finish almost immediately; discarding the unfinished Horn facts
/// would then force avoidable tableau probes that may hit resource limits.
/// Both operations observe the caller's cancellation token. A partial Horn
/// saturation is discarded on cancellation and never published as a seed.
pub(crate) fn horn_told_seed_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Option<ToldSeed> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    if !ontology
        .axioms()
        .any(|(_, ax)| axiom_in_fragment(ax, &no_inverse_ifp))
    {
        return Some((Vec::new(), Vec::new()));
    }
    let in_frag = in_fragment_projection_with_cancel(ontology, cancel).ok()?;
    let n = ontology.interner().concept_count();
    let (s, unsat) = crate::el::classify_s_map_with_cancel(&in_frag, cancel)?;
    let mut pairs: Vec<(ConceptName, ConceptName)> = Vec::new();
    for (x_raw, supers) in s.iter().enumerate().take(n) {
        let x = ConceptName::from_raw(x_raw as u32);
        for &y in supers {
            // Skip self-edges and fresh auxiliary names minted by the
            // normaliser (ids ≥ the original interner count).
            if y != x && (y.as_u32() as usize) < n {
                pairs.push((x, y));
            }
        }
    }
    let unsat_named: Vec<ConceptName> = unsat
        .into_iter()
        .filter(|c| (c.as_u32() as usize) < n)
        .collect();
    Some((pairs, unsat_named))
}

/// Does `c` contain `⊤` anywhere? Used by the coupling's
/// global-residue guard.
fn concept_mentions_top(c: &Concept) -> bool {
    match c {
        Concept::Top => true,
        Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
        Concept::Not(inner) => concept_mentions_top(inner),
        Concept::And(parts) | Concept::Or(parts) => parts.iter().any(concept_mentions_top),
        Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => concept_mentions_top(inner),
    }
}

/// Does `ax` mention `⊤` in any concept position? Conservative
/// over-approximation of "this axiom's effect is global" for the
/// coupling's decline guard.
fn axiom_mentions_top_concept(ax: &Axiom) -> bool {
    match ax {
        Axiom::SubClassOf(a, b) => concept_mentions_top(a) || concept_mentions_top(b),
        Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
            parts.iter().any(concept_mentions_top)
        }
        Axiom::ObjectPropertyDomain(_, c)
        | Axiom::ObjectPropertyRange(_, c)
        | Axiom::ClassAssertion(c, _)
        | Axiom::DataPropertyDomain(_, c) => concept_mentions_top(c),
        Axiom::HasKey(c, _, _) => concept_mentions_top(c),
        _ => false,
    }
}

/// The whole-ontology fragment predicate: per-axiom shape membership
/// ([`is_axiom_in_shif_horn`]) refined by the cross-axiom IFP condition.
fn axiom_in_fragment(ax: &Axiom, no_inverse_ifp: &FxSet<RoleName>) -> bool {
    if let Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)) = ax
        && no_inverse_ifp.contains(r)
    {
        return false;
    }
    is_axiom_in_shif_horn(ax)
}

fn residue_shape(ax: &Axiom) -> &'static str {
    match ax {
        Axiom::SubClassOf(_, Concept::Exists(_, filler)) if singleton_nominal(filler).is_some() => {
            "SubClassOf(ObjectHasValue)"
        }
        Axiom::SubClassOf(_, Concept::Forall(Role::Atomic(_), filler)) => match filler.as_ref() {
            Concept::Named(_) => "SubClassOf(ObjectAllValuesFromNamed)",
            _ => "SubClassOf(ObjectAllValuesFromComplex)",
        },
        Axiom::SubClassOf(_, Concept::Forall(Role::Inverse(_), _)) => {
            "SubClassOf(InverseObjectAllValuesFrom)"
        }
        Axiom::SubClassOf(_, Concept::Forall(Role::Top, _)) => "SubClassOf(TopObjectAllValuesFrom)",
        Axiom::SubClassOf(_, Concept::AtLeast(_, _, _)) => "SubClassOf(ObjectMinCardinality)",
        Axiom::SubClassOf(_, Concept::AtMost(_, _, _)) => "SubClassOf(ObjectMaxCardinality)",
        Axiom::SubClassOf(_, Concept::And(parts))
            if parts
                .iter()
                .any(|part| matches!(part, Concept::AtLeast(..) | Concept::AtMost(..))) =>
        {
            "SubClassOf(ObjectExactCardinality)"
        }
        Axiom::SubClassOf(_, Concept::DataSomeValuesFrom(..)) => "SubClassOf(DataSomeValuesFrom)",
        Axiom::SubClassOf(_, Concept::DataAllValuesFrom(..)) => "SubClassOf(DataAllValuesFrom)",
        Axiom::SubClassOf(_, Concept::DataMinCardinality(..)) => "SubClassOf(DataMinCardinality)",
        Axiom::SubClassOf(_, Concept::DataMaxCardinality(..)) => "SubClassOf(DataMaxCardinality)",
        Axiom::EquivalentClasses(parts)
            if parts.len() == 2
                && matches!(
                    (&parts[0], &parts[1]),
                    (Concept::Named(_), Concept::Or(_)) | (Concept::Or(_), Concept::Named(_))
                ) =>
        {
            "EquivalentClasses(NamedUnion)"
        }
        Axiom::ClassAssertion(Concept::Nominal(_), _) => "ClassAssertion(ObjectOneOf)",
        Axiom::ObjectPropertyDomain(_, Concept::Or(_)) => "ObjectPropertyDomain(Union)",
        Axiom::ObjectPropertyRange(_, Concept::Or(_)) => "ObjectPropertyRange(Union)",
        _ => ax.kind(),
    }
}

/// Exact parsed-axiom inventory of the Horn-SHIF residue, grouped by stable
/// diagnostic shape. This is read-only profiling data; it does not imply that
/// any listed shape is taxonomy-inert or safe to dispatch through the Horn
/// classifier.
#[must_use]
pub fn horn_residue_shape_counts(ontology: &Ontology) -> Vec<(&'static str, usize)> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut counts: BTreeMap<&'static str, usize> = BTreeMap::new();
    for (_, axiom) in ontology.axioms() {
        if !axiom_in_fragment(axiom, &no_inverse_ifp) {
            *counts.entry(residue_shape(axiom)).or_default() += 1;
        }
    }
    counts.into_iter().collect()
}

/// First Horn-SHIF residue axiom for each diagnostic shape, sorted by shape.
/// This keeps profiling output compact while showing every unsupported family.
#[must_use]
pub fn horn_residue_shape_examples(ontology: &Ontology) -> Vec<(&'static str, String)> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut examples: BTreeMap<&'static str, String> = BTreeMap::new();
    for (_, axiom) in ontology.axioms() {
        if !axiom_in_fragment(axiom, &no_inverse_ifp) {
            examples
                .entry(residue_shape(axiom))
                .or_insert_with(|| format!("{axiom:?}"));
        }
    }
    examples.into_iter().collect()
}

/// Compact IRI-level examples of named universal residue whose LHS can occur
/// at a source with a required edge for the universal role in the closed sound
/// projection. These are the universals that cannot use the source-inactivity
/// certificate and therefore deserve the next exact/redundancy analysis.
#[must_use]
pub fn active_named_universal_residue_examples(ontology: &Ontology, limit: usize) -> Vec<String> {
    if limit == 0 {
        return Vec::new();
    }
    let projection = in_fragment_projection(ontology);
    let Some((supers, _, edge_sources)) =
        crate::el::classify_s_edge_sources_with_cancel(&projection, None)
    else {
        return Vec::new();
    };
    let interner = ontology.interner();
    let mut examples = Vec::new();
    for (_, axiom) in ontology.axioms() {
        let Axiom::SubClassOf(Concept::Named(lhs), Concept::Forall(Role::Atomic(role), filler)) =
            axiom
        else {
            continue;
        };
        let Concept::Named(filler) = filler.as_ref() else {
            continue;
        };
        let active = supers.iter().enumerate().any(|(raw, row)| {
            let source = ConceptName::from_raw(raw as u32);
            row.contains(lhs) && edge_sources.contains(&(*role, source))
        });
        if active {
            examples.push(format!(
                "{} ⊑ ∀ {}.{}",
                interner.resolve_concept(*lhs).unwrap_or("<unknown-class>"),
                interner.resolve_role(*role).unwrap_or("<unknown-role>"),
                interner
                    .resolve_concept(*filler)
                    .unwrap_or("<unknown-class>")
            ));
            if examples.len() == limit {
                break;
            }
        }
    }
    examples
}

// ====================================================================
// Stage 4: sound-first residue coupling (per-concept ⊥-module fast path).
// ====================================================================

/// Closed subsumer map + unsat set read off a matrix classification of one
/// ⊥-module. Memoised by the module's axiom-id set so concepts sharing a module
/// reuse the (small) tableau run. Subsumer sets are transitively closed and
/// restricted to original concept ids (`< n`).
struct ModuleResult {
    supers: FxMap<ConceptName, FxSet<ConceptName>>,
    unsat: FxSet<ConceptName>,
}

impl ModuleResult {
    /// Transitively close a RE-INTERNED module's reduced [`ClassHierarchy`] into
    /// per-concept subsumer sets, mapping the fresh interner's ids back to the
    /// ORIGINAL ontology's [`ConceptName`]s by name string (and dropping any
    /// fresh concept whose name isn't an original concept `< n`). Modules are
    /// small, so the closure is cheap. Only concepts appearing as a sub-class
    /// (direct edge or equivalence-class member) get a row; the rest have the
    /// empty subsumer set (only `⊤`).
    fn from_reinterned(h: &ClassHierarchy, fresh: &Interner, orig: &Interner, n: usize) -> Self {
        // Fresh ConceptName → original ConceptName (by IRI), if it is an
        // original concept within range.
        let to_orig = |cf: ConceptName| -> Option<ConceptName> {
            let iri = fresh.resolve_concept(cf)?;
            let co = orig.get_concept(iri)?;
            ((co.as_u32() as usize) < n).then_some(co)
        };
        // Direct adjacency in fresh space: direct edges + both directions within
        // each equivalence class (mutual subsumption).
        let mut adj: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
        for &(sub, sup) in &h.direct_subsumptions {
            adj.entry(sub).or_default().push(sup);
        }
        for class in &h.equivalence_classes {
            for &a in class {
                for &b in class {
                    if a != b {
                        adj.entry(a).or_default().push(b);
                    }
                }
            }
        }
        // Transitive closure per source node (small modules ⇒ cheap BFS), then
        // remap source + supers to original ids.
        let mut supers: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        let sources: Vec<ConceptName> = adj.keys().copied().collect();
        for src in sources {
            let Some(src_orig) = to_orig(src) else {
                continue;
            };
            let mut seen: FxSet<ConceptName> = FxSet::default();
            let mut stack: Vec<ConceptName> = adj.get(&src).cloned().unwrap_or_default();
            while let Some(node) = stack.pop() {
                if node == src || !seen.insert(node) {
                    continue;
                }
                if let Some(next) = adj.get(&node) {
                    stack.extend(next.iter().copied());
                }
            }
            let row = supers.entry(src_orig).or_default();
            for sf in seen {
                if let Some(so) = to_orig(sf)
                    && so != src_orig
                {
                    row.insert(so);
                }
            }
        }
        let mut unsat: FxSet<ConceptName> = FxSet::default();
        for &cf in &h.unsatisfiable {
            if let Some(co) = to_orig(cf) {
                unsat.insert(co);
            }
        }
        Self { supers, unsat }
    }
}

/// Project `ontology` onto its in-Horn-SHIF-fragment axioms, preserving the
/// interner (so `ConceptName` ids — and hence the concept count — are stable
/// across the projection, the modules, and the original). This is what the
/// shif saturation is fed: it must never see residue constructs it cannot
/// handle. Sound (a subset of axioms yields only real entailments).
fn in_fragment_projection(ontology: &Ontology) -> Ontology {
    in_fragment_projection_with_cancel(ontology, None).expect("uncancellable Horn-SHIF projection")
}

/// Retain the existential consequence of a positive object-cardinality lower
/// bound. `(≥ n r.C) ⊑ (∃r.C)` for every `n > 0`; the discarded upper
/// bound and multiplicity can only contribute additional consequences.
fn add_positive_object_cardinality_projection(
    projection: &mut Ontology,
    lhs: &Concept,
    rhs: &Concept,
) {
    if !is_concept_in_shif_horn(lhs) {
        return;
    }
    match rhs {
        Concept::AtLeast(1.., role, filler)
            if is_role_in_shif(*role) && is_concept_in_shif_horn(filler) =>
        {
            projection.add_axiom(Axiom::SubClassOf(
                lhs.clone(),
                Concept::exists(*role, filler.as_ref().clone()),
            ));
        }
        // OWL exact cardinality is parsed as the conjunction of its lower and
        // upper bounds. Project each conjunct independently so the positive
        // lower bound survives without admitting the equality constraint.
        Concept::And(parts) => {
            for part in parts {
                add_positive_object_cardinality_projection(projection, lhs, part);
            }
        }
        _ => {}
    }
}

/// Preserve every independently Horn-shaped consequence from the named side
/// of an otherwise non-Horn equivalence. For example,
/// `A ≡ (B ⊓ ∀r.C)` always entails `A ⊑ B`; dropping the whole equivalence
/// loses that named backbone and makes later exact probes rediscover long
/// superclass chains. Only right-hand conjuncts are split: weakening the
/// conjunction on the reverse implication would be unsound.
fn add_named_equivalence_forward_projection(projection: &mut Ontology, axiom: &Axiom) {
    fn add_consequence(projection: &mut Ontology, source: ConceptName, consequence: &Concept) {
        if is_concept_in_shif_horn(consequence) {
            projection.add_axiom(Axiom::SubClassOf(
                Concept::named(source),
                consequence.clone(),
            ));
            return;
        }
        match consequence {
            Concept::And(parts) => {
                for part in parts {
                    add_consequence(projection, source, part);
                }
            }
            Concept::Not(inner) => {
                if let Concept::Named(disjoint) = inner.as_ref() {
                    projection.add_axiom(Axiom::DisjointClasses(vec![
                        Concept::named(source),
                        Concept::named(*disjoint),
                    ]));
                }
            }
            Concept::Forall(Role::Atomic(_), filler)
                if matches!(filler.as_ref(), Concept::Named(_)) =>
            {
                projection.add_axiom(Axiom::SubClassOf(
                    Concept::named(source),
                    consequence.clone(),
                ));
            }
            _ => add_positive_object_cardinality_projection(
                projection,
                &Concept::named(source),
                consequence,
            ),
        }
    }

    let Axiom::EquivalentClasses(parts) = axiom else {
        return;
    };
    for (index, part) in parts.iter().enumerate() {
        let Concept::Named(source) = part else {
            continue;
        };
        for consequence in parts[..index].iter().chain(&parts[index + 1..]) {
            add_consequence(projection, *source, consequence);
        }
    }
}

fn add_named_existential_union_reverse_projection(projection: &mut Ontology, axiom: &Axiom) {
    let Axiom::EquivalentClasses(parts) = axiom else {
        return;
    };
    if parts.len() != 2 {
        return;
    }
    let (name, role, branches) = match (&parts[0], &parts[1]) {
        (Concept::Named(name), Concept::Exists(role, filler))
        | (Concept::Exists(role, filler), Concept::Named(name)) => {
            let Concept::Or(branches) = filler.as_ref() else {
                return;
            };
            (*name, *role, branches)
        }
        _ => return,
    };
    if !is_role_in_shif(role) {
        return;
    }
    for branch in branches {
        if is_concept_in_shif_horn(branch) {
            // Existential restriction distributes over a finite union, so
            // every branch is independently sufficient for the defined name.
            projection.add_axiom(Axiom::SubClassOf(
                Concept::exists(role, branch.clone()),
                Concept::named(name),
            ));
        }
    }
}

fn refine_projected_named_definition_dominance(projection: &mut Ontology, source: &Ontology) {
    fn flatten(concept: &Concept, out: &mut Vec<Concept>) {
        if let Concept::And(parts) = concept {
            for part in parts {
                flatten(part, out);
            }
        } else {
            out.push(concept.clone());
        }
    }

    let mut definitions = Vec::new();
    for (_, axiom) in source.axioms() {
        let Axiom::EquivalentClasses(parts) = axiom else {
            continue;
        };
        if parts.len() != 2 {
            continue;
        }
        let (name, definition) = match (&parts[0], &parts[1]) {
            (Concept::Named(name), definition) | (definition, Concept::Named(name)) => {
                (*name, definition)
            }
            _ => continue,
        };
        let mut conjuncts = Vec::new();
        flatten(definition, &mut conjuncts);
        if conjuncts.len() > 1 {
            definitions.push((name, conjuncts));
        }
    }
    if definitions.len() < 2 {
        return;
    }

    let told = crate::told::ToldFacts::extract(projection);
    // Partition each definition's conjuncts into named concepts (matched via
    // exact equality or `told.is_told_subsumed`) and non-named concepts
    // (matched strictly by structural equality), then build inverted posting
    // lists so each target probes only sources containing its rarest conjunct
    // (O(D * k) instead of O(D^2 * k^2) on NCI-scale ontologies with >13k defs).
    struct DefInfo<'a> {
        name: ConceptName,
        named: Vec<ConceptName>,
        non_named: Vec<&'a Concept>,
        named_closure: FxSet<ConceptName>,
        non_named_set: FxSet<&'a Concept>,
    }

    let mut infos: Vec<DefInfo<'_>> = Vec::with_capacity(definitions.len());
    let mut by_non_named: FxMap<&Concept, Vec<usize>> = FxMap::default();
    let mut by_named_super: FxMap<ConceptName, Vec<usize>> = FxMap::default();

    for (idx, (name, conjuncts)) in definitions.iter().enumerate() {
        let mut named = Vec::new();
        let mut non_named = Vec::new();
        let mut named_closure = FxSet::default();
        let mut non_named_set = FxSet::default();
        for c in conjuncts {
            match c {
                Concept::Named(cn) => {
                    named.push(*cn);
                    if named_closure.insert(*cn) {
                        by_named_super.entry(*cn).or_default().push(idx);
                    }
                    if let Some(sups) = told.closure_supers.get(cn) {
                        for &sup in sups {
                            if named_closure.insert(sup) {
                                by_named_super.entry(sup).or_default().push(idx);
                            }
                        }
                    }
                }
                other => {
                    non_named.push(other);
                    if non_named_set.insert(other) {
                        by_non_named.entry(other).or_default().push(idx);
                    }
                }
            }
        }
        infos.push(DefInfo {
            name: *name,
            named,
            non_named,
            named_closure,
            non_named_set,
        });
    }

    for (target_idx, target) in infos.iter().enumerate() {
        let mut rarest: Option<&[usize]> = None;
        for &c in &target.non_named {
            let Some(list) = by_non_named.get(c) else {
                rarest = Some(&[]);
                break;
            };
            if rarest.is_none_or(|best| list.len() < best.len()) {
                rarest = Some(list.as_slice());
            }
        }
        if rarest.is_none_or(|best| !best.is_empty()) {
            for &cn in &target.named {
                let Some(list) = by_named_super.get(&cn) else {
                    rarest = Some(&[]);
                    break;
                };
                if rarest.is_none_or(|best| list.len() < best.len()) {
                    rarest = Some(list.as_slice());
                }
            }
        }
        let Some(candidates) = rarest else {
            continue;
        };
        for &source_idx in candidates {
            if source_idx == target_idx {
                continue;
            }
            let src = &infos[source_idx];
            if src.name == target.name {
                continue;
            }
            let covered = target
                .non_named
                .iter()
                .all(|c| src.non_named_set.contains(c))
                && target.named.iter().all(|cn| src.named_closure.contains(cn));
            if covered {
                projection.add_axiom(Axiom::SubClassOf(
                    Concept::named(src.name),
                    Concept::named(target.name),
                ));
            }
        }
    }
}

/// Recover named source types carried back through an existential's inverse
/// edge by universal restrictions on the witness.
///
/// If `A ⊑ ∃r.F`, `F ⊑ D`, `D ⊑ ∀s.D`, and `r⁻ ⊑ s`, then every
/// `A` witness has an `r` successor in `D`; viewed from that successor, the
/// original individual is reached by `r⁻`, so it too is in `D`. More
/// generally, `A ⊑ ∀r.F` and `F ⊑ ∀s.R` carry `R` back to `A` when `r⁻ ⊑ s`.
/// These are sound Horn consequences even when the witness type is edge-local
/// and therefore must not be published as a global taxonomy fact.
fn refine_projected_inverse_universal_returns(projection: &mut Ontology, source: &Ontology) {
    fn collect_named_existentials(
        named: ConceptName,
        consequence: &Concept,
        out: &mut Vec<(ConceptName, Role, Concept)>,
    ) {
        match consequence {
            Concept::And(parts) => {
                for part in parts {
                    collect_named_existentials(named, part, out);
                }
            }
            Concept::Exists(role, filler) => {
                out.push((named, *role, filler.as_ref().clone()));
            }
            Concept::AtLeast(1.., role, filler) => {
                out.push((named, *role, filler.as_ref().clone()));
            }
            _ => {}
        }
    }

    fn collect_named_universals(
        named: ConceptName,
        consequence: &Concept,
        out: &mut Vec<(ConceptName, Role, ConceptName)>,
    ) {
        match consequence {
            Concept::And(parts) => {
                for part in parts {
                    collect_named_universals(named, part, out);
                }
            }
            Concept::Forall(role, filler) => {
                if let Concept::Named(target) = filler.as_ref() {
                    out.push((named, *role, *target));
                }
            }
            _ => {}
        }
    }

    let Ok(rbox) = compile_rbox(source) else {
        return;
    };
    let told = crate::told::ToldFacts::extract(projection);
    let mut existentials = Vec::new();
    let mut universals = Vec::new();
    let mut domains = Vec::new();
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubClassOf(Concept::Named(named), consequence) => {
                collect_named_existentials(*named, consequence, &mut existentials);
                collect_named_universals(*named, consequence, &mut universals);
            }
            Axiom::EquivalentClasses(parts) => {
                for (index, part) in parts.iter().enumerate() {
                    let Concept::Named(named) = part else {
                        continue;
                    };
                    for consequence in parts[..index].iter().chain(&parts[index + 1..]) {
                        collect_named_existentials(*named, consequence, &mut existentials);
                        collect_named_universals(*named, consequence, &mut universals);
                    }
                }
            }
            Axiom::ObjectPropertyDomain(role, Concept::Named(domain)) => {
                domains.push((*role, *domain));
            }
            _ => {}
        }
    }

    let conjunction_rules: Vec<(Vec<ConceptName>, ConceptName)> = projection
        .axioms()
        .filter_map(|(_, axiom)| {
            let Axiom::SubClassOf(Concept::And(parts), Concept::Named(result)) = axiom else {
                return None;
            };
            let guards = parts
                .iter()
                .map(|part| match part {
                    Concept::Named(guard) => Some(*guard),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            (!guards.is_empty()).then_some((guards, *result))
        })
        .collect();

    fn extend_told_supers(
        named: ConceptName,
        told: &crate::told::ToldFacts,
        out: &mut BTreeSet<ConceptName>,
    ) {
        out.insert(named);
        if let Some(supers) = told.closure_supers.get(&named) {
            out.extend(supers.iter().copied());
        }
    }

    fn close_named_conjunctions(
        types: &mut BTreeSet<ConceptName>,
        told: &crate::told::ToldFacts,
        conjunction_rules: &[(Vec<ConceptName>, ConceptName)],
    ) {
        loop {
            let mut changed = false;
            for (guards, result) in conjunction_rules {
                if guards.iter().all(|guard| types.contains(guard)) && !types.contains(result) {
                    let before = types.len();
                    extend_told_supers(*result, told, types);
                    changed |= types.len() != before;
                }
            }
            if !changed {
                return;
            }
        }
    }

    fn filler_guaranteed_types(
        filler: &Concept,
        told: &crate::told::ToldFacts,
        conjunction_rules: &[(Vec<ConceptName>, ConceptName)],
        domains: &[(Role, ConceptName)],
        rbox: &sroiq_rbox::CompiledRBox,
    ) -> BTreeSet<ConceptName> {
        let mut out = match filler {
            Concept::Named(named) => {
                let mut out = BTreeSet::new();
                extend_told_supers(*named, told, &mut out);
                out
            }
            Concept::And(parts) => {
                let mut out = BTreeSet::new();
                for part in parts {
                    out.extend(filler_guaranteed_types(
                        part,
                        told,
                        conjunction_rules,
                        domains,
                        rbox,
                    ));
                }
                out
            }
            Concept::Or(parts) if !parts.is_empty() => {
                let mut parts = parts.iter();
                let mut common = filler_guaranteed_types(
                    parts.next().expect("non-empty disjunction"),
                    told,
                    conjunction_rules,
                    domains,
                    rbox,
                );
                for part in parts {
                    let branch =
                        filler_guaranteed_types(part, told, conjunction_rules, domains, rbox);
                    common.retain(|candidate| branch.contains(candidate));
                }
                common
            }
            Concept::Exists(role, _) | Concept::AtLeast(1.., role, _) => {
                let mut out = BTreeSet::new();
                for (domain_role, domain) in domains {
                    if rbox
                        .closure
                        .is_super(*domain_role, *role, &rbox.equivalence)
                    {
                        extend_told_supers(*domain, told, &mut out);
                    }
                }
                out
            }
            _ => BTreeSet::new(),
        };
        close_named_conjunctions(&mut out, told, conjunction_rules);
        out
    }

    let mut universals_by_guard: BTreeMap<ConceptName, Vec<(Role, ConceptName)>> = BTreeMap::new();
    for &(guard, role, result) in &universals {
        universals_by_guard
            .entry(guard)
            .or_default()
            .push((role, result));
    }

    for (named, role, filler) in existentials {
        let mut witness_types =
            filler_guaranteed_types(&filler, &told, &conjunction_rules, &domains, &rbox);
        let mut source_types = BTreeSet::new();
        extend_told_supers(named, &told, &mut source_types);
        close_named_conjunctions(&mut source_types, &told, &conjunction_rules);
        for source_type in source_types {
            let Some(source_universals) = universals_by_guard.get(&source_type) else {
                continue;
            };
            for &(universal_role, witness_type) in source_universals {
                if rbox
                    .closure
                    .is_super(universal_role, role, &rbox.equivalence)
                {
                    extend_told_supers(witness_type, &told, &mut witness_types);
                }
            }
        }
        close_named_conjunctions(&mut witness_types, &told, &conjunction_rules);
        for witness_type in witness_types {
            let Some(returning_universals) = universals_by_guard.get(&witness_type) else {
                continue;
            };
            for &(returning_role, result) in returning_universals {
                if rbox
                    .closure
                    .is_super(returning_role, role.invert(), &rbox.equivalence)
                {
                    projection.add_axiom(Axiom::SubClassOf(
                        Concept::named(named),
                        Concept::named(result),
                    ));
                }
            }
        }
    }
}

/// Compute every Horn-shaped data-property domain inherited through the data
/// property hierarchy. The saturation has no data edge relation, but a class
/// that requires at least one value of `p` is necessarily in every domain of
/// `p` (and of each superproperty of `p`). Materialising that named-class
/// consequence is sound without retaining the literal or datatype machinery.
fn inherited_data_property_domains(
    ontology: &Ontology,
    projection: &mut Ontology,
    nominal_names: &FxMap<IndividualName, ConceptName>,
    union_proxies: &mut Vec<(ConceptName, Vec<ConceptName>)>,
    union_proxy_cache: &mut FxMap<Vec<ConceptName>, ConceptName>,
) -> Vec<Vec<Concept>> {
    let count = ontology.interner().data_property_count();
    let mut supers = vec![BTreeSet::new(); count];
    for (raw, row) in supers.iter_mut().enumerate() {
        row.insert(DataPropertyName::from_raw(raw as u32));
    }
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubDataPropertyOf(sub, sup) => {
                supers[sub.as_u32() as usize].insert(*sup);
            }
            Axiom::EquivalentDataProperties(properties) => {
                for &left in properties {
                    supers[left.as_u32() as usize].extend(properties.iter().copied());
                }
            }
            _ => {}
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for raw in 0..count {
            let inherited: Vec<DataPropertyName> = supers[raw]
                .iter()
                .flat_map(|property| supers[property.as_u32() as usize].iter().copied())
                .collect();
            let before = supers[raw].len();
            supers[raw].extend(inherited);
            changed |= supers[raw].len() != before;
        }
    }

    let mut direct = vec![Vec::new(); count];
    for (_, axiom) in ontology.axioms() {
        if let Axiom::DataPropertyDomain(property, domain) = axiom {
            if is_concept_in_shif_horn(domain) && !matches!(domain, Concept::Top) {
                direct[property.as_u32() as usize].push(domain.clone());
            } else if let Concept::Or(branches) = domain
                && !branches.is_empty()
                && branches
                    .iter()
                    .all(|branch| matches!(branch, Concept::Named(_)))
            {
                if branches.len() == 1 {
                    direct[property.as_u32() as usize].push(branches[0].clone());
                } else if let Some(proxy) = add_projected_union_proxy(
                    projection,
                    branches,
                    nominal_names,
                    union_proxies,
                    union_proxy_cache,
                ) {
                    direct[property.as_u32() as usize].push(Concept::named(proxy));
                }
            }
        }
    }
    let mut inherited = vec![Vec::new(); count];
    for raw in 0..count {
        for property in &supers[raw] {
            for domain in &direct[property.as_u32() as usize] {
                if !inherited[raw].contains(domain) {
                    inherited[raw].push(domain.clone());
                }
            }
        }
    }
    inherited
}

fn add_data_domain_projection(
    projection: &mut Ontology,
    domains: &[Vec<Concept>],
    lhs: &Concept,
    rhs: &Concept,
) {
    if !is_concept_in_shif_horn(lhs) {
        return;
    }
    let property = match rhs {
        Concept::DataSomeValuesFrom(property, _)
        | Concept::DataHasValue(property, _)
        | Concept::DataMinCardinality(1.., property, _) => Some(*property),
        Concept::And(parts) => {
            for part in parts {
                add_data_domain_projection(projection, domains, lhs, part);
            }
            None
        }
        _ => None,
    };
    if let Some(property) = property {
        for domain in &domains[property.as_u32() as usize] {
            projection.add_axiom(Axiom::SubClassOf(lhs.clone(), domain.clone()));
        }
    }
}

/// Individuals whose identity can be observed from a projected
/// `ObjectHasValue` restriction, closed over positive ABox connectivity.
///
/// The private concept used for such an individual denotes its singleton in
/// the soundness interpretation.  Consequently its asserted types, outgoing
/// role edges, and `SameIndividual` aliases are also sound Horn facts.  Close
/// over the whole connected positive-ABox component so role chains and
/// declared inverses cannot cross from a projected has-value edge into an
/// unrepresented individual node.
fn collect_concept_nominals(concept: &Concept, out: &mut FxSet<IndividualName>) {
    match concept {
        Concept::Nominal(individual) => {
            out.insert(*individual);
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_concept_nominals(inner, out),
        Concept::And(parts) | Concept::Or(parts) => {
            for part in parts {
                collect_concept_nominals(part, out);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

fn projected_nominal_individuals(ontology: &Ontology) -> FxSet<IndividualName> {
    let mut relevant: FxSet<IndividualName> = FxSet::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => {
                collect_concept_nominals(lhs, &mut relevant);
                collect_concept_nominals(rhs, &mut relevant);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                for part in parts {
                    collect_concept_nominals(part, &mut relevant);
                }
            }
            Axiom::ObjectPropertyDomain(_, concept)
            | Axiom::ObjectPropertyRange(_, concept)
            | Axiom::ClassAssertion(concept, _)
            | Axiom::DataPropertyDomain(_, concept) => {
                collect_concept_nominals(concept, &mut relevant);
            }
            Axiom::HasKey(concept, _, _) => collect_concept_nominals(concept, &mut relevant),
            _ => {}
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::ObjectPropertyAssertion(_, source, target) => {
                    if relevant.contains(source) || relevant.contains(target) {
                        changed |= relevant.insert(*source);
                        changed |= relevant.insert(*target);
                    }
                }
                Axiom::SameIndividual(individuals) => {
                    if individuals
                        .iter()
                        .any(|individual| relevant.contains(individual))
                    {
                        for individual in individuals {
                            changed |= relevant.insert(*individual);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    relevant
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PositiveNominalProjectionReport {
    pub has_value_axioms: usize,
    pub seed_individuals: usize,
    pub connected_individuals: usize,
    pub projected_class_assertions: usize,
    pub projected_object_assertions: usize,
    pub projected_same_individual_axioms: usize,
    pub projected_different_individual_axioms: usize,
    pub projected_data_domain_assertions: usize,
    pub identity_sensitive_roles: usize,
    pub connected_identity_role_overlaps: usize,
    pub connected_functional_role_overlaps: usize,
    pub connected_nonfunctional_identity_role_overlaps: usize,
    pub inactive_nonfunctional_identity_role_overlaps: usize,
    pub relevant_distinct_pairs: usize,
    pub missing_relevant_distinct_pairs: usize,
    pub unsupported_functional_nominal_axioms: usize,
    pub functional_role_other_generators: usize,
    pub same_different_conflicts: usize,
    pub key_axioms: usize,
    pub negative_assertions: usize,
    pub certified_identity_safe: bool,
}

fn close_connected_roles(ontology: &Ontology, roles: &mut FxSet<RoleName>) {
    let mut changed = true;
    while changed {
        changed = false;
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                    if role_is_active(*lhs, roles) {
                        changed |= activate_role(*rhs, roles);
                    }
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
                    if chain.iter().any(|role| role_is_active(*role, roles)) {
                        changed |= activate_role(*rhs, roles);
                    }
                }
                Axiom::EquivalentObjectProperties(equivalent) => {
                    if equivalent.iter().any(|role| role_is_active(*role, roles)) {
                        for role in equivalent {
                            changed |= activate_role(*role, roles);
                        }
                    }
                }
                Axiom::InverseObjectProperties(left, right) => {
                    if role_is_active(*left, roles) || role_is_active(*right, roles) {
                        changed |= activate_role(*left, roles);
                        changed |= activate_role(*right, roles);
                    }
                }
                _ => {}
            }
        }
    }
}

fn collect_at_most_roles(concept: &Concept, roles: &mut FxSet<RoleName>) {
    match concept {
        Concept::AtMost(_, role, filler) => {
            if let Some(role) = role.name() {
                roles.insert(role);
            }
            collect_at_most_roles(filler, roles);
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner) => collect_at_most_roles(inner, roles),
        Concept::And(parts) | Concept::Or(parts) => {
            for part in parts {
                collect_at_most_roles(part, roles);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

fn collect_at_most_roles_axiom(axiom: &Axiom, roles: &mut FxSet<RoleName>) {
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => {
            collect_at_most_roles(lhs, roles);
            collect_at_most_roles(rhs, roles);
        }
        Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
            for part in parts {
                collect_at_most_roles(part, roles);
            }
        }
        Axiom::ObjectPropertyDomain(_, concept)
        | Axiom::ObjectPropertyRange(_, concept)
        | Axiom::ClassAssertion(concept, _)
        | Axiom::DataPropertyDomain(_, concept) => collect_at_most_roles(concept, roles),
        Axiom::HasKey(concept, _, _) => collect_at_most_roles(concept, roles),
        _ => {}
    }
}

fn count_non_nominal_generators(concept: &Concept, roles: &FxSet<RoleName>) -> usize {
    match concept {
        Concept::Exists(Role::Atomic(role), filler) => {
            usize::from(roles.contains(role) && singleton_nominal(filler).is_none())
                + count_non_nominal_generators(filler, roles)
        }
        Concept::AtLeast(1.., Role::Atomic(role), filler) => {
            usize::from(roles.contains(role)) + count_non_nominal_generators(filler, roles)
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => count_non_nominal_generators(inner, roles),
        Concept::And(parts) | Concept::Or(parts) => parts
            .iter()
            .map(|part| count_non_nominal_generators(part, roles))
            .sum(),
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => 0,
    }
}

/// Checks only the identity-sensitive part of positive nominal elimination.
/// A `true` result is not a whole-ontology admission certificate: it says that
/// has-value/ABox marker completion cannot be altered by functionality, keys,
/// upper cardinalities, or contradictory explicit identity facts.
#[must_use]
/// Certify that a nonfunctional upper-cardinality role overlapping
/// `ObjectHasValue` cannot trigger any nominal merge or push a non-`Top`
/// existential filler onto a nominal in any canonical Horn model.
fn nonfunctional_has_value_overlap_capacity_inert(
    ontology: &Ontology,
    upper_role: RoleName,
    upper_sources: &FxSet<ConceptName>,
    nominal_names: &FxMap<IndividualName, ConceptName>,
    supers: &[FxSet<ConceptName>],
) -> bool {
    // 1. No projected nominal/ABox individual may reach any upper source.
    for name in nominal_names.values() {
        if supers
            .get(name.as_u32() as usize)
            .is_some_and(|row| upper_sources.iter().any(|source| row.contains(source)))
        {
            return false;
        }
    }

    // 2. Compute same-direction sub-role closure of `upper_role`, rejecting any
    //    inverse, symmetry, transitivity, or role-chain interaction touching it.
    let role_count = ontology.interner().role_count();
    let role_supers = same_direction_role_supers(ontology);
    let sub_roles: FxSet<RoleName> = (0..role_count)
        .map(|raw| RoleName::from_raw(raw as u32))
        .filter(|role| role_supers[role.as_u32() as usize].contains(&upper_role))
        .collect();

    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::InverseObjectProperties(left, right) => {
                if left.name().is_some_and(|role| sub_roles.contains(&role))
                    || right.name().is_some_and(|role| sub_roles.contains(&role))
                {
                    return false;
                }
            }
            Axiom::SymmetricObjectProperty(role) | Axiom::TransitiveObjectProperty(role) => {
                if role.name().is_some_and(|role| sub_roles.contains(&role)) {
                    return false;
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
                if rhs.name().is_some_and(|role| sub_roles.contains(&role))
                    || chain
                        .iter()
                        .any(|member| member.name().is_some_and(|role| sub_roles.contains(&role)))
                {
                    return false;
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                if (matches!(lhs, Role::Inverse(_)) || matches!(rhs, Role::Inverse(_)))
                    && (lhs.name().is_some_and(|role| sub_roles.contains(&role))
                        || rhs.name().is_some_and(|role| sub_roles.contains(&role)))
                {
                    return false;
                }
            }
            _ => {}
        }
    }

    // 3. Collect every upper-cardinality axiom on `upper_role` and every
    //    named-LHS generator on `sub_roles`. Fail closed on any complex-LHS
    //    upper bound, complex-LHS generator, or unsupported generator shape.
    let mut upper_bounds: Vec<(ConceptName, u32)> = Vec::new();
    let mut has_value_generators: Vec<(ConceptName, IndividualName)> = Vec::new();
    let mut non_top_existential_generators: Vec<(ConceptName, u32)> = Vec::new();
    let mut top_min_generators: Vec<(ConceptName, u32)> = Vec::new();

    fn classify_rhs_generators(
        source: ConceptName,
        concept: &Concept,
        upper_role: RoleName,
        sub_roles: &FxSet<RoleName>,
        upper_bounds: &mut Vec<(ConceptName, u32)>,
        has_value_generators: &mut Vec<(ConceptName, IndividualName)>,
        non_top_existential_generators: &mut Vec<(ConceptName, u32)>,
        top_min_generators: &mut Vec<(ConceptName, u32)>,
    ) -> bool {
        match concept {
            Concept::And(parts) => parts.iter().all(|part| {
                classify_rhs_generators(
                    source,
                    part,
                    upper_role,
                    sub_roles,
                    upper_bounds,
                    has_value_generators,
                    non_top_existential_generators,
                    top_min_generators,
                )
            }),
            Concept::AtMost(maximum, Role::Atomic(role), _) if *role == upper_role => {
                if *maximum == 0 {
                    return false;
                }
                upper_bounds.push((source, *maximum));
                true
            }
            Concept::AtMost(_, role, _)
                if role.name().is_some_and(|role| sub_roles.contains(&role)) =>
            {
                false
            }
            Concept::Exists(Role::Atomic(role), filler) if sub_roles.contains(role) => {
                if let Some(individual) = singleton_nominal(filler) {
                    has_value_generators.push((source, individual));
                } else if **filler == Concept::Top {
                    top_min_generators.push((source, 1));
                } else {
                    non_top_existential_generators.push((source, 1));
                }
                true
            }
            Concept::AtLeast(minimum, Role::Atomic(role), filler) if sub_roles.contains(role) => {
                if *minimum == 0 {
                    return true;
                }
                if **filler == Concept::Top {
                    top_min_generators.push((source, *minimum));
                } else {
                    non_top_existential_generators.push((source, *minimum));
                }
                true
            }
            Concept::Exists(role, _) | Concept::AtLeast(1.., role, _) | Concept::HasSelf(role)
                if role.name().is_some_and(|role| sub_roles.contains(&role)) =>
            {
                false
            }
            Concept::Or(parts) => !parts.iter().any(concept_forces_value),
            _ => true,
        }
    }

    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(Concept::Named(source), rhs) => {
                if !classify_rhs_generators(
                    *source,
                    rhs,
                    upper_role,
                    &sub_roles,
                    &mut upper_bounds,
                    &mut has_value_generators,
                    &mut non_top_existential_generators,
                    &mut top_min_generators,
                ) {
                    return false;
                }
            }
            Axiom::SubClassOf(_, rhs) => {
                let mut touched_upper = FxSet::default();
                collect_at_most_roles(rhs, &mut touched_upper);
                if touched_upper.iter().any(|role| sub_roles.contains(role)) {
                    return false;
                }
                if concept_forces_value(rhs) {
                    let mut obj_roles = Vec::new();
                    let mut data_props = Vec::new();
                    let fully_indexed =
                        collect_unsupported_generator_roles(rhs, &mut obj_roles, &mut data_props);
                    if !fully_indexed || obj_roles.iter().any(|role| sub_roles.contains(role)) {
                        return false;
                    }
                }
            }
            Axiom::EquivalentClasses(parts) => {
                if parts
                    .iter()
                    .filter(|part| !matches!(part, Concept::Named(_)))
                    .count()
                    > 1
                {
                    let touches_sub_role = parts.iter().any(|part| {
                        let mut touched_upper = FxSet::default();
                        collect_at_most_roles(part, &mut touched_upper);
                        if touched_upper.iter().any(|role| sub_roles.contains(role)) {
                            return true;
                        }
                        if concept_forces_value(part) {
                            let mut obj_roles = Vec::new();
                            let mut data_props = Vec::new();
                            let fully_indexed = collect_unsupported_generator_roles(
                                part,
                                &mut obj_roles,
                                &mut data_props,
                            );
                            return !fully_indexed
                                || obj_roles.iter().any(|role| sub_roles.contains(role));
                        }
                        false
                    });
                    if touches_sub_role {
                        return false;
                    }
                }
                for source in parts.iter().filter_map(|part| match part {
                    Concept::Named(source) => Some(*source),
                    _ => None,
                }) {
                    for consequence in parts {
                        if !classify_rhs_generators(
                            source,
                            consequence,
                            upper_role,
                            &sub_roles,
                            &mut upper_bounds,
                            &mut has_value_generators,
                            &mut non_top_existential_generators,
                            &mut top_min_generators,
                        ) {
                            return false;
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if upper_bounds.is_empty() {
        return false;
    }

    // 4. Verify every named class inheriting any upper source stays within
    //    capacity and never mixes a nominal `ObjectHasValue` edge with a
    //    non-`Top` existential generator on `sub_roles`.
    for row in supers {
        let mut min_upper: Option<u32> = None;
        for &(source, maximum) in &upper_bounds {
            if row.contains(&source) {
                min_upper = Some(min_upper.map_or(maximum, |cur| cur.min(maximum)));
            }
        }
        let Some(maximum) = min_upper else {
            continue;
        };
        let mut distinct_has_values: FxSet<IndividualName> = FxSet::default();
        for &(source, individual) in &has_value_generators {
            if row.contains(&source) {
                distinct_has_values.insert(individual);
            }
        }
        let has_value_count = distinct_has_values.len() as u32;
        let non_top_demand = non_top_existential_generators
            .iter()
            .filter(|(source, _)| row.contains(source))
            .fold(0_u32, |acc, (_, min)| acc.saturating_add(*min));
        let top_min_demand = top_min_generators
            .iter()
            .filter(|(source, _)| row.contains(source))
            .map(|(_, min)| *min)
            .max()
            .unwrap_or(0);
        if has_value_count.saturating_add(non_top_demand) > maximum
            || top_min_demand > maximum
            || (has_value_count > 0 && non_top_demand > 0)
        {
            return false;
        }
    }
    true
}

pub fn positive_nominal_projection_report(ontology: &Ontology) -> PositiveNominalProjectionReport {
    let relevant = projected_nominal_individuals(ontology);
    let mut report = PositiveNominalProjectionReport {
        connected_individuals: relevant.len(),
        ..PositiveNominalProjectionReport::default()
    };
    let mut seeds: FxSet<IndividualName> = FxSet::default();
    let mut connected_roles: FxSet<RoleName> = FxSet::default();
    let mut identity_roles: FxSet<RoleName> = FxSet::default();
    let mut functional_roles: FxSet<RoleName> = FxSet::default();
    let mut unsafe_identity_roles: FxSet<RoleName> = FxSet::default();
    let mut has_value_roles: FxSet<RoleName> = FxSet::default();
    let mut has_value_shapes: Vec<(RoleName, bool)> = Vec::new();
    let mut parent: Vec<usize> = (0..ontology.interner().individual_count()).collect();
    let mut different_groups: Vec<Vec<IndividualName>> = Vec::new();

    for (_, axiom) in ontology.axioms() {
        collect_at_most_roles_axiom(axiom, &mut identity_roles);
        match axiom {
            Axiom::SubClassOf(_, Concept::Exists(Role::Atomic(role), filler))
                if singleton_nominal(filler).is_some() =>
            {
                report.has_value_axioms += 1;
                connected_roles.insert(*role);
                has_value_roles.insert(*role);
                has_value_shapes.push((
                    *role,
                    matches!(axiom, Axiom::SubClassOf(Concept::Named(_), _)),
                ));
                let individual = singleton_nominal(filler).expect("guarded nominal filler");
                seeds.insert(individual);
            }
            Axiom::ClassAssertion(_, individual) if relevant.contains(individual) => {
                report.projected_class_assertions += 1;
            }
            Axiom::ObjectPropertyAssertion(role, source, target)
                if relevant.contains(source) || relevant.contains(target) =>
            {
                report.projected_object_assertions += 1;
                if let Some(role) = role.name() {
                    connected_roles.insert(role);
                }
            }
            Axiom::SameIndividual(individuals) => {
                if individuals
                    .iter()
                    .any(|individual| relevant.contains(individual))
                {
                    report.projected_same_individual_axioms += 1;
                }
                if let Some((&first, rest)) = individuals.split_first() {
                    for individual in rest {
                        uf_union(
                            &mut parent,
                            first.as_u32() as usize,
                            individual.as_u32() as usize,
                        );
                    }
                }
            }
            Axiom::DataPropertyAssertion(_, individual, _) if relevant.contains(individual) => {
                report.projected_data_domain_assertions += 1;
            }
            Axiom::FunctionalObjectProperty(Role::Atomic(role)) => {
                identity_roles.insert(*role);
                functional_roles.insert(*role);
            }
            Axiom::FunctionalObjectProperty(role)
            | Axiom::InverseFunctionalObjectProperty(role) => {
                if let Some(role) = role.name() {
                    identity_roles.insert(role);
                    unsafe_identity_roles.insert(role);
                }
            }
            Axiom::DifferentIndividuals(individuals) => {
                if individuals
                    .iter()
                    .any(|individual| relevant.contains(individual))
                {
                    report.projected_different_individual_axioms += 1;
                }
                different_groups.push(individuals.clone());
            }
            Axiom::HasKey(..) => report.key_axioms += 1,
            Axiom::NegativeObjectPropertyAssertion(_, source, target)
                if relevant.contains(source) || relevant.contains(target) =>
            {
                report.negative_assertions += 1;
            }
            Axiom::NegativeDataPropertyAssertion(_, individual, _)
                if relevant.contains(individual) =>
            {
                report.negative_assertions += 1;
            }
            _ => {}
        }
    }
    report.seed_individuals = seeds.len();

    close_connected_roles(ontology, &mut connected_roles);
    report.identity_sensitive_roles = identity_roles.len();
    let overlapping_identity_roles: FxSet<RoleName> = connected_roles
        .intersection(&identity_roles)
        .copied()
        .collect();
    report.connected_identity_role_overlaps = overlapping_identity_roles.len();
    let safe_functional_roles: FxSet<RoleName> = functional_roles
        .difference(&unsafe_identity_roles)
        .copied()
        .collect();
    report.connected_functional_role_overlaps = overlapping_identity_roles
        .intersection(&safe_functional_roles)
        .count();
    report.connected_nonfunctional_identity_role_overlaps = report
        .connected_identity_role_overlaps
        .saturating_sub(report.connected_functional_role_overlaps);
    let overlapping_safe_functional_roles: FxSet<RoleName> = overlapping_identity_roles
        .intersection(&safe_functional_roles)
        .copied()
        .collect();

    // Upper-cardinality roles can overlap a projected ABox without actually
    // interacting with nominal elimination.  The overlap is inert when no
    // has-value edge reaches that upper role and no endpoint of a concrete
    // projected edge is forced into any named source carrying its upper
    // bound.  This is a positive Horn check: any supported route from the
    // nominal/ABox component into the constrained source appears in the same
    // projection used for classification.  Unsupported or non-named upper
    // shapes leave the role active and therefore fail closed.
    let nonfunctional_overlaps: FxSet<RoleName> = overlapping_identity_roles
        .difference(&safe_functional_roles)
        .copied()
        .collect();
    let mut inactive_nonfunctional_overlaps: FxSet<RoleName> = FxSet::default();
    if !nonfunctional_overlaps.is_empty() {
        let mut nominal_generated_roles = has_value_roles.clone();
        close_connected_roles(ontology, &mut nominal_generated_roles);

        let mut upper_sources: FxMap<RoleName, FxSet<ConceptName>> = FxMap::default();
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubClassOf(Concept::Named(source), consequence) => {
                    let mut object = Vec::new();
                    let mut data = Vec::new();
                    collect_cardinality_constraints(*source, consequence, &mut object, &mut data);
                    for constraint in object {
                        if constraint.maximum.is_some() {
                            upper_sources
                                .entry(constraint.role)
                                .or_default()
                                .insert(constraint.source);
                        }
                    }
                }
                Axiom::EquivalentClasses(parts) => {
                    for source in parts.iter().filter_map(|part| match part {
                        Concept::Named(source) => Some(*source),
                        _ => None,
                    }) {
                        for consequence in parts {
                            let mut object = Vec::new();
                            let mut data = Vec::new();
                            collect_cardinality_constraints(
                                source,
                                consequence,
                                &mut object,
                                &mut data,
                            );
                            for constraint in object {
                                if constraint.maximum.is_some() {
                                    upper_sources
                                        .entry(constraint.role)
                                        .or_default()
                                        .insert(constraint.source);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let projection = in_fragment_projection(ontology);
        let (supers, _) = crate::el::classify_s_map_with_cancel(&projection, None)
            .expect("uncancellable nominal upper-bound projection");
        let projected_nominal_names: FxMap<&str, ConceptName> =
            (0..projection.interner().concept_count())
                .map(|raw| ConceptName::from_raw(raw as u32))
                .filter_map(|name| {
                    let label = projection.interner().resolve_concept(name)?;
                    label
                        .starts_with("__shif_nominal__")
                        .then_some((label, name))
                })
                .collect();
        let mut nominal_names: FxMap<IndividualName, ConceptName> = FxMap::default();
        for individual in &relevant {
            let Some(source_name) = ontology.interner().resolve_individual(*individual) else {
                continue;
            };
            let label = format!("__shif_nominal__{source_name}");
            if let Some(&name) = projected_nominal_names.get(label.as_str()) {
                nominal_names.insert(*individual, name);
            }
        }

        let mut assertion_role_closure: FxMap<RoleName, FxSet<RoleName>> = FxMap::default();
        for (_, axiom) in ontology.axioms() {
            if let Axiom::ObjectPropertyAssertion(Role::Atomic(role), source, target) = axiom
                && (relevant.contains(source) || relevant.contains(target))
            {
                assertion_role_closure.entry(*role).or_insert_with(|| {
                    let mut closure = FxSet::from_iter([*role]);
                    close_connected_roles(ontology, &mut closure);
                    closure
                });
            }
        }

        'role: for &upper_role in &nonfunctional_overlaps {
            let Some(sources) = upper_sources.get(&upper_role) else {
                continue;
            };
            // First check that no projected concrete ABox edge or nominal seed
            // enters any named source carrying an upper bound on `upper_role`.
            for (_, axiom) in ontology.axioms() {
                let Axiom::ObjectPropertyAssertion(Role::Atomic(asserted), source, target) = axiom
                else {
                    continue;
                };
                if !assertion_role_closure
                    .get(asserted)
                    .is_some_and(|closure| closure.contains(&upper_role))
                {
                    continue;
                }
                for individual in [source, target] {
                    let Some(name) = nominal_names.get(individual) else {
                        continue;
                    };
                    if supers
                        .get(name.as_u32() as usize)
                        .is_some_and(|row| sources.iter().any(|source| row.contains(source)))
                    {
                        continue 'role;
                    }
                }
            }
            if !nominal_generated_roles.contains(&upper_role) {
                inactive_nonfunctional_overlaps.insert(upper_role);
                continue;
            }
            // Even when `upper_role` carries `ObjectHasValue` generators, its
            // upper cardinality cannot trigger nominal merges or push non-Top
            // fillers onto nominals when:
            // 1. `upper_role` has no inverse role and does not appear in any
            //    role chain;
            // 2. every upper-cardinality axiom on `upper_role` is named-LHS
            //    with `maximum >= 1`;
            // 3. no relevant nominal/ABox individual reaches any upper source;
            // 4. no complex-LHS forced generator reaches `upper_role`; and
            // 5. every named class inheriting an upper source has
            //    `has_value_count + non_top_existential_demand <= max`,
            //    `top_min_demand <= max`, and whenever `has_value_count > 0`,
            //    `non_top_existential_demand == 0` (so at most a `>=1 r.Top`
            //    anchor shares the nominal edge without propagating concepts).
            if nonfunctional_has_value_overlap_capacity_inert(
                ontology,
                upper_role,
                sources,
                &nominal_names,
                &supers,
            ) {
                inactive_nonfunctional_overlaps.insert(upper_role);
            }
        }
    }
    report.inactive_nonfunctional_identity_role_overlaps = inactive_nonfunctional_overlaps.len();

    let mut different_roots: FxSet<(usize, usize)> = FxSet::default();
    for individuals in different_groups {
        for (index, left) in individuals.iter().enumerate() {
            for right in &individuals[index + 1..] {
                let left = uf_find(&mut parent, left.as_u32() as usize);
                let right = uf_find(&mut parent, right.as_u32() as usize);
                if left == right {
                    report.same_different_conflicts += 1;
                } else {
                    different_roots.insert((left.min(right), left.max(right)));
                }
            }
        }
    }
    let relevant_roots: FxSet<usize> = relevant
        .iter()
        .map(|individual| uf_find(&mut parent, individual.as_u32() as usize))
        .collect();
    let relevant_roots: Vec<usize> = relevant_roots.into_iter().collect();
    for (index, &left) in relevant_roots.iter().enumerate() {
        for &right in &relevant_roots[index + 1..] {
            report.relevant_distinct_pairs += 1;
            if !different_roots.contains(&(left.min(right), left.max(right))) {
                report.missing_relevant_distinct_pairs += 1;
            }
        }
    }
    report.unsupported_functional_nominal_axioms = has_value_shapes
        .iter()
        .filter(|(role, named_lhs)| overlapping_safe_functional_roles.contains(role) && !*named_lhs)
        .count();
    for (_, axiom) in ontology.axioms() {
        report.functional_role_other_generators += match axiom {
            Axiom::SubClassOf(_, rhs) => {
                count_non_nominal_generators(rhs, &overlapping_safe_functional_roles)
            }
            Axiom::EquivalentClasses(parts) => parts
                .iter()
                .map(|part| count_non_nominal_generators(part, &overlapping_safe_functional_roles))
                .sum(),
            _ => 0,
        };
    }
    let active_overlapping_identity_roles: FxSet<RoleName> = overlapping_identity_roles
        .difference(&inactive_nonfunctional_overlaps)
        .copied()
        .collect();
    let overlapping_roles_are_direct_has_values = active_overlapping_identity_roles
        .iter()
        .all(|role| has_value_roles.contains(role));
    let functional_overlap_safe = active_overlapping_identity_roles
        .difference(&safe_functional_roles)
        .next()
        .is_none()
        && overlapping_roles_are_direct_has_values
        && report.missing_relevant_distinct_pairs == 0
        && report.projected_object_assertions == 0
        && report.unsupported_functional_nominal_axioms == 0
        && report.functional_role_other_generators == 0;
    let inactive_nonfunctional_overlap_safe = report.connected_functional_role_overlaps == 0
        && report.inactive_nonfunctional_identity_role_overlaps
            == report.connected_nonfunctional_identity_role_overlaps;
    report.certified_identity_safe = (report.connected_identity_role_overlaps == 0
        || functional_overlap_safe
        || inactive_nonfunctional_overlap_safe)
        && report.same_different_conflicts == 0
        && report.key_axioms == 0
        && report.negative_assertions == 0;
    report
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CardinalityProjectionReport {
    pub object_positive_axioms: usize,
    pub object_upper_axioms: usize,
    pub data_positive_axioms: usize,
    pub data_upper_axioms: usize,
    pub overlapping_object_generators: usize,
    pub overlapping_data_generators: usize,
    pub unsupported_generator_axioms: usize,
    pub relevant_unsupported_generator_axioms: usize,
    pub active_relevant_unsupported_generator_rows: usize,
    pub unsupported_generator_lhs_fully_evaluable: bool,
    pub capacity_safe_object_upper_axioms: usize,
    pub capacity_unsafe_object_upper_axioms: usize,
    pub equality_cover_safe_object_upper_axioms: usize,
    pub equality_cover_unsafe_object_upper_axioms: usize,
    pub max_object_generator_demand: u32,
    pub max_definitely_counted_object_generator_demand: u32,
    pub max_equality_cover_residual_demand: u32,
    pub scoped_data_max_one_safe: bool,
    pub equality_refinement_candidate_safe: bool,
    pub certified_multiplicity_safe: bool,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CardinalityEqualityRefinementReport {
    pub object_upper_axioms: usize,
    pub candidate_rows: usize,
    pub capacity_saturating_rows: usize,
    pub derived_existential_axioms: usize,
}

#[derive(Clone)]
struct ObjectCardinalityConstraint {
    source: ConceptName,
    role: RoleName,
    filler: Concept,
    minimum: Option<u32>,
    maximum: Option<u32>,
}

#[derive(Clone)]
struct ObjectValueGenerator {
    source: ConceptName,
    role: RoleName,
    filler: Concept,
    minimum: u32,
}

#[derive(Clone, Copy)]
struct DataCardinalityConstraint {
    source: ConceptName,
    property: DataPropertyName,
    minimum: Option<u32>,
    maximum: Option<u32>,
}

fn collect_cardinality_constraints(
    source: ConceptName,
    concept: &Concept,
    object: &mut Vec<ObjectCardinalityConstraint>,
    data: &mut Vec<DataCardinalityConstraint>,
) {
    match concept {
        Concept::And(parts) => {
            for part in parts {
                collect_cardinality_constraints(source, part, object, data);
            }
        }
        Concept::AtLeast(minimum, Role::Atomic(role), filler) => {
            object.push(ObjectCardinalityConstraint {
                source,
                role: *role,
                filler: filler.as_ref().clone(),
                minimum: Some(*minimum),
                maximum: None,
            });
        }
        Concept::AtMost(maximum, Role::Atomic(role), filler) => {
            object.push(ObjectCardinalityConstraint {
                source,
                role: *role,
                filler: filler.as_ref().clone(),
                minimum: None,
                maximum: Some(*maximum),
            });
        }
        Concept::DataMinCardinality(minimum, property, _) => {
            data.push(DataCardinalityConstraint {
                source,
                property: *property,
                minimum: Some(*minimum),
                maximum: None,
            });
        }
        Concept::DataMaxCardinality(maximum, property, _) => {
            data.push(DataCardinalityConstraint {
                source,
                property: *property,
                minimum: None,
                maximum: Some(*maximum),
            });
        }
        _ => {}
    }
}

fn collect_forced_value_generators(
    source: ConceptName,
    concept: &Concept,
    object: &mut Vec<ObjectValueGenerator>,
    data: &mut Vec<(ConceptName, DataPropertyName)>,
) {
    match concept {
        Concept::And(parts) => {
            for part in parts {
                collect_forced_value_generators(source, part, object, data);
            }
        }
        Concept::Exists(Role::Atomic(role), filler) => object.push(ObjectValueGenerator {
            source,
            role: *role,
            filler: filler.as_ref().clone(),
            minimum: 1,
        }),
        Concept::AtLeast(minimum @ 1.., Role::Atomic(role), filler) => {
            object.push(ObjectValueGenerator {
                source,
                role: *role,
                filler: filler.as_ref().clone(),
                minimum: *minimum,
            });
        }
        Concept::DataHasValue(property, _)
        | Concept::DataSomeValuesFrom(property, _)
        | Concept::DataMinCardinality(1.., property, _) => data.push((source, *property)),
        _ => {}
    }
}

fn collect_unsupported_generator_roles(
    concept: &Concept,
    object: &mut Vec<RoleName>,
    data: &mut Vec<DataPropertyName>,
) -> bool {
    match concept {
        Concept::And(parts) => parts
            .iter()
            .all(|part| collect_unsupported_generator_roles(part, object, data)),
        Concept::Exists(Role::Atomic(role), _) | Concept::AtLeast(1.., Role::Atomic(role), _) => {
            object.push(*role);
            true
        }
        Concept::DataHasValue(property, _)
        | Concept::DataSomeValuesFrom(property, _)
        | Concept::DataMinCardinality(1.., property, _) => {
            data.push(*property);
            true
        }
        Concept::Exists(_, _) | Concept::AtLeast(1.., _, _) => false,
        _ => true,
    }
}

fn collect_non_cardinality_generators(
    source: ConceptName,
    concept: &Concept,
    object: &mut Vec<(ConceptName, RoleName)>,
    data: &mut Vec<(ConceptName, DataPropertyName)>,
) {
    match concept {
        Concept::And(parts) => {
            for part in parts {
                collect_non_cardinality_generators(source, part, object, data);
            }
        }
        Concept::Exists(Role::Atomic(role), _) => object.push((source, *role)),
        Concept::DataHasValue(property, _) | Concept::DataSomeValuesFrom(property, _) => {
            data.push((source, *property));
        }
        _ => {}
    }
}

fn concept_forces_value(concept: &Concept) -> bool {
    match concept {
        Concept::Exists(_, _)
        | Concept::AtLeast(1.., _, _)
        | Concept::DataHasValue(..)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataMinCardinality(1.., _, _) => true,
        Concept::And(parts) => parts.iter().any(concept_forces_value),
        _ => false,
    }
}

fn scoped_data_max_one_projection_safe(ontology: &Ontology) -> bool {
    let mut saw_upper = false;
    fn inspect(concept: &Concept, saw_upper: &mut bool) -> bool {
        match concept {
            Concept::And(parts) => parts.iter().all(|part| inspect(part, saw_upper)),
            Concept::DataMinCardinality(
                minimum,
                _,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::RdfsLiteral,
                ),
            ) => *minimum <= 1,
            Concept::DataMaxCardinality(
                maximum,
                _,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::RdfsLiteral,
                ),
            ) => {
                *saw_upper = true;
                *maximum == 1
            }
            Concept::DataMinCardinality(..) | Concept::DataMaxCardinality(..) => false,
            _ => true,
        }
    }
    for (_, axiom) in ontology.axioms() {
        let valid = match axiom {
            Axiom::SubClassOf(_, rhs) => inspect(rhs, &mut saw_upper),
            Axiom::EquivalentClasses(parts) => {
                parts.iter().all(|part| inspect(part, &mut saw_upper))
            }
            _ => true,
        };
        if !valid {
            return false;
        }
    }
    saw_upper
}

fn named_sources_overlap(
    supers: &[FxSet<ConceptName>],
    left: ConceptName,
    right: ConceptName,
) -> bool {
    supers
        .iter()
        .any(|row| row.contains(&left) && row.contains(&right))
}

/// Same-direction atomic sub-role closure. Inverse pairs and chain members
/// are intentionally excluded: they can make cardinality constraints
/// dependent, but do not turn one outgoing edge into another outgoing role.
fn same_direction_role_supers(ontology: &Ontology) -> Vec<FxSet<RoleName>> {
    let role_count = ontology.interner().role_count();
    let mut supers: Vec<FxSet<RoleName>> = (0..role_count)
        .map(|raw| FxSet::from_iter([RoleName::from_raw(raw as u32)]))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(Role::Atomic(lower)),
                    Role::Atomic(upper),
                ) => {
                    let inherited = supers[upper.as_u32() as usize].clone();
                    let row = &mut supers[lower.as_u32() as usize];
                    let before = row.len();
                    row.extend(inherited);
                    changed |= row.len() != before;
                }
                Axiom::EquivalentObjectProperties(roles) => {
                    let atomic: Vec<_> = roles
                        .iter()
                        .filter_map(|role| match role {
                            Role::Atomic(role) => Some(*role),
                            Role::Inverse(_) | Role::Top => None,
                        })
                        .collect();
                    let union: FxSet<_> = atomic
                        .iter()
                        .flat_map(|role| supers[role.as_u32() as usize].iter().copied())
                        .collect();
                    for role in atomic {
                        let row = &mut supers[role.as_u32() as usize];
                        let before = row.len();
                        row.extend(union.iter().copied());
                        changed |= row.len() != before;
                    }
                }
                _ => {}
            }
        }
    }
    supers
}

fn canonical_row_satisfies_horn_concept(
    row: ConceptName,
    concept: &Concept,
    supers: &[FxSet<ConceptName>],
    edges: &FxMap<(RoleName, ConceptName), Vec<ConceptName>>,
) -> bool {
    match concept {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(named) => supers
            .get(row.as_u32() as usize)
            .is_some_and(|types| types.contains(named)),
        Concept::And(parts) => parts
            .iter()
            .all(|part| canonical_row_satisfies_horn_concept(row, part, supers, edges)),
        Concept::Exists(Role::Atomic(role), filler)
        | Concept::AtLeast(1, Role::Atomic(role), filler) => edges
            .get(&(*role, row))
            .into_iter()
            .flat_map(|targets| targets.iter().copied())
            .any(|target| canonical_row_satisfies_horn_concept(target, filler, supers, edges)),
        // Multiplicity, inverse expressions, universals, negation, nominals,
        // and data constraints need richer witnesses. Declining them keeps
        // this activation check a sound under-approximation only; callers may
        // use zero activity to discharge an over-approximate role warning only
        // when every unsupported LHS was fully evaluable.
        _ => false,
    }
}

fn canonical_horn_activation_evaluable(concept: &Concept) -> bool {
    match concept {
        Concept::Top | Concept::Bottom | Concept::Named(_) => true,
        Concept::And(parts) => parts.iter().all(canonical_horn_activation_evaluable),
        Concept::Exists(Role::Atomic(_), filler) | Concept::AtLeast(1, Role::Atomic(_), filler) => {
            canonical_horn_activation_evaluable(filler)
        }
        _ => false,
    }
}

/// Sufficient check that discarded cardinality multiplicity/upper bounds do
/// not meet another forced-value generator on any named source. The
/// projection retains positive existence and data-domain consequences; this
/// report isolates the remaining equality/counting interaction.
#[must_use]
pub fn cardinality_projection_report(ontology: &Ontology) -> CardinalityProjectionReport {
    let mut object = Vec::new();
    let mut data = Vec::new();
    let mut object_generators: Vec<ObjectValueGenerator> = Vec::new();
    let mut data_generators: Vec<(ConceptName, DataPropertyName)> = Vec::new();
    let mut object_non_cardinality_generators: Vec<(ConceptName, RoleName)> = Vec::new();
    let mut data_non_cardinality_generators: Vec<(ConceptName, DataPropertyName)> = Vec::new();
    let mut unsupported_generator_axioms = 0;
    let mut unsupported_generator_roles = Vec::new();
    let mut unsupported_generators = Vec::new();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(Concept::Named(source), rhs) => {
                collect_cardinality_constraints(*source, rhs, &mut object, &mut data);
                collect_forced_value_generators(
                    *source,
                    rhs,
                    &mut object_generators,
                    &mut data_generators,
                );
                collect_non_cardinality_generators(
                    *source,
                    rhs,
                    &mut object_non_cardinality_generators,
                    &mut data_non_cardinality_generators,
                );
            }
            Axiom::SubClassOf(lhs, rhs) if concept_forces_value(rhs) => {
                unsupported_generator_axioms += 1;
                unsupported_generators.push((lhs.clone(), rhs.clone()));
                let mut object_roles = Vec::new();
                let mut data_properties = Vec::new();
                let fully_indexed = collect_unsupported_generator_roles(
                    rhs,
                    &mut object_roles,
                    &mut data_properties,
                );
                unsupported_generator_roles.push((object_roles, data_properties, fully_indexed));
            }
            Axiom::EquivalentClasses(parts) => {
                for source in parts.iter().filter_map(|part| match part {
                    Concept::Named(source) => Some(*source),
                    _ => None,
                }) {
                    for consequence in parts {
                        collect_cardinality_constraints(
                            source,
                            consequence,
                            &mut object,
                            &mut data,
                        );
                        collect_forced_value_generators(
                            source,
                            consequence,
                            &mut object_generators,
                            &mut data_generators,
                        );
                        collect_non_cardinality_generators(
                            source,
                            consequence,
                            &mut object_non_cardinality_generators,
                            &mut data_non_cardinality_generators,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    let mut report = CardinalityProjectionReport {
        object_positive_axioms: object
            .iter()
            .filter(|constraint| constraint.minimum.is_some())
            .count(),
        object_upper_axioms: object
            .iter()
            .filter(|constraint| constraint.maximum.is_some())
            .count(),
        data_positive_axioms: data
            .iter()
            .filter(|constraint| constraint.minimum.is_some())
            .count(),
        data_upper_axioms: data
            .iter()
            .filter(|constraint| constraint.maximum.is_some())
            .count(),
        unsupported_generator_axioms,
        unsupported_generator_lhs_fully_evaluable: unsupported_generators
            .iter()
            .all(|(lhs, _)| canonical_horn_activation_evaluable(lhs)),
        ..CardinalityProjectionReport::default()
    };
    // With no number restriction in the source there is no discarded
    // multiplicity/upper-bound interaction to certify.  Avoid building and
    // classifying the full Horn projection merely to prove the empty case;
    // this matters for large nominal/universal ontologies such as ORE rank 30.
    if object.is_empty() && data.is_empty() {
        report.certified_multiplicity_safe = true;
        return report;
    }

    let projection = in_fragment_projection(ontology);
    let (supers, unsatisfiable, canonical_edges) =
        crate::el::classify_s_edges_with_cancel(&projection, None)
            .expect("uncancellable cardinality projection");
    let told = crate::told::ToldFacts::extract(&projection);
    let fillers_semantically_disjoint = |left: &Concept, right: &Concept| {
        let (Concept::Named(left), Concept::Named(right)) = (left, right) else {
            return false;
        };
        let Some(left_types) = supers.get(left.as_u32() as usize) else {
            return false;
        };
        let Some(right_types) = supers.get(right.as_u32() as usize) else {
            return false;
        };
        left_types.iter().any(|&left_type| {
            right_types
                .iter()
                .any(|&right_type| told.is_told_disjoint(left_type, right_type))
        })
    };
    let filler_definitely_subsumed = |left: &Concept, right: &Concept| match (left, right) {
        (_, Concept::Top) | (Concept::Bottom, _) => true,
        (Concept::Named(left), Concept::Named(right)) => {
            left == right
                || supers
                    .get(left.as_u32() as usize)
                    .is_some_and(|row| row.contains(right))
        }
        (Concept::And(parts), right) => parts
            .iter()
            .any(|part| part == right || matches!((part, right), (_, Concept::Top))),
        (left, right) => left == right,
    };
    let role_count = ontology.interner().role_count();
    let mut role_supers: Vec<FxSet<RoleName>> = (0..role_count)
        .map(|raw| FxSet::from_iter([RoleName::from_raw(raw as u32)]))
        .collect();
    let data_property_count = ontology.interner().data_property_count();
    let mut data_supers: Vec<FxSet<DataPropertyName>> = (0..data_property_count)
        .map(|raw| FxSet::from_iter([DataPropertyName::from_raw(raw as u32)]))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                    if let (Some(lhs), Some(rhs)) = (lhs.name(), rhs.name()) {
                        let inherited = role_supers[rhs.as_u32() as usize].clone();
                        let before = role_supers[lhs.as_u32() as usize].len();
                        role_supers[lhs.as_u32() as usize].extend(inherited);
                        changed |= role_supers[lhs.as_u32() as usize].len() != before;
                    }
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
                    if let Some(rhs) = rhs.name() {
                        let inherited = role_supers[rhs.as_u32() as usize].clone();
                        for member in chain {
                            if let Some(member) = member.name() {
                                let before = role_supers[member.as_u32() as usize].len();
                                role_supers[member.as_u32() as usize]
                                    .extend(inherited.iter().copied());
                                changed |= role_supers[member.as_u32() as usize].len() != before;
                            }
                        }
                    }
                }
                Axiom::EquivalentObjectProperties(roles) => {
                    let union: FxSet<RoleName> = roles
                        .iter()
                        .filter_map(|role| role.name())
                        .flat_map(|role| role_supers[role.as_u32() as usize].iter().copied())
                        .collect();
                    for role in roles.iter().filter_map(|role| role.name()) {
                        let before = role_supers[role.as_u32() as usize].len();
                        role_supers[role.as_u32() as usize].extend(union.iter().copied());
                        changed |= role_supers[role.as_u32() as usize].len() != before;
                    }
                }
                Axiom::InverseObjectProperties(left, right) => {
                    if let (Some(left), Some(right)) = (left.name(), right.name()) {
                        let union: FxSet<RoleName> = role_supers[left.as_u32() as usize]
                            .union(&role_supers[right.as_u32() as usize])
                            .copied()
                            .collect();
                        for role in [left, right] {
                            let before = role_supers[role.as_u32() as usize].len();
                            role_supers[role.as_u32() as usize].extend(union.iter().copied());
                            changed |= role_supers[role.as_u32() as usize].len() != before;
                        }
                    }
                }
                Axiom::SubDataPropertyOf(lower, upper) => {
                    let inherited = data_supers[upper.as_u32() as usize].clone();
                    let before = data_supers[lower.as_u32() as usize].len();
                    data_supers[lower.as_u32() as usize].extend(inherited);
                    changed |= data_supers[lower.as_u32() as usize].len() != before;
                }
                Axiom::EquivalentDataProperties(properties) => {
                    let union: FxSet<DataPropertyName> = properties
                        .iter()
                        .flat_map(|property| {
                            data_supers[property.as_u32() as usize].iter().copied()
                        })
                        .collect();
                    for property in properties {
                        let before = data_supers[property.as_u32() as usize].len();
                        data_supers[property.as_u32() as usize].extend(union.iter().copied());
                        changed |= data_supers[property.as_u32() as usize].len() != before;
                    }
                }
                _ => {}
            }
        }
    }
    let equality_role_supers = same_direction_role_supers(ontology);
    report.relevant_unsupported_generator_axioms = unsupported_generator_roles
        .iter()
        .filter(|(object_roles, data_properties, fully_indexed)| {
            !fully_indexed
                || object_roles.iter().any(|role| {
                    object.iter().any(|upper| {
                        upper.maximum.is_some()
                            && role_supers[role.as_u32() as usize].contains(&upper.role)
                    })
                })
                || data_properties.iter().any(|property| {
                    data.iter().any(|upper| {
                        upper.maximum.is_some()
                            && data_supers[property.as_u32() as usize].contains(&upper.property)
                    })
                })
        })
        .count();
    if tracing::enabled!(target: "sroiq::shif::cardinality", tracing::Level::DEBUG) {
        for (object_roles, data_properties, fully_indexed) in &unsupported_generator_roles {
            let relevant = !*fully_indexed
                || object_roles.iter().any(|role| {
                    object.iter().any(|upper| {
                        upper.maximum.is_some()
                            && role_supers[role.as_u32() as usize].contains(&upper.role)
                    })
                })
                || data_properties.iter().any(|property| {
                    data.iter().any(|upper| {
                        upper.maximum.is_some()
                            && data_supers[property.as_u32() as usize].contains(&upper.property)
                    })
                });
            if relevant {
                let object_roles: Vec<_> = object_roles
                    .iter()
                    .map(|role| {
                        ontology
                            .interner()
                            .resolve_role(*role)
                            .unwrap_or("<unknown>")
                    })
                    .collect();
                tracing::debug!(
                    target: "sroiq::shif::cardinality",
                    ?object_roles,
                    data_properties = data_properties.len(),
                    fully_indexed,
                    "relevant complex-left forced generator"
                );
            }
        }
    }
    if report.unsupported_generator_lhs_fully_evaluable && !unsupported_generators.is_empty() {
        let bounded_rows: FxSet<ConceptName> = supers
            .iter()
            .enumerate()
            .filter_map(|(raw, row)| {
                object
                    .iter()
                    .any(|upper| upper.maximum.is_some() && row.contains(&upper.source))
                    .then_some(ConceptName::from_raw(raw as u32))
            })
            .collect();
        let mut activation_roles = FxSet::default();
        for (lhs, _) in &unsupported_generators {
            collect_edge_generating_roles(lhs, &mut activation_roles);
        }
        let mut activation_edges: FxMap<(RoleName, ConceptName), Vec<ConceptName>> =
            FxMap::default();
        for &(role, edge_source, target) in &canonical_edges {
            if bounded_rows.contains(&edge_source) && activation_roles.contains(&role) {
                activation_edges
                    .entry((role, edge_source))
                    .or_default()
                    .push(target);
            }
        }
        for (lhs, rhs) in &unsupported_generators {
            for &row_name in &bounded_rows {
                if !canonical_row_satisfies_horn_concept(row_name, lhs, &supers, &activation_edges)
                {
                    continue;
                }
                let mut row_generators = Vec::new();
                let mut ignored_data = Vec::new();
                collect_forced_value_generators(
                    row_name,
                    rhs,
                    &mut row_generators,
                    &mut ignored_data,
                );
                let row_types = &supers[row_name.as_u32() as usize];
                if row_generators.iter().any(|generator| {
                    object.iter().any(|upper| {
                        upper.maximum.is_some()
                            && row_types.contains(&upper.source)
                            && equality_role_supers[generator.role.as_u32() as usize]
                                .contains(&upper.role)
                            && !fillers_semantically_disjoint(&generator.filler, &upper.filler)
                    })
                }) {
                    report.active_relevant_unsupported_generator_rows += 1;
                }
            }
        }
    }
    for upper in object
        .iter()
        .filter(|constraint| constraint.maximum.is_some())
    {
        let maximum = upper.maximum.expect("filtered upper bound");
        let same_source_lowers: Vec<&ObjectCardinalityConstraint> = object
            .iter()
            .filter(|constraint| {
                constraint.source == upper.source
                    && constraint.role == upper.role
                    && constraint.minimum.is_some()
            })
            .collect();
        if same_source_lowers.len() > 1 {
            report.overlapping_object_generators += 1;
        }
        for lower in same_source_lowers {
            let minimum = lower.minimum.expect("filtered lower bound");
            if minimum > maximum {
                report.overlapping_object_generators += 1;
            }
        }
        report.overlapping_object_generators += object_non_cardinality_generators
            .iter()
            .filter(|(source, role)| {
                *source == upper.source && role_supers[role.as_u32() as usize].contains(&upper.role)
            })
            .count();
        for generator in &object_generators {
            if role_supers[generator.role.as_u32() as usize].contains(&upper.role)
                && generator.source != upper.source
                && named_sources_overlap(&supers, upper.source, generator.source)
            {
                report.overlapping_object_generators += 1;
            }
        }

        let anchor_minimum = object
            .iter()
            .filter_map(|constraint| {
                (constraint.source == upper.source
                    && constraint.role == upper.role
                    && constraint.filler == upper.filler)
                    .then_some(constraint.minimum)
                    .flatten()
            })
            .max()
            .unwrap_or(0);
        let max_demand = supers
            .iter()
            .enumerate()
            .filter(|(raw, row)| {
                row.contains(&upper.source)
                    && !unsatisfiable.contains(&ConceptName::from_raw(*raw as u32))
            })
            .map(|(_, row)| {
                object_generators
                    .iter()
                    .filter(|generator| {
                        row.contains(&generator.source)
                            && role_supers[generator.role.as_u32() as usize].contains(&upper.role)
                            && !fillers_semantically_disjoint(&generator.filler, &upper.filler)
                            && !(generator.source == upper.source
                                && generator.role == upper.role
                                && generator.filler == upper.filler
                                && generator.minimum == anchor_minimum)
                    })
                    .fold(0_u32, |total, generator| {
                        total.saturating_add(generator.minimum)
                    })
            })
            .max()
            .unwrap_or(0);
        let max_definitely_counted_demand = supers
            .iter()
            .enumerate()
            .filter(|(raw, row)| {
                row.contains(&upper.source)
                    && !unsatisfiable.contains(&ConceptName::from_raw(*raw as u32))
            })
            .map(|(_, row)| {
                object_generators
                    .iter()
                    .filter(|generator| {
                        row.contains(&generator.source)
                            && role_supers[generator.role.as_u32() as usize].contains(&upper.role)
                            && filler_definitely_subsumed(&generator.filler, &upper.filler)
                            && !(generator.source == upper.source
                                && generator.role == upper.role
                                && generator.filler == upper.filler
                                && generator.minimum == anchor_minimum)
                    })
                    .fold(0_u32, |total, generator| {
                        total.saturating_add(generator.minimum)
                    })
            })
            .max()
            .unwrap_or(0);
        report.max_object_generator_demand = report.max_object_generator_demand.max(max_demand);
        report.max_definitely_counted_object_generator_demand = report
            .max_definitely_counted_object_generator_demand
            .max(max_definitely_counted_demand);
        let capacity_safe = anchor_minimum <= maximum && max_demand <= maximum;
        let equality_cover_safe = anchor_minimum <= maximum
            && supers
                .iter()
                .enumerate()
                .filter(|(raw, row)| {
                    row.contains(&upper.source)
                        && !unsatisfiable.contains(&ConceptName::from_raw(*raw as u32))
                })
                .all(|(_, row)| {
                    let possible_demand = object_generators
                        .iter()
                        .filter(|generator| {
                            row.contains(&generator.source)
                                && equality_role_supers[generator.role.as_u32() as usize]
                                    .contains(&upper.role)
                                && !fillers_semantically_disjoint(&generator.filler, &upper.filler)
                                && !(generator.source == upper.source
                                    && generator.role == upper.role
                                    && generator.filler == upper.filler
                                    && generator.minimum == anchor_minimum)
                        })
                        .map(|generator| generator.minimum)
                        .fold(0_u32, u32::saturating_add);
                    if possible_demand <= maximum {
                        return true;
                    }
                    let definitely_counted: Vec<_> = object_generators
                        .iter()
                        .filter(|generator| {
                            row.contains(&generator.source)
                                && equality_role_supers[generator.role.as_u32() as usize]
                                    .contains(&upper.role)
                                && filler_definitely_subsumed(&generator.filler, &upper.filler)
                        })
                        .collect();
                    let has_cover = definitely_counted
                        .iter()
                        .any(|generator| generator.minimum >= maximum && maximum > 0);
                    let residual = definitely_counted
                        .iter()
                        .filter(|generator| generator.minimum < maximum)
                        .map(|generator| generator.minimum)
                        .fold(0_u32, u32::saturating_add);
                    report.max_equality_cover_residual_demand =
                        report.max_equality_cover_residual_demand.max(residual);
                    has_cover && residual <= maximum
                });
        if tracing::enabled!(target: "sroiq::shif::cardinality", tracing::Level::DEBUG) {
            if let Some(row) = supers
                .iter()
                .enumerate()
                .filter(|(raw, row)| {
                    row.contains(&upper.source)
                        && !unsatisfiable.contains(&ConceptName::from_raw(*raw as u32))
                })
                .map(|(_, row)| row)
                .find(|row| {
                    object_generators
                        .iter()
                        .filter(|generator| {
                            row.contains(&generator.source)
                                && role_supers[generator.role.as_u32() as usize]
                                    .contains(&upper.role)
                                && !fillers_semantically_disjoint(&generator.filler, &upper.filler)
                                && !(generator.source == upper.source
                                    && generator.role == upper.role
                                    && generator.filler == upper.filler
                                    && generator.minimum == anchor_minimum)
                        })
                        .map(|generator| generator.minimum)
                        .fold(0_u32, u32::saturating_add)
                        == max_demand
                })
            {
                let generators: Vec<_> = object_generators
                    .iter()
                    .filter(|generator| {
                        row.contains(&generator.source)
                            && role_supers[generator.role.as_u32() as usize].contains(&upper.role)
                            && !fillers_semantically_disjoint(&generator.filler, &upper.filler)
                            && !(generator.source == upper.source
                                && generator.role == upper.role
                                && generator.filler == upper.filler
                                && generator.minimum == anchor_minimum)
                    })
                    .map(|generator| {
                        (
                            ontology
                                .interner()
                                .resolve_concept(generator.source)
                                .unwrap_or("<unknown>"),
                            ontology
                                .interner()
                                .resolve_role(generator.role)
                                .unwrap_or("<unknown>"),
                            &generator.filler,
                            generator.minimum,
                        )
                    })
                    .collect();
                tracing::debug!(
                    target: "sroiq::shif::cardinality",
                    source = ontology
                        .interner()
                        .resolve_concept(upper.source)
                        .unwrap_or("<unknown>"),
                    ?generators,
                    "maximum-demand generator row"
                );
            }
        }
        tracing::debug!(
            target: "sroiq::shif::cardinality",
            source = ontology
                .interner()
                .resolve_concept(upper.source)
                .unwrap_or("<unknown>"),
            role = ontology
                .interner()
                .resolve_role(upper.role)
                .unwrap_or("<unknown>"),
            maximum,
            anchor_minimum,
            max_demand,
            max_definitely_counted_demand,
            capacity_safe,
            "checked object upper-bound capacity"
        );
        if capacity_safe {
            report.capacity_safe_object_upper_axioms += 1;
        } else {
            report.capacity_unsafe_object_upper_axioms += 1;
        }
        if equality_cover_safe {
            report.equality_cover_safe_object_upper_axioms += 1;
        } else {
            report.equality_cover_unsafe_object_upper_axioms += 1;
        }
    }
    for upper in data
        .iter()
        .filter(|constraint| constraint.maximum.is_some())
    {
        let maximum = upper.maximum.expect("filtered upper bound");
        let same_source_lowers: Vec<&DataCardinalityConstraint> = data
            .iter()
            .filter(|constraint| {
                constraint.source == upper.source
                    && constraint.property == upper.property
                    && constraint.minimum.is_some()
            })
            .collect();
        if same_source_lowers.len() > 1 {
            report.overlapping_data_generators += 1;
        }
        for lower in same_source_lowers {
            let minimum = lower.minimum.expect("filtered lower bound");
            if minimum > maximum {
                report.overlapping_data_generators += 1;
            }
        }
        report.overlapping_data_generators += data_non_cardinality_generators
            .iter()
            .filter(|(source, property)| {
                *source == upper.source
                    && data_supers[property.as_u32() as usize].contains(&upper.property)
            })
            .count();
        for &(source, property) in &data_generators {
            if data_supers[property.as_u32() as usize].contains(&upper.property)
                && source != upper.source
                && named_sources_overlap(&supers, upper.source, source)
            {
                report.overlapping_data_generators += 1;
            }
        }
    }
    let data_multiplicity_safe =
        report.overlapping_data_generators == 0 || scoped_data_max_one_projection_safe(ontology);
    report.certified_multiplicity_safe = report.capacity_unsafe_object_upper_axioms == 0
        && data_multiplicity_safe
        && report.relevant_unsupported_generator_axioms == 0;
    report.scoped_data_max_one_safe =
        report.overlapping_data_generators != 0 && scoped_data_max_one_projection_safe(ontology);
    report.equality_refinement_candidate_safe = report.equality_cover_unsafe_object_upper_axioms
        == 0
        && data_multiplicity_safe
        && (report.relevant_unsupported_generator_axioms == 0
            || (report.unsupported_generator_lhs_fully_evaluable
                && report.active_relevant_unsupported_generator_rows == 0));
    report
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DataProjectionReport {
    pub property_assertions: usize,
    pub has_value_restrictions: usize,
    pub universal_positive_cardinalities: usize,
    pub universal_upper_cardinalities: usize,
    pub checked_literal_range_memberships: usize,
    pub invalid_literal_range_memberships: usize,
    pub checker_errors: usize,
    pub unsupported_data_ranges: usize,
    pub unsupported_data_axioms: usize,
    pub functional_properties: usize,
    pub functional_has_value_restrictions: usize,
    pub functional_distinct_values: usize,
    pub unsupported_functional_interactions: usize,
    pub certified_taxonomy_safe: bool,
}

fn count_functional_data_restrictions(
    concept: &Concept,
    functional: &FxSet<DataPropertyName>,
) -> usize {
    match concept {
        Concept::DataSomeValuesFrom(property, _)
        | Concept::DataAllValuesFrom(property, _)
        | Concept::DataHasValue(property, _)
        | Concept::DataMinCardinality(_, property, _)
        | Concept::DataMaxCardinality(_, property, _) => usize::from(functional.contains(property)),
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => count_functional_data_restrictions(inner, functional),
        Concept::And(parts) | Concept::Or(parts) => parts
            .iter()
            .map(|part| count_functional_data_restrictions(part, functional))
            .sum(),
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_) => 0,
    }
}

fn inherited_data_property_ranges(
    ontology: &Ontology,
) -> Vec<Vec<sroiq_syntax::datatype::DataRange>> {
    let count = ontology.interner().data_property_count();
    let mut supers = vec![BTreeSet::new(); count];
    for (raw, row) in supers.iter_mut().enumerate() {
        row.insert(DataPropertyName::from_raw(raw as u32));
    }
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubDataPropertyOf(sub, sup) => {
                supers[sub.as_u32() as usize].insert(*sup);
            }
            Axiom::EquivalentDataProperties(properties) => {
                for &left in properties {
                    supers[left.as_u32() as usize].extend(properties.iter().copied());
                }
            }
            _ => {}
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for raw in 0..count {
            let inherited: Vec<DataPropertyName> = supers[raw]
                .iter()
                .flat_map(|property| supers[property.as_u32() as usize].iter().copied())
                .collect();
            let before = supers[raw].len();
            supers[raw].extend(inherited);
            changed |= supers[raw].len() != before;
        }
    }
    let mut direct = vec![Vec::new(); count];
    for (_, axiom) in ontology.axioms() {
        if let Axiom::DataPropertyRange(property, range) = axiom {
            direct[property.as_u32() as usize].push(range.clone());
        }
    }
    let mut inherited = vec![Vec::new(); count];
    for raw in 0..count {
        for property in &supers[raw] {
            inherited[raw].extend(direct[property.as_u32() as usize].iter().cloned());
        }
    }
    inherited
}

fn inspect_data_restriction(
    concept: &Concept,
    ranges: &[Vec<sroiq_syntax::datatype::DataRange>],
    registry: &sroiq_syntax::datatype::CheckerRegistry,
    max_min_card: &mut FxMap<DataPropertyName, u32>,
    report: &mut DataProjectionReport,
) {
    match concept {
        Concept::And(parts) => {
            for part in parts {
                inspect_data_restriction(part, ranges, registry, max_min_card, report);
            }
        }
        Concept::DataHasValue(property, literal) => {
            report.has_value_restrictions += 1;
            report.checked_literal_range_memberships += 1;
            let own_range = sroiq_syntax::datatype::DataRange::Datatype(literal.datatype.clone());
            match own_range.satisfies(literal, registry) {
                Ok(true) => {}
                Ok(false) => report.invalid_literal_range_memberships += 1,
                Err(_) => report.checker_errors += 1,
            }
            for range in &ranges[property.as_u32() as usize] {
                report.checked_literal_range_memberships += 1;
                match range.satisfies(literal, registry) {
                    Ok(true) => {}
                    Ok(false) => report.invalid_literal_range_memberships += 1,
                    Err(_) => report.checker_errors += 1,
                }
            }
        }
        Concept::DataMinCardinality(
            min @ 1..,
            property,
            sroiq_syntax::datatype::DataRange::Datatype(
                sroiq_syntax::datatype::Datatype::RdfsLiteral,
            ),
        ) => {
            report.universal_positive_cardinalities += 1;
            let entry = max_min_card.entry(*property).or_insert(0);
            *entry = (*entry).max(*min);
        }
        Concept::DataMaxCardinality(
            _,
            _,
            sroiq_syntax::datatype::DataRange::Datatype(
                sroiq_syntax::datatype::Datatype::RdfsLiteral,
            ),
        ) => {
            report.universal_upper_cardinalities += 1;
        }
        Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataMinCardinality(1.., _, _)
        | Concept::DataMaxCardinality(_, _, _) => report.unsupported_data_axioms += 1,
        _ => {}
    }
}

/// Soundness guard proving that no axiom in `ontology` can equate two distinct
/// named individuals in the canonical model (no `SameIndividual`, `HasKey`,
/// `InverseFunctionalObjectProperty`, `Nominal`/`OneOf`, `AtMost`, or active
/// `FunctionalObjectProperty` merges). When this holds, conflict-free ABox
/// `DataPropertyAssertion`s on `FunctionalDataProperty` roles cannot collide
/// via individual merging.
fn no_individual_equality_merges(ontology: &Ontology) -> bool {
    let mut functional_obj_roles: FxSet<RoleName> = FxSet::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SameIndividual(inds) if inds.len() >= 2 => return false,
            Axiom::HasKey(..)
            | Axiom::InverseFunctionalObjectProperty(_)
            | Axiom::DlSafeRule(..) => return false,
            Axiom::FunctionalObjectProperty(Role::Atomic(r)) => {
                functional_obj_roles.insert(*r);
            }
            Axiom::FunctionalObjectProperty(_) => return false,
            _ => {}
        }
    }

    fn concept_has_equality_or_func_gen(c: &Concept, func_roles: &FxSet<RoleName>) -> bool {
        match c {
            Concept::Nominal(_) | Concept::AtMost(..) => true,
            Concept::Exists(role, inner) | Concept::AtLeast(1.., role, inner) => {
                role.name().is_some_and(|r| func_roles.contains(&r))
                    || concept_has_equality_or_func_gen(inner, func_roles)
            }
            Concept::Not(inner)
            | Concept::Forall(_, inner)
            | Concept::AtLeast(0, _, inner) => concept_has_equality_or_func_gen(inner, func_roles),
            Concept::And(parts) | Concept::Or(parts) => parts
                .iter()
                .any(|p| concept_has_equality_or_func_gen(p, func_roles)),
            _ => false,
        }
    }

    let mut func_targets: FxMap<(RoleName, IndividualName), IndividualName> = FxMap::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => {
                if concept_has_equality_or_func_gen(lhs, &functional_obj_roles)
                    || concept_has_equality_or_func_gen(rhs, &functional_obj_roles)
                {
                    return false;
                }
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                if parts
                    .iter()
                    .any(|p| concept_has_equality_or_func_gen(p, &functional_obj_roles))
                {
                    return false;
                }
            }
            Axiom::ObjectPropertyDomain(_, c)
            | Axiom::ObjectPropertyRange(_, c)
            | Axiom::DataPropertyDomain(_, c)
            | Axiom::ClassAssertion(c, _) => {
                if concept_has_equality_or_func_gen(c, &functional_obj_roles) {
                    return false;
                }
            }
            Axiom::SubObjectPropertyOf(_, sup) if !functional_obj_roles.is_empty() => {
                if sup.name().is_some_and(|r| functional_obj_roles.contains(&r)) {
                    return false;
                }
            }
            Axiom::EquivalentObjectProperties(roles) if !functional_obj_roles.is_empty() => {
                if roles
                    .iter()
                    .any(|role| role.name().is_some_and(|r| functional_obj_roles.contains(&r)))
                {
                    return false;
                }
            }
            Axiom::InverseObjectProperties(a, b) if !functional_obj_roles.is_empty() => {
                if a.name().is_some_and(|r| functional_obj_roles.contains(&r))
                    || b.name().is_some_and(|r| functional_obj_roles.contains(&r))
                {
                    return false;
                }
            }
            Axiom::SymmetricObjectProperty(role)
            | Axiom::TransitiveObjectProperty(role)
            | Axiom::ReflexiveObjectProperty(role)
                if !functional_obj_roles.is_empty() =>
            {
                if role
                    .name()
                    .is_some_and(|r| functional_obj_roles.contains(&r))
                {
                    return false;
                }
            }
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), subj, obj)
                if functional_obj_roles.contains(r) =>
            {
                if let Some(&prev) = func_targets.get(&(*r, *subj)) {
                    if prev != *obj {
                        return false;
                    }
                } else {
                    func_targets.insert((*r, *subj), *obj);
                }
            }
            Axiom::ObjectPropertyAssertion(Role::Inverse(r), _, _)
                if functional_obj_roles.contains(r) =>
            {
                return false;
            }
            _ => {}
        }
    }
    true
}

/// Validate the datatype slice discarded by the Horn projection. Domains are
/// materialised separately; this gate checks that concrete values satisfy all
/// inherited ranges and rejects datatype constructs whose equality or
/// complement semantics could still change the named taxonomy.
#[must_use]
pub fn data_projection_report(ontology: &Ontology) -> DataProjectionReport {
    let ranges = inherited_data_property_ranges(ontology);
    let registry = sroiq_syntax::datatype::CheckerRegistry::new();
    let functional: FxSet<DataPropertyName> = ontology
        .axioms()
        .filter_map(|(_, axiom)| match axiom {
            Axiom::FunctionalDataProperty(property) => Some(*property),
            _ => None,
        })
        .collect();
    let mut report = DataProjectionReport {
        functional_properties: functional.len(),
        ..DataProjectionReport::default()
    };
    let mut functional_values: FxMap<DataPropertyName, FxSet<sroiq_syntax::datatype::Literal>> =
        FxMap::default();
    let mut asserted_func_values: FxMap<
        (DataPropertyName, IndividualName),
        sroiq_syntax::datatype::Literal,
    > = FxMap::default();
    let mut func_dp_with_assertions: FxSet<DataPropertyName> = FxSet::default();
    let mut func_dp_with_tbox_restrictions: FxSet<DataPropertyName> = FxSet::default();
    let mut max_min_card: FxMap<DataPropertyName, u32> = FxMap::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(_, rhs) => {
                inspect_data_restriction(rhs, &ranges, &registry, &mut max_min_card, &mut report);
                let restrictions = count_functional_data_restrictions(rhs, &functional);
                let recognized = match axiom {
                    Axiom::SubClassOf(
                        Concept::Named(_),
                        Concept::DataHasValue(property, literal),
                    ) if functional.contains(property) => {
                        report.functional_has_value_restrictions += 1;
                        func_dp_with_tbox_restrictions.insert(*property);
                        functional_values
                            .entry(*property)
                            .or_default()
                            .insert(registry.canonicalize_value(literal));
                        1
                    }
                    _ => 0,
                };
                report.unsupported_functional_interactions +=
                    restrictions.saturating_sub(recognized);
            }
            Axiom::EquivalentClasses(parts) => {
                for part in parts {
                    inspect_data_restriction(
                        part,
                        &ranges,
                        &registry,
                        &mut max_min_card,
                        &mut report,
                    );
                    report.unsupported_functional_interactions +=
                        count_functional_data_restrictions(part, &functional);
                }
            }
            Axiom::DataPropertyAssertion(property, individual, literal) => {
                report.property_assertions += 1;
                report.checked_literal_range_memberships += 1;
                let own_range =
                    sroiq_syntax::datatype::DataRange::Datatype(literal.datatype.clone());
                match own_range.satisfies(literal, &registry) {
                    Ok(true) => {}
                    Ok(false) => report.invalid_literal_range_memberships += 1,
                    Err(_) => report.checker_errors += 1,
                }
                for range in &ranges[property.as_u32() as usize] {
                    report.checked_literal_range_memberships += 1;
                    match range.satisfies(literal, &registry) {
                        Ok(true) => {}
                        Ok(false) => report.invalid_literal_range_memberships += 1,
                        Err(_) => report.checker_errors += 1,
                    }
                }
                if functional.contains(property) {
                    func_dp_with_assertions.insert(*property);
                    let canon = registry.canonicalize_value(literal);
                    if let Some(prev) = asserted_func_values.get(&(*property, *individual)) {
                        if *prev != canon {
                            report.unsupported_functional_interactions += 1;
                        }
                    } else {
                        asserted_func_values.insert((*property, *individual), canon);
                    }
                }
            }
            Axiom::DataPropertyRange(
                _,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::Custom(_),
                ),
            )
            | Axiom::DataPropertyRange(
                _,
                sroiq_syntax::datatype::DataRange::Restriction { .. }
                | sroiq_syntax::datatype::DataRange::Intersection(_)
                | sroiq_syntax::datatype::DataRange::Union(_)
                | sroiq_syntax::datatype::DataRange::Complement(_),
            ) => report.unsupported_data_ranges += 1,
            Axiom::DataPropertyRange(_, sroiq_syntax::datatype::DataRange::OneOf(_)) => {
                // Validated below across the property's full inherited range
                // intersection and minimum-cardinality demand.
            }
            Axiom::FunctionalDataProperty(..) => {}
            Axiom::SubDataPropertyOf(left, right)
                if functional.contains(left) || functional.contains(right) =>
            {
                report.unsupported_functional_interactions += 1;
            }
            Axiom::EquivalentDataProperties(properties)
                if properties
                    .iter()
                    .any(|property| functional.contains(property)) =>
            {
                report.unsupported_functional_interactions += 1;
            }
            Axiom::NegativeDataPropertyAssertion(..)
            | Axiom::DisjointDataProperties(..)
            | Axiom::DatatypeDefinition(..) => report.unsupported_data_axioms += 1,
            _ => {}
        }
    }
    // Validate every property whose inherited ranges include a finite
    // `DataRange::OneOf`: the intersection of all its inherited ranges must
    // contain at least `max(1, max_min_card[p])` distinct valid canonical
    // literals, ensuring every `>=n p.rdfs:Literal` and Horn-model extension
    // can assign values strictly inside the enumerated range.
    for (raw, property_ranges) in ranges.iter().enumerate() {
        let Some(first_one_of) = property_ranges.iter().find_map(|range| match range {
            sroiq_syntax::datatype::DataRange::OneOf(literals) => Some(literals),
            _ => None,
        }) else {
            continue;
        };
        let property = DataPropertyName::from_raw(raw as u32);
        let mut valid_values: FxSet<sroiq_syntax::datatype::Literal> = FxSet::default();
        for literal in first_one_of {
            let own_range = sroiq_syntax::datatype::DataRange::Datatype(literal.datatype.clone());
            let own_ok = match own_range.satisfies(literal, &registry) {
                Ok(ok) => ok,
                Err(_) => {
                    report.checker_errors += 1;
                    false
                }
            };
            if !own_ok {
                continue;
            }
            let mut all_ok = true;
            for range in property_ranges {
                match range.satisfies(literal, &registry) {
                    Ok(true) => {}
                    Ok(false) => {
                        all_ok = false;
                        break;
                    }
                    Err(_) => {
                        report.checker_errors += 1;
                        all_ok = false;
                        break;
                    }
                }
            }
            if all_ok {
                valid_values.insert(registry.canonicalize_value(literal));
            }
        }
        let required = max_min_card.get(&property).copied().unwrap_or(0).max(1) as usize;
        if valid_values.len() < required {
            report.unsupported_data_ranges += 1;
        }
    }
    if !func_dp_with_assertions.is_empty()
        && (!no_individual_equality_merges(ontology)
            || func_dp_with_assertions
                .iter()
                .any(|prop| func_dp_with_tbox_restrictions.contains(prop)))
    {
        report.unsupported_functional_interactions += func_dp_with_assertions.len();
    }
    report.functional_distinct_values = functional_values.values().map(FxSet::len).sum();
    report.certified_taxonomy_safe = report.invalid_literal_range_memberships == 0
        && report.checker_errors == 0
        && report.unsupported_data_ranges == 0
        && report.unsupported_data_axioms == 0
        && report.unsupported_functional_interactions == 0;
    report
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct UniversalWitnessProjectionReport {
    pub named_universal_axioms: usize,
    pub source_inactive_axioms: usize,
    pub source_active_axioms: usize,
    pub required_witness_edges: usize,
    pub already_satisfied_witness_edges: usize,
    pub unsatisfied_witness_edges: usize,
    pub composition_sensitive_axioms: usize,
    pub inverse_sensitive_axioms: usize,
    pub functional_sensitive_axioms: usize,
    pub inverse_sensitive_witnesses: usize,
    pub inverse_return_obligations: usize,
    pub satisfied_inverse_return_obligations: usize,
    pub unsatisfied_inverse_return_obligations: usize,
    pub certified_inverse_return_closure: bool,
    pub certified_required_witnesses: bool,
    pub certified_edge_local_completion: bool,
}

/// Stronger than source-activity alone: checks the chase's concrete required
/// witnesses. Each edge required for a named universal must either already have
/// the filler in its closed target row or be safe for edge-local Horn closure.
/// Composition and equality interactions remain fail-closed; inverse roles are
/// admitted only after exact local closure proves every return obligation is
/// already present on the source row (or the source is already unsatisfiable).
type SharedProjectionSat = (
    crate::el::SaturatedProjection,
    Vec<FxSet<ConceptName>>,
    FxSet<ConceptName>,
    Vec<(RoleName, ConceptName, ConceptName)>,
);

#[must_use]
pub fn universal_witness_projection_report(
    ontology: &Ontology,
) -> UniversalWitnessProjectionReport {
    universal_witness_projection_report_with_shared_sat(ontology, None)
}

fn universal_witness_projection_report_with_shared_sat(
    ontology: &Ontology,
    shared_sat: Option<(&Ontology, &mut SharedProjectionSat)>,
) -> UniversalWitnessProjectionReport {
    let supported_universal_filler = |filler: &Concept| {
        matches!(filler, Concept::Named(_))
            || matches!(
                filler,
                Concept::Or(branches)
                    if !branches.is_empty()
                        && branches.iter().all(|branch| {
                            matches!(branch, Concept::Named(_) | Concept::Nominal(_))
                        })
            )
    };
    let has_named_universal = ontology.axioms().any(|(_, axiom)| {
        matches!(
            axiom,
            Axiom::SubClassOf(
                Concept::Named(_),
                Concept::Forall(Role::Atomic(_), filler)
            ) if supported_universal_filler(filler.as_ref())
        )
    });
    if !has_named_universal {
        return UniversalWitnessProjectionReport::default();
    }
    let mut owned_proj_and_sat: Option<(Ontology, SharedProjectionSat)>;
    let (projection, (sat, supers, base_unsat, edges)) = if let Some((proj, shared)) = shared_sat {
        (proj, shared)
    } else {
        let projection = in_fragment_projection(ontology);
        let Some(sat) = crate::el::SaturatedProjection::saturate_with_cancel(&projection, None)
        else {
            return UniversalWitnessProjectionReport::default();
        };
        let supers = sat.supers_fx();
        let base_unsat = sat.unsat().clone();
        let edges = sat.edges();
        owned_proj_and_sat = Some((projection, (sat, supers, base_unsat, edges)));
        let (proj, shared) = owned_proj_and_sat.as_mut().expect("just inserted");
        (&*proj, shared)
    };
    let resolve_filler_branches = |filler: &Concept| -> Option<Vec<ConceptName>> {
        match filler {
            Concept::Named(name) => Some(vec![*name]),
            Concept::Or(branches) if !branches.is_empty() => branches
                .iter()
                .map(|branch| match branch {
                    Concept::Named(name) => Some(*name),
                    Concept::Nominal(individual) => {
                        let source_name = ontology.interner().resolve_individual(*individual)?;
                        projection
                            .interner()
                            .get_concept(&format!("__shif_nominal__{source_name}"))
                    }
                    _ => None,
                })
                .collect(),
            _ => None,
        }
    };
    let mut composition_sensitive_roles = FxSet::default();
    let mut inverse_sensitive_roles = FxSet::default();
    let mut functional_sensitive_roles = FxSet::default();
    let mut inverse_role_neighbors: FxMap<RoleName, FxSet<RoleName>> = FxMap::default();
    let mut report = UniversalWitnessProjectionReport::default();
    type UnsatisfiedAxiomEntry = (FxSet<(ConceptName, ConceptName)>, Vec<ConceptName>);
    let mut active_axiom_unsatisfied: Vec<UnsatisfiedAxiomEntry> = Vec::new();
    let mut needed_pairs: FxSet<(ConceptName, ConceptName)> = FxSet::default();
    let mut axiom_fillers: Vec<Vec<ConceptName>> = Vec::new();
    let mut axiom_required: Vec<usize> = Vec::new();
    let mut axiom_unsatisfied: Vec<FxSet<(ConceptName, ConceptName)>> = Vec::new();
    let mut universals_by_role_lhs: FxMap<RoleName, FxMap<ConceptName, Vec<usize>>> =
        FxMap::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::TransitiveObjectProperty(role) => {
                if let Some(role) = role.name() {
                    composition_sensitive_roles.insert(role);
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), _) => {
                if let Some(role) = chain.first().and_then(|role| role.name()) {
                    composition_sensitive_roles.insert(role);
                }
            }
            Axiom::InverseObjectProperties(left, right) => {
                if let (Some(left), Some(right)) = (left.name(), right.name()) {
                    inverse_sensitive_roles.extend([left, right]);
                    inverse_role_neighbors
                        .entry(left)
                        .or_default()
                        .insert(right);
                    inverse_role_neighbors
                        .entry(right)
                        .or_default()
                        .insert(left);
                }
            }
            Axiom::SymmetricObjectProperty(role) => {
                if let Some(role) = role.name() {
                    inverse_sensitive_roles.insert(role);
                    inverse_role_neighbors.entry(role).or_default().insert(role);
                }
            }
            Axiom::FunctionalObjectProperty(role)
            | Axiom::InverseFunctionalObjectProperty(role) => {
                if let Some(role) = role.name() {
                    functional_sensitive_roles.insert(role);
                }
            }
            Axiom::SubClassOf(Concept::Named(lhs), Concept::Forall(Role::Atomic(role), filler))
                if supported_universal_filler(filler.as_ref()) =>
            {
                report.named_universal_axioms += 1;
                let Some(filler_branches) = resolve_filler_branches(filler.as_ref()) else {
                    report.unsatisfied_witness_edges += 1;
                    report.composition_sensitive_axioms += 1;
                    continue;
                };
                let ax_idx = axiom_fillers.len();
                axiom_fillers.push(filler_branches);
                axiom_required.push(0);
                axiom_unsatisfied.push(FxSet::default());
                universals_by_role_lhs
                    .entry(*role)
                    .or_default()
                    .entry(*lhs)
                    .or_default()
                    .push(ax_idx);
            }
            _ => {}
        }
    }
    let close_across_inverse =
        |roles: &mut FxSet<RoleName>, neighbors: &FxMap<RoleName, FxSet<RoleName>>| {
            let mut pending: Vec<_> = roles.iter().copied().collect();
            while let Some(role) = pending.pop() {
                for &inverse in neighbors.get(&role).into_iter().flatten() {
                    if roles.insert(inverse) {
                        pending.push(inverse);
                    }
                }
            }
        };
    close_across_inverse(&mut composition_sensitive_roles, &inverse_role_neighbors);
    close_across_inverse(&mut functional_sensitive_roles, &inverse_role_neighbors);
    // Only index edges whose role actually participates in a universal axiom!
    let mut edges_by_role_source: FxMap<RoleName, FxMap<ConceptName, Vec<ConceptName>>> =
        FxMap::default();
    for &(role, source, target) in edges.iter() {
        if universals_by_role_lhs.contains_key(&role) {
            edges_by_role_source
                .entry(role)
                .or_default()
                .entry(source)
                .or_default()
                .push(target);
        }
    }
    for (role, source_map) in &edges_by_role_source {
        let Some(by_lhs) = universals_by_role_lhs.get(role) else {
            continue;
        };
        let mut matched_axioms: Vec<usize> = Vec::new();
        for (&source, targets) in source_map {
            let Some(src_supers) = supers.get(source.as_u32() as usize) else {
                continue;
            };
            matched_axioms.clear();
            if src_supers.len() <= by_lhs.len() {
                for &c in src_supers {
                    if let Some(idxs) = by_lhs.get(&c) {
                        matched_axioms.extend(idxs.iter().copied());
                    }
                }
            } else {
                for (lhs, idxs) in by_lhs {
                    if src_supers.contains(lhs) {
                        matched_axioms.extend(idxs.iter().copied());
                    }
                }
            }
            if matched_axioms.is_empty() {
                continue;
            }
            for &ax_idx in &matched_axioms {
                let filler_branches = &axiom_fillers[ax_idx];
                axiom_required[ax_idx] += targets.len();
                report.required_witness_edges += targets.len();
                for &target in targets {
                    if supers.get(target.as_u32() as usize).is_some_and(|row| {
                        filler_branches
                            .iter()
                            .any(|branch| *branch == target || row.contains(branch))
                    }) {
                        report.already_satisfied_witness_edges += 1;
                    } else {
                        report.unsatisfied_witness_edges += 1;
                        axiom_unsatisfied[ax_idx].insert((source, target));
                        needed_pairs.insert((source, target));
                    }
                }
            }
        }
    }
    for ((req, unsatisfied_pairs), filler_branches) in axiom_required
        .into_iter()
        .zip(axiom_unsatisfied)
        .zip(axiom_fillers)
    {
        if req == 0 {
            report.source_inactive_axioms += 1;
        } else {
            report.source_active_axioms += 1;
            if !unsatisfied_pairs.is_empty() {
                active_axiom_unsatisfied.push((unsatisfied_pairs, filler_branches));
            }
        }
    }
    let mut roles_by_pair: FxMap<(ConceptName, ConceptName), FxSet<RoleName>> = FxMap::default();
    if !needed_pairs.is_empty() {
        for &(role, source, target) in edges.iter() {
            if (composition_sensitive_roles.contains(&role)
                || inverse_sensitive_roles.contains(&role)
                || functional_sensitive_roles.contains(&role))
                && needed_pairs.contains(&(source, target))
            {
                roles_by_pair
                    .entry((source, target))
                    .or_default()
                    .insert(role);
            }
        }
    }
    let mut inverse_cases = FxSet::default();
    for (unsatisfied_pairs, filler_branches) in active_axiom_unsatisfied {
        // Only witnesses whose target row still lacks the filler need
        // edge-local completion. A sensitive role on an already-closed
        // witness cannot interact with that completion and must not make
        // an otherwise exact certificate fail.
        let active_edge_roles: FxSet<RoleName> = unsatisfied_pairs
            .iter()
            .filter_map(|pair| roles_by_pair.get(pair))
            .flat_map(|roles| roles.iter().copied())
            .collect();
        report.composition_sensitive_axioms +=
            usize::from(!active_edge_roles.is_disjoint(&composition_sensitive_roles));
        report.inverse_sensitive_axioms +=
            usize::from(!active_edge_roles.is_disjoint(&inverse_sensitive_roles));
        report.functional_sensitive_axioms +=
            usize::from(!active_edge_roles.is_disjoint(&functional_sensitive_roles));
        for &(source, target) in &unsatisfied_pairs {
            for &edge_role in roles_by_pair.get(&(source, target)).into_iter().flatten() {
                if inverse_sensitive_roles.contains(&edge_role) {
                    inverse_cases.insert((source, target, edge_role, filler_branches.clone()));
                }
            }
        }
    }
    if !inverse_cases.is_empty() {
        let mut inverse_cases: Vec<_> = inverse_cases.into_iter().collect();
        inverse_cases.sort_unstable();
        report.inverse_sensitive_witnesses = inverse_cases.len();
        // Deduplicate `(target, filler_branches)` across different `(source, edge_role)`
        // witnesses so large ontologies with tens of thousands of inverse witnesses
        // compute each unique local union closure only once.
        let mut unique_requests: Vec<(ConceptName, Vec<ConceptName>)> = Vec::new();
        let mut request_index: FxMap<(ConceptName, Vec<ConceptName>), usize> = FxMap::default();
        let mut case_req_indices: Vec<usize> = Vec::with_capacity(inverse_cases.len());
        for (_, target, _, filler_branches) in &inverse_cases {
            let key = (*target, filler_branches.clone());
            let idx = *request_index.entry(key).or_insert_with(|| {
                let next = unique_requests.len();
                unique_requests.push((*target, filler_branches.clone()));
                next
            });
            case_req_indices.push(idx);
        }
        let mut universals_by_guard: FxMap<ConceptName, Vec<(RoleName, Vec<ConceptName>)>> =
            FxMap::default();
        for (_, axiom) in ontology.axioms() {
            if let Axiom::SubClassOf(
                Concept::Named(guard),
                Concept::Forall(Role::Atomic(role), filler),
            ) = axiom
                && let Some(results) = resolve_filler_branches(filler.as_ref())
            {
                universals_by_guard
                    .entry(*guard)
                    .or_default()
                    .push((*role, results));
            }
        }
        if let (Ok(rbox), Some(closures)) = (
            compile_rbox(ontology),
            sat.classify_local_union_cases_with_cancel(&unique_requests, None),
        ) {
            for ((source, _, edge_role, _), req_idx) in
                inverse_cases.into_iter().zip(case_req_indices)
            {
                let closure = &closures[req_idx];
                if closure.compatible_branches.is_empty() {
                    report.inverse_return_obligations += 1;
                    if base_unsat.contains(&source) {
                        report.satisfied_inverse_return_obligations += 1;
                    } else {
                        report.unsatisfied_inverse_return_obligations += 1;
                    }
                    continue;
                }
                for local_type in &closure.common_types {
                    for (returning_role, results) in
                        universals_by_guard.get(local_type).into_iter().flatten()
                    {
                        if !rbox.closure.is_super(
                            Role::Atomic(*returning_role),
                            Role::Atomic(edge_role).invert(),
                            &rbox.equivalence,
                        ) {
                            continue;
                        }
                        report.inverse_return_obligations += 1;
                        if supers.get(source.as_u32() as usize).is_some_and(|row| {
                            results
                                .iter()
                                .any(|result| *result == source || row.contains(result))
                        }) {
                            report.satisfied_inverse_return_obligations += 1;
                        } else {
                            report.unsatisfied_inverse_return_obligations += 1;
                        }
                    }
                }
            }
            report.certified_inverse_return_closure =
                report.unsatisfied_inverse_return_obligations == 0;
        }
    }
    report.certified_required_witnesses =
        report.named_universal_axioms > 0 && report.unsatisfied_witness_edges == 0;
    report.certified_edge_local_completion = report.certified_required_witnesses
        || (report.named_universal_axioms > 0
            && report.composition_sensitive_axioms == 0
            && (report.inverse_sensitive_axioms == 0 || report.certified_inverse_return_closure)
            && report.functional_sensitive_axioms == 0);
    report
}

#[must_use]
pub fn unsatisfied_universal_witness_examples(ontology: &Ontology, limit: usize) -> Vec<String> {
    let projection = in_fragment_projection(ontology);
    let Some((supers, _, edges)) = crate::el::classify_s_edges_with_cancel(&projection, None)
    else {
        return Vec::new();
    };
    let mut examples = Vec::new();
    for (_, axiom) in ontology.axioms() {
        let Axiom::SubClassOf(Concept::Named(lhs), Concept::Forall(Role::Atomic(role), filler)) =
            axiom
        else {
            continue;
        };
        let Concept::Named(filler) = filler.as_ref() else {
            continue;
        };
        for &(edge_role, source, target) in &edges {
            if edge_role == *role
                && supers
                    .get(source.as_u32() as usize)
                    .is_some_and(|row| row.contains(lhs))
                && !supers
                    .get(target.as_u32() as usize)
                    .is_some_and(|row| row.contains(filler))
            {
                let resolve = |name: ConceptName| {
                    projection
                        .interner()
                        .resolve_concept(name)
                        .unwrap_or("<synthetic>")
                };
                examples.push(format!(
                    "{} via {} -> {} needs {}",
                    resolve(source),
                    projection
                        .interner()
                        .resolve_role(*role)
                        .unwrap_or("<synthetic-role>"),
                    resolve(target),
                    resolve(*filler),
                ));
                if examples.len() == limit {
                    return examples;
                }
            }
        }
    }
    examples
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SoundProjectionCertificateReport {
    pub residue_axioms: usize,
    pub supported_residue_axioms: usize,
    pub unsupported_residue_axioms: usize,
    pub named_union_axioms: usize,
    pub union_universal_axioms: usize,
    pub union_domain_range_axioms: usize,
    pub data_union_domain_axioms: usize,
    pub union_roles_edge_inactive: bool,
    pub union_projection: UnionProjectionRefinementReport,
    pub positive_nominals: PositiveNominalProjectionReport,
    pub cardinalities: CardinalityProjectionReport,
    pub data: DataProjectionReport,
    pub universals: UniversalWitnessProjectionReport,
    pub certified: bool,
}

fn supported_cardinality_projection_rhs(concept: &Concept) -> bool {
    match concept {
        Concept::AtLeast(1.., Role::Atomic(_), filler)
        | Concept::AtMost(_, Role::Atomic(_), filler) => is_concept_in_shif_horn(filler),
        Concept::And(parts) => {
            !parts.is_empty() && parts.iter().all(supported_cardinality_projection_rhs)
        }
        _ => false,
    }
}

fn supported_data_projection_rhs(concept: &Concept) -> bool {
    match concept {
        Concept::DataHasValue(..) => true,
        Concept::DataMinCardinality(1.., _, range) | Concept::DataMaxCardinality(_, _, range) => {
            matches!(
                range,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::RdfsLiteral
                )
            )
        }
        Concept::And(parts) => !parts.is_empty() && parts.iter().all(supported_data_projection_rhs),
        _ => false,
    }
}

fn supported_sound_projection_residue(axiom: &Axiom) -> bool {
    match axiom {
        // `A ⊑ ¬B` is exactly the binary disjointness axiom `A ⊓ B ⊑ ⊥`,
        // which the Horn completion handles directly. This is a lossless
        // normalization, not an approximation.
        Axiom::SubClassOf(Concept::Named(_), Concept::Not(inner))
            if matches!(inner.as_ref(), Concept::Named(_)) =>
        {
            true
        }
        Axiom::SubClassOf(lhs, Concept::Exists(Role::Atomic(_), filler))
            if is_concept_in_shif_horn(lhs) && singleton_nominal(filler).is_some() =>
        {
            true
        }
        Axiom::SubClassOf(Concept::Named(_), Concept::Forall(Role::Atomic(_), filler)) => {
            matches!(filler.as_ref(), Concept::Named(_))
                || matches!(
                    filler.as_ref(),
                    Concept::Or(branches)
                        if !branches.is_empty()
                            && branches.iter().all(|branch| {
                                matches!(branch, Concept::Named(_) | Concept::Nominal(_))
                            })
                )
        }
        Axiom::SubClassOf(lhs, rhs)
            if is_concept_in_shif_horn(lhs)
                && (supported_cardinality_projection_rhs(rhs)
                    || supported_data_projection_rhs(rhs)) =>
        {
            true
        }
        Axiom::EquivalentClasses(parts) if parts.len() == 2 => match (&parts[0], &parts[1]) {
            (Concept::Named(_), Concept::Or(branches))
            | (Concept::Or(branches), Concept::Named(_)) => {
                !branches.is_empty()
                    && branches
                        .iter()
                        .all(|branch| matches!(branch, Concept::Named(_) | Concept::Nominal(_)))
            }
            (Concept::Named(_), Concept::DataHasValue(..))
            | (Concept::DataHasValue(..), Concept::Named(_)) => true,
            _ => false,
        },
        Axiom::ObjectPropertyDomain(Role::Atomic(_), Concept::Or(_))
        | Axiom::ObjectPropertyRange(Role::Atomic(_), Concept::Or(_)) => true,
        Axiom::DataPropertyDomain(_, domain)
            if is_concept_in_shif_horn(domain)
                || matches!(
                    domain,
                    Concept::Or(branches)
                        if !branches.is_empty()
                            && branches.iter().all(|branch| matches!(branch, Concept::Named(_)))
                ) =>
        {
            true
        }
        Axiom::DifferentIndividuals(_)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..) => true,
        _ => false,
    }
}

/// Collective, source-independent certificate for the sound projection. It
/// admits only residue families whose discarded semantics are separately
/// checked above; any new shape or interaction makes the report fail closed.
#[must_use]
pub fn sound_projection_certificate_report(
    ontology: &Ontology,
) -> SoundProjectionCertificateReport {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut residue_axioms = 0;
    let mut supported_residue_axioms = 0;
    let mut named_union_axioms = 0;
    let mut union_universal_axioms = 0;
    let mut union_domain_range_axioms = 0;
    let mut data_union_domain_axioms = 0;
    for (_, axiom) in ontology.axioms() {
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            continue;
        }
        residue_axioms += 1;
        if supported_sound_projection_residue(axiom) {
            supported_residue_axioms += 1;
        }
        if matches!(axiom, Axiom::EquivalentClasses(parts) if parts.len() == 2 && parts.iter().any(|part| matches!(part, Concept::Or(_))))
        {
            named_union_axioms += 1;
        }
        if matches!(axiom, Axiom::SubClassOf(_, Concept::Forall(Role::Atomic(_), filler)) if matches!(filler.as_ref(), Concept::Or(_)))
        {
            union_universal_axioms += 1;
        }
        if matches!(
            axiom,
            Axiom::ObjectPropertyDomain(Role::Atomic(_), Concept::Or(_))
                | Axiom::ObjectPropertyRange(Role::Atomic(_), Concept::Or(_))
        ) {
            union_domain_range_axioms += 1;
        }
        if matches!(axiom, Axiom::DataPropertyDomain(_, Concept::Or(_))) {
            data_union_domain_axioms += 1;
        }
    }
    let positive_nominals = positive_nominal_projection_report(ontology);
    let cardinalities = cardinality_projection_report(ontology);
    let data = data_projection_report(ontology);
    let universals = universal_witness_projection_report(ontology);
    let union_roles_edge_inactive = union_domain_range_axioms == 0
        || union_roles_edge_inactive_with_cancel(ontology, None).expect("uncancellable");
    let union_projection = if named_union_axioms == 0
        && union_universal_axioms == 0
        && union_domain_range_axioms == 0
        && data_union_domain_axioms == 0
    {
        UnionProjectionRefinementReport {
            certified_case_closed: true,
            ..UnionProjectionRefinementReport::default()
        }
    } else {
        let mut projection = in_fragment_projection(ontology);
        refine_projected_union_cases(&mut projection, ontology, None).unwrap_or_default()
    };
    let unsupported_residue_axioms = residue_axioms - supported_residue_axioms;
    let certified = residue_axioms > 0
        && unsupported_residue_axioms == 0
        && positive_nominals.certified_identity_safe
        && cardinalities.certified_multiplicity_safe
        && data.certified_taxonomy_safe
        && union_projection.certified_case_closed
        && (universals.named_universal_axioms == 0 || universals.certified_edge_local_completion);
    SoundProjectionCertificateReport {
        residue_axioms,
        supported_residue_axioms,
        unsupported_residue_axioms,
        named_union_axioms,
        union_universal_axioms,
        union_domain_range_axioms,
        data_union_domain_axioms,
        union_roles_edge_inactive,
        union_projection,
        positive_nominals,
        cardinalities,
        data,
        universals,
        certified,
    }
}

fn sound_projection_certified_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<bool, crate::cancel::Cancelled> {
    sound_projection_certified_refined_with_cancel(ontology, cancel).map(|opt| opt.is_some())
}

/// Like [`sound_projection_certified_with_cancel`], but returns any already-refined
/// Horn projection (`Some(Some(projection))`) so callers can reuse it directly
/// without running `in_fragment_projection` + `refine_projected_union_cases` twice.
fn sound_projection_certified_refined_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<Option<Ontology>>, crate::cancel::Cancelled> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut residue = 0;
    let mut has_union_projection = false;
    for (_, axiom) in ontology.axioms() {
        check_cancel(cancel)?;
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            continue;
        }
        residue += 1;
        if !supported_sound_projection_residue(axiom) {
            return Ok(None);
        }
        has_union_projection |= match axiom {
            Axiom::ObjectPropertyDomain(Role::Atomic(_), Concept::Or(_))
            | Axiom::ObjectPropertyRange(Role::Atomic(_), Concept::Or(_))
            | Axiom::DataPropertyDomain(_, Concept::Or(_)) => true,
            Axiom::SubClassOf(_, Concept::Forall(Role::Atomic(_), filler)) => {
                matches!(filler.as_ref(), Concept::Or(_))
            }
            Axiom::EquivalentClasses(parts) => {
                parts.iter().any(|part| matches!(part, Concept::Or(_)))
            }
            _ => false,
        };
    }
    if residue == 0 {
        return Ok(None);
    }
    check_cancel(cancel)?;
    if !positive_nominal_projection_report(ontology).certified_identity_safe {
        return Ok(None);
    }
    check_cancel(cancel)?;
    if !cardinality_projection_report(ontology).certified_multiplicity_safe {
        return Ok(None);
    }
    check_cancel(cancel)?;
    if !data_projection_report(ontology).certified_taxonomy_safe {
        return Ok(None);
    }
    let mut shared_sat: Option<SharedProjectionSat> = None;
    let refined_projection = if has_union_projection {
        let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        let union_projection = refine_projected_union_cases_with_shared_sat(
            &mut projection,
            ontology,
            cancel,
            Some(&mut shared_sat),
        )?;
        if !union_projection.certified_case_closed {
            return Ok(None);
        }
        Some(projection)
    } else {
        None
    };
    check_cancel(cancel)?;
    let universals = match (&refined_projection, &mut shared_sat) {
        (Some(proj), Some(shared)) => {
            universal_witness_projection_report_with_shared_sat(ontology, Some((proj, shared)))
        }
        _ => universal_witness_projection_report(ontology),
    };
    check_cancel(cancel)?;
    if universals.named_universal_axioms == 0 || universals.certified_edge_local_completion {
        Ok(Some(refined_projection))
    } else {
        Ok(None)
    }
}

/// Admit a large monotone source whose non-Horn TBox residue is covered by
/// the sound projection and whose remaining residue consists only of positive
/// class assertions.  The exact positive-source certificate supplies both a
/// full-source model and fresh-root satisfiability for every named class, so
/// those assertions cannot constrain a fresh taxonomy counterexample.  Named
/// universal residue is completed by the contextual frontier replay at the
/// call site rather than by the ordinary projection classifier.
fn positive_contextual_projection_certified_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<bool, crate::cancel::Cancelled> {
    if !crate::reasoner::positive_source_certificate::consistent(ontology, cancel)? {
        return Ok(false);
    }

    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut residue_axioms = 0usize;
    let mut has_union_domain_range = false;
    let mut has_extra_union_projection = false;
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        if index & 0x3fff == 0 {
            check_cancel(cancel)?;
        }
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            continue;
        }
        residue_axioms += 1;
        if !supported_sound_projection_residue(axiom) && !matches!(axiom, Axiom::ClassAssertion(..))
        {
            return Ok(false);
        }
        has_union_domain_range |= matches!(
            axiom,
            Axiom::ObjectPropertyDomain(Role::Atomic(_), Concept::Or(_))
                | Axiom::ObjectPropertyRange(Role::Atomic(_), Concept::Or(_))
        );
        has_extra_union_projection |= match axiom {
            Axiom::DataPropertyDomain(_, Concept::Or(_)) => true,
            Axiom::SubClassOf(_, Concept::Forall(Role::Atomic(_), filler)) => {
                matches!(filler.as_ref(), Concept::Or(_))
            }
            _ => false,
        };
    }
    if residue_axioms == 0 {
        return Ok(false);
    }

    check_cancel(cancel)?;
    if !positive_nominal_projection_report(ontology).certified_identity_safe {
        return Ok(false);
    }
    check_cancel(cancel)?;
    if !data_projection_report(ontology).certified_taxonomy_safe {
        return Ok(false);
    }
    if has_extra_union_projection {
        let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        let union_projection = refine_projected_union_cases(&mut projection, ontology, cancel)?;
        if !union_projection.certified_case_closed {
            return Ok(false);
        }
    }
    if has_union_domain_range && !union_roles_edge_inactive_with_cancel(ontology, cancel)? {
        return Ok(false);
    }
    Ok(true)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EmptyInterpretation {
    Empty,
    Universal,
    Other,
}

fn empty_interpretation(concept: &Concept) -> EmptyInterpretation {
    use EmptyInterpretation::{Empty, Other, Universal};
    match concept {
        Concept::Top => Universal,
        Concept::Bottom | Concept::Named(_) | Concept::HasSelf(_) => Empty,
        Concept::Nominal(_) => Other,
        Concept::Not(inner) => match empty_interpretation(inner) {
            Empty => Universal,
            Universal => Empty,
            Other => Other,
        },
        Concept::And(parts) => {
            let mut saw_other = false;
            for part in parts {
                match empty_interpretation(part) {
                    Empty => return Empty,
                    Universal => {}
                    Other => saw_other = true,
                }
            }
            if saw_other { Other } else { Universal }
        }
        Concept::Or(parts) => {
            let mut saw_other = false;
            for part in parts {
                match empty_interpretation(part) {
                    Universal => return Universal,
                    Empty => {}
                    Other => saw_other = true,
                }
            }
            if saw_other { Other } else { Empty }
        }
        Concept::Exists(..) | Concept::DataSomeValuesFrom(..) | Concept::DataHasValue(..) => Empty,
        Concept::Forall(..) | Concept::DataAllValuesFrom(..) => Universal,
        Concept::AtLeast(minimum, _, _) | Concept::DataMinCardinality(minimum, _, _) => {
            if *minimum == 0 { Universal } else { Empty }
        }
        Concept::AtMost(..) | Concept::DataMaxCardinality(..) => Universal,
    }
}

/// Prove consistency by exhibiting the one-element interpretation in which
/// every named class, object property, and data property is empty. This is a
/// deliberately narrow certificate for TBox/RBox workloads: ABox facts,
/// nominals, reflexivity, rules, keys with a non-empty class, and any GCI not
/// decided by that interpretation fail closed.
fn empty_named_model_consistency_safe(ontology: &Ontology) -> bool {
    use EmptyInterpretation::{Empty, Other, Universal};
    if crate::builtins::present(ontology) {
        return false;
    }
    ontology.axioms().all(|(_, axiom)| match axiom {
        Axiom::SubClassOf(lhs, rhs) => {
            let lhs = empty_interpretation(lhs);
            let rhs = empty_interpretation(rhs);
            lhs == Empty || rhs == Universal
        }
        Axiom::EquivalentClasses(parts) => {
            let mut values = parts.iter().map(empty_interpretation);
            let first = values.next().unwrap_or(Empty);
            first != Other && values.all(|value| value == first)
        }
        Axiom::DisjointClasses(parts) => {
            let values: Vec<_> = parts.iter().map(empty_interpretation).collect();
            !values.contains(&Other)
                && values.iter().filter(|&&value| value == Universal).count() <= 1
        }
        Axiom::SubObjectPropertyOf(..)
        | Axiom::EquivalentObjectProperties(..)
        | Axiom::DisjointObjectProperties(..)
        | Axiom::InverseObjectProperties(..)
        | Axiom::ObjectPropertyDomain(..)
        | Axiom::ObjectPropertyRange(..)
        | Axiom::FunctionalObjectProperty(..)
        | Axiom::InverseFunctionalObjectProperty(..)
        | Axiom::IrreflexiveObjectProperty(..)
        | Axiom::SymmetricObjectProperty(..)
        | Axiom::AsymmetricObjectProperty(..)
        | Axiom::TransitiveObjectProperty(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..) => true,
        Axiom::HasKey(concept, ..) => empty_interpretation(concept) == Empty,
        Axiom::ReflexiveObjectProperty(..)
        | Axiom::ClassAssertion(..)
        | Axiom::ObjectPropertyAssertion(..)
        | Axiom::NegativeObjectPropertyAssertion(..)
        | Axiom::SameIndividual(..)
        | Axiom::DifferentIndividuals(..)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DatatypeDefinition(..)
        | Axiom::DlSafeRule(..) => false,
    })
}

/// Collective certificate for the frontier-closed equality/contextual
/// projection. It uses the established sound-projection family checks, swaps
/// the ordinary multiplicity condition for the deterministic equality-cover
/// condition, and supplies an explicit full-source consistency model.
fn equality_contextual_projection_certified(ontology: &Ontology) -> bool {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let mut residue_axioms = 0usize;
    let mut has_union_domain_range = false;
    let mut has_extra_union_projection = false;
    for (_, axiom) in ontology.axioms() {
        if axiom_in_fragment(axiom, &no_inverse_ifp) {
            continue;
        }
        residue_axioms += 1;
        if !supported_sound_projection_residue(axiom) {
            return false;
        }
        has_union_domain_range |= matches!(
            axiom,
            Axiom::ObjectPropertyDomain(Role::Atomic(_), Concept::Or(_))
                | Axiom::ObjectPropertyRange(Role::Atomic(_), Concept::Or(_))
        );
        has_extra_union_projection |= match axiom {
            Axiom::DataPropertyDomain(_, Concept::Or(_)) => true,
            Axiom::SubClassOf(_, Concept::Forall(Role::Atomic(_), filler)) => {
                matches!(filler.as_ref(), Concept::Or(_))
            }
            _ => false,
        };
    }
    if residue_axioms == 0
        || !positive_nominal_projection_report(ontology).certified_identity_safe
        || !cardinality_projection_report(ontology).equality_refinement_candidate_safe
        || !data_projection_report(ontology).certified_taxonomy_safe
        || !empty_named_model_consistency_safe(ontology)
    {
        return false;
    }
    if has_extra_union_projection {
        let mut projection = in_fragment_projection(ontology);
        let Ok(union_projection) = refine_projected_union_cases(&mut projection, ontology, None)
        else {
            return false;
        };
        if !union_projection.certified_case_closed {
            return false;
        }
    }
    if has_union_domain_range
        && !union_roles_edge_inactive_with_cancel(ontology, None).expect("uncancellable")
    {
        return false;
    }
    let universals = universal_witness_projection_report(ontology);
    universals.named_universal_axioms == 0 || universals.certified_edge_local_completion
}

fn add_projected_nominal_abox_axioms(
    projection: &mut Ontology,
    ontology: &Ontology,
    nominal_names: &FxMap<IndividualName, ConceptName>,
    data_domains: &[Vec<Concept>],
) {
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::ClassAssertion(concept, individual)
                if is_concept_in_shif_horn(concept) && nominal_names.contains_key(individual) =>
            {
                projection.add_axiom(Axiom::SubClassOf(
                    Concept::named(nominal_names[individual]),
                    concept.clone(),
                ));
            }
            Axiom::ObjectPropertyAssertion(Role::Atomic(role), source, target)
                if nominal_names.contains_key(source) && nominal_names.contains_key(target) =>
            {
                projection.add_axiom(Axiom::SubClassOf(
                    Concept::named(nominal_names[source]),
                    Concept::exists(Role::Atomic(*role), Concept::named(nominal_names[target])),
                ));
            }
            Axiom::SameIndividual(individuals) => {
                let aliases: Vec<Concept> = individuals
                    .iter()
                    .filter_map(|individual| nominal_names.get(individual).copied())
                    .map(Concept::named)
                    .collect();
                if aliases.len() > 1 {
                    projection.add_axiom(Axiom::EquivalentClasses(aliases));
                }
            }
            Axiom::DifferentIndividuals(individuals) => {
                let distinct: Vec<Concept> = individuals
                    .iter()
                    .filter_map(|individual| nominal_names.get(individual).copied())
                    .map(Concept::named)
                    .collect();
                if distinct.len() > 1 {
                    projection.add_axiom(Axiom::DisjointClasses(distinct));
                }
            }
            Axiom::DataPropertyAssertion(property, individual, _)
                if nominal_names.contains_key(individual) =>
            {
                let index = property.as_u32() as usize;
                if let Some(domains) = data_domains.get(index) {
                    for domain in domains {
                        projection.add_axiom(Axiom::SubClassOf(
                            Concept::named(nominal_names[individual]),
                            domain.clone(),
                        ));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Preserve the taxonomy effect of explicitly distinct nominal fillers on a
/// directly functional role without requiring singleton concepts in the Horn
/// projection.  A private source tag represents "has functional role r value
/// i".  If `DifferentIndividuals(i, j)` holds, the corresponding source tags
/// are disjoint, exactly capturing the clash forced on a class inheriting both
/// has-value restrictions.  The admission certificate separately rejects
/// inverse functionality, role-chain transport, non-named left sides, ABox
/// edges, and other generators on these roles.
fn add_projected_functional_nominal_constraints(projection: &mut Ontology, ontology: &Ontology) {
    let functional_roles: FxSet<RoleName> = ontology
        .axioms()
        .filter_map(|(_, axiom)| match axiom {
            Axiom::FunctionalObjectProperty(Role::Atomic(role)) => Some(*role),
            _ => None,
        })
        .collect();
    if functional_roles.is_empty() {
        return;
    }

    let mut parent: Vec<usize> = (0..ontology.interner().individual_count()).collect();
    let mut different_groups: Vec<Vec<IndividualName>> = Vec::new();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SameIndividual(individuals) => {
                if let Some((&first, rest)) = individuals.split_first() {
                    for individual in rest {
                        uf_union(
                            &mut parent,
                            first.as_u32() as usize,
                            individual.as_u32() as usize,
                        );
                    }
                }
            }
            Axiom::DifferentIndividuals(individuals) => {
                different_groups.push(individuals.clone());
            }
            _ => {}
        }
    }

    let mut tags: FxMap<(RoleName, usize), ConceptName> = FxMap::default();
    for (_, axiom) in ontology.axioms() {
        let Axiom::SubClassOf(Concept::Named(source), Concept::Exists(Role::Atomic(role), filler)) =
            axiom
        else {
            continue;
        };
        let Some(individual) = singleton_nominal(filler) else {
            continue;
        };
        if !functional_roles.contains(role) {
            continue;
        }
        let root = uf_find(&mut parent, individual.as_u32() as usize);
        let tag = *tags.entry((*role, root)).or_insert_with(|| {
            projection.interner_mut().intern_private_concept(&format!(
                "__shif_functional_nominal__{}__{root}",
                role.as_u32()
            ))
        });
        projection.add_axiom(Axiom::SubClassOf(
            Concept::named(*source),
            Concept::named(tag),
        ));
    }

    let roles: FxSet<RoleName> = tags.keys().map(|(role, _)| *role).collect();
    let mut emitted: FxSet<(RoleName, usize, usize)> = FxSet::default();
    for individuals in different_groups {
        for (index, left) in individuals.iter().enumerate() {
            for right in &individuals[index + 1..] {
                let left = uf_find(&mut parent, left.as_u32() as usize);
                let right = uf_find(&mut parent, right.as_u32() as usize);
                if left == right {
                    continue;
                }
                let (left, right) = (left.min(right), left.max(right));
                for &role in &roles {
                    let Some(&left_tag) = tags.get(&(role, left)) else {
                        continue;
                    };
                    let Some(&right_tag) = tags.get(&(role, right)) else {
                        continue;
                    };
                    if emitted.insert((role, left, right)) {
                        projection.add_axiom(Axiom::DisjointClasses(vec![
                            Concept::named(left_tag),
                            Concept::named(right_tag),
                        ]));
                    }
                }
            }
        }
    }
}

/// Source-side analogue of `add_projected_functional_nominal_constraints`
/// for concrete data values. Canonical datatype value identity determines the
/// private tags, and distinct values on a functional property make their
/// source tags disjoint. The data certificate admits only direct named-LHS
/// has-values and rejects property transport, ABox facts, and other data
/// generators on the affected functional properties.
fn add_projected_functional_data_constraints(projection: &mut Ontology, ontology: &Ontology) {
    let functional: FxSet<DataPropertyName> = ontology
        .axioms()
        .filter_map(|(_, axiom)| match axiom {
            Axiom::FunctionalDataProperty(property) => Some(*property),
            _ => None,
        })
        .collect();
    if functional.is_empty() {
        return;
    }
    let registry = sroiq_syntax::datatype::CheckerRegistry::new();
    let mut tags: FxMap<(DataPropertyName, sroiq_syntax::datatype::Literal), ConceptName> =
        FxMap::default();
    for (_, axiom) in ontology.axioms() {
        let Axiom::SubClassOf(Concept::Named(source), Concept::DataHasValue(property, literal)) =
            axiom
        else {
            continue;
        };
        if !functional.contains(property) {
            continue;
        }
        let value = registry.canonicalize_value(literal);
        let next = tags.len();
        let tag = *tags.entry((*property, value)).or_insert_with(|| {
            projection.interner_mut().intern_private_concept(&format!(
                "__shif_functional_data__{}__{next}",
                property.as_u32()
            ))
        });
        projection.add_axiom(Axiom::SubClassOf(
            Concept::named(*source),
            Concept::named(tag),
        ));
    }
    let mut by_property: FxMap<DataPropertyName, Vec<ConceptName>> = FxMap::default();
    for ((property, _), tag) in tags {
        by_property.entry(property).or_default().push(tag);
    }
    for tags in by_property.values() {
        for (index, &left) in tags.iter().enumerate() {
            for &right in &tags[index + 1..] {
                projection.add_axiom(Axiom::DisjointClasses(vec![
                    Concept::named(left),
                    Concept::named(right),
                ]));
            }
        }
    }
}

fn collect_data_has_values<'a>(
    concept: &'a Concept,
    values: &mut Vec<(DataPropertyName, &'a sroiq_syntax::datatype::Literal)>,
) {
    match concept {
        Concept::DataHasValue(property, literal) => values.push((*property, literal)),
        Concept::And(parts) => {
            for part in parts {
                collect_data_has_values(part, values);
            }
        }
        _ => {}
    }
}

/// Replace named data-value definitions with private Horn tags.  One tag is
/// allocated per canonical `(property, value)` pair.  Restrictions and ABox
/// facts on subproperties seed every matching superproperty tag, preserving
/// exactly the named taxonomy consequences of `C ≡ DataHasValue(p, v)` while
/// avoiding the clausifier's global `C or not-C` choice on every tableau node.
fn add_projected_data_value_equivalences(
    projection: &mut Ontology,
    ontology: &Ontology,
    nominal_names: &FxMap<IndividualName, ConceptName>,
) {
    let registry = sroiq_syntax::datatype::CheckerRegistry::new();
    let mut definitions: Vec<(
        ConceptName,
        DataPropertyName,
        sroiq_syntax::datatype::Literal,
    )> = Vec::new();
    for (_, axiom) in ontology.axioms() {
        let Axiom::EquivalentClasses(parts) = axiom else {
            continue;
        };
        if parts.len() != 2 {
            continue;
        }
        let definition = match (&parts[0], &parts[1]) {
            (Concept::Named(name), Concept::DataHasValue(property, literal))
            | (Concept::DataHasValue(property, literal), Concept::Named(name)) => {
                Some((*name, *property, registry.canonicalize_value(literal)))
            }
            _ => None,
        };
        if let Some(definition) = definition {
            definitions.push(definition);
        }
    }
    if definitions.is_empty() {
        return;
    }

    let mut tags: FxMap<(DataPropertyName, sroiq_syntax::datatype::Literal), ConceptName> =
        FxMap::default();
    for (_, property, value) in &definitions {
        let next = tags.len();
        tags.entry((*property, value.clone())).or_insert_with(|| {
            projection.interner_mut().intern_private_concept(&format!(
                "__shif_data_value__{}__{next}",
                property.as_u32()
            ))
        });
    }
    for (_, axiom) in ontology.axioms() {
        let rhs = match axiom {
            Axiom::SubClassOf(_, rhs) => Some(rhs),
            _ => None,
        };
        let Some(rhs) = rhs else { continue };
        let mut values = Vec::new();
        collect_data_has_values(rhs, &mut values);
        for (property, literal) in values {
            let value = registry.canonicalize_value(literal);
            let next = tags.len();
            tags.entry((property, value)).or_insert_with(|| {
                projection.interner_mut().intern_private_concept(&format!(
                    "__shif_data_value__{}__{next}",
                    property.as_u32()
                ))
            });
        }
    }
    for (name, property, value) in definitions {
        let tag = tags[&(property, value)];
        projection.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(name),
            Concept::named(tag),
        ]));
    }

    let property_count = ontology.interner().data_property_count();
    let mut supers: Vec<FxSet<DataPropertyName>> = (0..property_count)
        .map(|raw| FxSet::from_iter([DataPropertyName::from_raw(raw as u32)]))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubDataPropertyOf(lower, upper) => {
                    let inherited = supers[upper.as_u32() as usize].clone();
                    let before = supers[lower.as_u32() as usize].len();
                    supers[lower.as_u32() as usize].extend(inherited);
                    changed |= supers[lower.as_u32() as usize].len() != before;
                }
                Axiom::EquivalentDataProperties(properties) => {
                    let union: FxSet<DataPropertyName> = properties
                        .iter()
                        .flat_map(|property| supers[property.as_u32() as usize].iter().copied())
                        .collect();
                    for property in properties {
                        let before = supers[property.as_u32() as usize].len();
                        supers[property.as_u32() as usize].extend(union.iter().copied());
                        changed |= supers[property.as_u32() as usize].len() != before;
                    }
                }
                _ => {}
            }
        }
    }

    let mut emit = |source: &Concept,
                    property: DataPropertyName,
                    literal: &sroiq_syntax::datatype::Literal| {
        let value = registry.canonicalize_value(literal);
        for upper in &supers[property.as_u32() as usize] {
            if let Some(&tag) = tags.get(&(*upper, value.clone())) {
                projection.add_axiom(Axiom::SubClassOf(source.clone(), Concept::named(tag)));
            }
        }
    };
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) if is_concept_in_shif_horn(lhs) => {
                let mut values = Vec::new();
                collect_data_has_values(rhs, &mut values);
                for (property, literal) in values {
                    emit(lhs, property, literal);
                }
            }
            Axiom::DataPropertyAssertion(property, individual, literal) => {
                if let Some(&source) = nominal_names.get(individual) {
                    emit(&Concept::named(source), *property, literal);
                }
            }
            _ => {}
        }
    }

    fn collect_max_one(concept: &Concept, properties: &mut Vec<DataPropertyName>) {
        match concept {
            Concept::And(parts) => {
                for part in parts {
                    collect_max_one(part, properties);
                }
            }
            Concept::DataMaxCardinality(
                1,
                property,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::RdfsLiteral,
                ),
            ) => properties.push(*property),
            _ => {}
        }
    }
    for (_, axiom) in ontology.axioms() {
        let Axiom::SubClassOf(source, rhs) = axiom else {
            continue;
        };
        if !is_concept_in_shif_horn(source) {
            continue;
        }
        let mut upper_properties = Vec::new();
        collect_max_one(rhs, &mut upper_properties);
        for upper in upper_properties {
            let relevant: Vec<(
                &(DataPropertyName, sroiq_syntax::datatype::Literal),
                &ConceptName,
            )> = tags
                .iter()
                .filter(|((property, _), _)| supers[property.as_u32() as usize].contains(&upper))
                .collect();
            for (index, left) in relevant.iter().enumerate() {
                let left_value = &(left.0).1;
                let left_tag = *left.1;
                for right in &relevant[index + 1..] {
                    let right_value = &(right.0).1;
                    let right_tag = *right.1;
                    if left_value == right_value {
                        continue;
                    }
                    projection.add_axiom(Axiom::SubClassOf(
                        Concept::and([
                            source.clone(),
                            Concept::named(left_tag),
                            Concept::named(right_tag),
                        ]),
                        Concept::Bottom,
                    ));
                }
            }
        }
    }
}

fn add_projected_union_proxy(
    projection: &mut Ontology,
    branches: &[Concept],
    nominal_names: &FxMap<IndividualName, ConceptName>,
    union_proxies: &mut Vec<(ConceptName, Vec<ConceptName>)>,
    union_proxy_cache: &mut FxMap<Vec<ConceptName>, ConceptName>,
) -> Option<ConceptName> {
    if branches.len() < 2 {
        return None;
    }
    let named_branches: Option<Vec<ConceptName>> = branches
        .iter()
        .map(|branch| match branch {
            Concept::Named(branch) => Some(*branch),
            Concept::Nominal(individual) => nominal_names.get(individual).copied(),
            _ => None,
        })
        .collect();
    let named_branches = named_branches?;
    if let Some(&proxy) = union_proxy_cache.get(&named_branches) {
        return Some(proxy);
    }
    let branch_suffix = named_branches
        .iter()
        .map(|branch| branch.as_u32().to_string())
        .collect::<Vec<_>>()
        .join("_");
    let proxy = projection.interner_mut().intern_private_concept(&format!(
        "__shif_union_proxy__{}__{branch_suffix}",
        union_proxies.len()
    ));
    for &branch in &named_branches {
        projection.add_axiom(Axiom::SubClassOf(
            Concept::named(branch),
            Concept::named(proxy),
        ));
    }
    union_proxies.push((proxy, named_branches.clone()));
    union_proxy_cache.insert(named_branches, proxy);
    Some(proxy)
}

fn in_fragment_projection_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Ontology, crate::cancel::Cancelled> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let interner = ontology.interner().clone();
    let mut proj = Ontology::with_interner(interner);
    let role_supers = same_direction_role_supers(ontology);
    let projected_individuals = projected_nominal_individuals(ontology);
    let mut nominal_names: FxMap<IndividualName, ConceptName> = FxMap::default();
    for individual in projected_individuals {
        let source_name = ontology
            .interner()
            .resolve_individual(individual)
            .expect("interned nominal individual");
        let name = proj
            .interner_mut()
            .intern_private_concept(&format!("__shif_nominal__{source_name}"));
        nominal_names.insert(individual, name);
    }
    let mut union_proxies: Vec<(ConceptName, Vec<ConceptName>)> = Vec::new();
    let mut union_proxy_cache: FxMap<Vec<ConceptName>, ConceptName> = FxMap::default();
    let data_domains = inherited_data_property_domains(
        ontology,
        &mut proj,
        &nominal_names,
        &mut union_proxies,
        &mut union_proxy_cache,
    );
    add_projected_nominal_abox_axioms(&mut proj, ontology, &nominal_names, &data_domains);
    add_projected_functional_nominal_constraints(&mut proj, ontology);
    add_projected_functional_data_constraints(&mut proj, ontology);
    add_projected_data_value_equivalences(&mut proj, ontology, &nominal_names);
    for (_, ax) in ontology.axioms() {
        check_cancel(cancel)?;
        // The completion now retains direct inverse-functional declarations
        // and can consume them through signed sub-role/inverse paths even
        // when the IFP role itself has no named inverse. Keep such axioms in
        // the diagnostic projection: every derived identity is sound, while
        // any still-unhandled IFP shape merely leaves the projection
        // incomplete. `axiom_in_fragment` deliberately remains stricter so
        // production exact dispatch is not widened by this diagnostic step.
        if matches!(
            ax,
            Axiom::InverseFunctionalObjectProperty(Role::Atomic(role))
                if no_inverse_ifp.contains(role)
        ) {
            proj.add_axiom(ax.clone());
            continue;
        }
        if axiom_in_fragment(ax, &no_inverse_ifp) {
            proj.add_axiom(ax.clone());
            continue;
        }

        add_named_equivalence_forward_projection(&mut proj, ax);
        add_named_existential_union_reverse_projection(&mut proj, ax);

        // OWL class complement on a named RHS is exactly binary class
        // disjointness. Lower it into the Horn clash form instead of dropping
        // it as residue, preserving every satisfiability and taxonomy effect.
        if let Axiom::SubClassOf(Concept::Named(left), Concept::Not(right)) = ax
            && let Concept::Named(right) = right.as_ref()
        {
            proj.add_axiom(Axiom::DisjointClasses(vec![
                Concept::named(*left),
                Concept::named(*right),
            ]));
            continue;
        }

        // Sound residue projection for ObjectHasValue:
        //   A ⊑ ∃r.{a}  entails  A ⊑ ∃r.Na
        // under the fresh-symbol interpretation Na = {a}. Treating Na as an
        // unconstrained private atom can only lose singleton/equality
        // consequences, never invent a source-vocabulary entailment. Reuse one
        // private atom per individual so repeated values retain their shared
        // filler identity. The original axiom remains residue and therefore
        // still requires a completeness certificate or tableau fallback.
        if let Axiom::SubClassOf(lhs, Concept::Exists(Role::Atomic(role), filler)) = ax
            && let Some(individual) = singleton_nominal(filler)
            && is_concept_in_shif_horn(lhs)
        {
            let nominal = nominal_names[&individual];
            proj.add_axiom(Axiom::SubClassOf(
                lhs.clone(),
                Concept::exists(Role::Atomic(*role), Concept::named(nominal)),
            ));
            continue;
        }

        // Soundly weaken disjunctive universal fillers and role
        // domains/ranges to a private union proxy. Branch inclusions and the
        // common-consequence pass below retain only Horn consequences shared
        // by every named/nominal branch; branch-specific facts remain residue.
        if let Axiom::SubClassOf(lhs, Concept::Forall(Role::Atomic(role), filler)) = ax
            && let Concept::Or(branches) = filler.as_ref()
            && is_concept_in_shif_horn(lhs)
            && let Some(proxy) = add_projected_union_proxy(
                &mut proj,
                branches,
                &nominal_names,
                &mut union_proxies,
                &mut union_proxy_cache,
            )
        {
            for (raw, supers) in role_supers.iter().enumerate() {
                if supers.contains(role) {
                    proj.add_axiom(Axiom::SubClassOf(
                        lhs.clone(),
                        Concept::forall(
                            Role::Atomic(RoleName::from_raw(raw as u32)),
                            Concept::named(proxy),
                        ),
                    ));
                }
            }
            continue;
        }
        if let Axiom::ObjectPropertyDomain(role, Concept::Or(branches)) = ax
            && is_role_in_shif(*role)
            && let Some(proxy) = add_projected_union_proxy(
                &mut proj,
                branches,
                &nominal_names,
                &mut union_proxies,
                &mut union_proxy_cache,
            )
        {
            proj.add_axiom(Axiom::ObjectPropertyDomain(*role, Concept::named(proxy)));
            continue;
        }
        if let Axiom::ObjectPropertyRange(role, Concept::Or(branches)) = ax
            && is_role_in_shif(*role)
            && let Some(proxy) = add_projected_union_proxy(
                &mut proj,
                branches,
                &nominal_names,
                &mut union_proxies,
                &mut union_proxy_cache,
            )
        {
            proj.add_axiom(Axiom::ObjectPropertyRange(*role, Concept::named(proxy)));
            continue;
        }

        if let Axiom::SubClassOf(lhs, rhs) = ax {
            add_positive_object_cardinality_projection(&mut proj, lhs, rhs);
            add_data_domain_projection(&mut proj, &data_domains, lhs, rhs);
        } else if let Axiom::EquivalentClasses(parts) = ax
            && parts.len() == 2
        {
            match (&parts[0], &parts[1]) {
                (Concept::Named(name), rhs @ Concept::DataHasValue(..))
                | (rhs @ Concept::DataHasValue(..), Concept::Named(name)) => {
                    add_data_domain_projection(
                        &mut proj,
                        &data_domains,
                        &Concept::named(*name),
                        rhs,
                    );
                }
                _ => {}
            }
        }

        // Keep named universals in the *diagnostic projection* so the
        // completion engine can fire its sound source-local universal/CR4
        // join. The axiom remains outside Horn-SHIF admission: an edge-local
        // filler type must never be published on the canonical target's
        // global class row, and this incomplete slice is not a completeness
        // argument for arbitrary universal interactions.
        if let Axiom::SubClassOf(lhs, Concept::Forall(Role::Atomic(role), filler)) = ax
            && is_concept_in_shif_horn(lhs)
            && matches!(filler.as_ref(), Concept::Named(_))
        {
            // `lower ⊑ role` makes every lower-edge a role-edge, hence a
            // universal restriction on `role` also constrains `lower`.
            // Materializing that contravariant role inheritance lets the
            // edge-local completion join it with lower-role existentials.
            for (raw, supers) in role_supers.iter().enumerate() {
                if supers.contains(role) {
                    proj.add_axiom(Axiom::SubClassOf(
                        lhs.clone(),
                        Concept::forall(
                            Role::Atomic(RoleName::from_raw(raw as u32)),
                            filler.as_ref().clone(),
                        ),
                    ));
                }
            }
            continue;
        }

        // A ≡ (B₁ ⊔ ... ⊔ Bₙ) entails every Horn inclusion Bᵢ ⊑ A.
        // Keep the non-Horn cover A ⊑ (B₁ ⊔ ... ⊔ Bₙ) in the residue; adding
        // only these one-way consequences is sound and recovers the common
        // ontology-engineering pattern where the union name has its own told
        // superclasses.
        if let Axiom::EquivalentClasses(parts) = ax
            && parts.len() == 2
        {
            let named_union = match (&parts[0], &parts[1]) {
                (Concept::Named(name), Concept::Or(branches))
                | (Concept::Or(branches), Concept::Named(name))
                    if branches.iter().all(|branch| {
                        is_concept_in_shif_horn(branch)
                            || matches!(branch, Concept::Nominal(individual) if nominal_names.contains_key(individual))
                    }) =>
                {
                    Some((*name, branches))
                }
                _ => None,
            };
            if let Some((name, branches)) = named_union {
                let named_branches: Option<Vec<ConceptName>> = branches
                    .iter()
                    .map(|branch| match branch {
                        Concept::Named(branch) => Some(*branch),
                        Concept::Nominal(individual) => nominal_names.get(individual).copied(),
                        _ => None,
                    })
                    .collect();
                for branch in branches {
                    let projected = match branch {
                        Concept::Nominal(individual) => Concept::named(nominal_names[individual]),
                        _ => branch.clone(),
                    };
                    proj.add_axiom(Axiom::SubClassOf(projected, Concept::named(name)));
                }
                if let Some(branches) = named_branches {
                    union_proxies.push((name, branches));
                }
            }
        }
    }

    // If every named branch of A ≡ (B₁ ⊔ ... ⊔ Bₙ) has the same
    // told Horn consequence D, then A ⊑ D follows by cases. Materialise only
    // that intersection. The prior implementation saturated the entire
    // projection here and then saturated it again for classification; the
    // told closure keeps construction linear-ish and leaves richer common
    // consequences to the explicitly incomplete diagnostic boundary.
    if !union_proxies.is_empty() {
        let told = crate::told::ToldFacts::extract(&proj);
        let source_concept_count = ontology.interner().concept_count();
        for (union, branches) in union_proxies {
            check_cancel(cancel)?;
            let Some((&first, rest)) = branches.split_first() else {
                continue;
            };
            let mut common = told.closure_supers.get(&first).cloned().unwrap_or_default();
            common.insert(first);
            for branch in rest {
                common.retain(|candidate| told.is_told_subsumed(*branch, *candidate));
            }
            for superclass in common {
                if superclass != union && (superclass.as_u32() as usize) < source_concept_count {
                    proj.add_axiom(Axiom::SubClassOf(
                        Concept::named(union),
                        Concept::named(superclass),
                    ));
                }
            }
            if branches
                .iter()
                .all(|branch| told.told_unsatisfiable.contains(branch))
            {
                proj.add_axiom(Axiom::SubClassOf(Concept::named(union), Concept::Bottom));
            }
        }
    }
    refine_projected_inverse_universal_returns(&mut proj, ontology);
    refine_projected_named_definition_dominance(&mut proj, ontology);
    Ok(proj)
}

/// Materialize the positive consequences of qualified upper bounds when one
/// or more inherited generators already exhaust the entire bounded capacity.
///
/// If `X` has at most `k` `r.U` successors and an inherited generator forces
/// at least `k` `g.F` successors with `g ⊑ r` and `F ⊑ U`, those witnesses are
/// all of X's possible `r.U` successors. Every other definitely-counted
/// successor must therefore be one of them and inherits `F`. With several
/// capacity-saturating generators, their witness sets coincide. Publishing
/// only the resulting existential intersections is a sound Horn consequence;
/// multiplicity itself remains in the residue.
fn refine_projected_cardinality_equalities(
    projection: &mut Ontology,
    source: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<CardinalityEqualityRefinementReport, crate::cancel::Cancelled> {
    let mut constraints = Vec::new();
    let mut ignored_data = Vec::new();
    let mut generators = Vec::new();
    let mut ignored_data_generators = Vec::new();
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubClassOf(Concept::Named(named), rhs) => {
                collect_cardinality_constraints(*named, rhs, &mut constraints, &mut ignored_data);
                collect_forced_value_generators(
                    *named,
                    rhs,
                    &mut generators,
                    &mut ignored_data_generators,
                );
            }
            Axiom::EquivalentClasses(parts) => {
                for named in parts.iter().filter_map(|part| match part {
                    Concept::Named(named) => Some(*named),
                    _ => None,
                }) {
                    for consequence in parts {
                        collect_cardinality_constraints(
                            named,
                            consequence,
                            &mut constraints,
                            &mut ignored_data,
                        );
                        collect_forced_value_generators(
                            named,
                            consequence,
                            &mut generators,
                            &mut ignored_data_generators,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    let upper_constraints: Vec<_> = constraints
        .iter()
        .filter(|constraint| constraint.maximum.is_some())
        .collect();
    let mut report = CardinalityEqualityRefinementReport {
        object_upper_axioms: upper_constraints.len(),
        ..CardinalityEqualityRefinementReport::default()
    };
    if upper_constraints.is_empty() || generators.is_empty() {
        return Ok(report);
    }

    // This refinement precedes the expensive contextual saturation. Use the
    // projection's exact told closure for row and filler membership so adding
    // equality consequences does not itself repeat the baseline Horn pass.
    // Semantically derived memberships can be handled by a later incremental
    // round; they are never assumed here.
    let told = crate::told::ToldFacts::extract(projection);

    // Only genuine same-direction sub-role inclusions are admissible here.
    // Inverse pairs and chain members are dependency signals, not sub-roles
    // of their partner/consequence, and cannot justify witness merging.
    check_cancel(cancel)?;
    let role_supers = same_direction_role_supers(source);

    let filler_definitely_subsumed = |left: &Concept, right: &Concept| match (left, right) {
        (_, Concept::Top) | (Concept::Bottom, _) => true,
        (Concept::Named(left), Concept::Named(right)) => {
            left == right || told.is_told_subsumed(*left, *right)
        }
        (Concept::And(parts), right) => parts.iter().any(|part| part == right),
        (left, right) => left == right,
    };

    let public_count = source.interner().concept_count();
    let mut derived: Vec<(ConceptName, RoleName, Concept)> = Vec::new();
    for upper in upper_constraints {
        check_cancel(cancel)?;
        let maximum = upper.maximum.expect("filtered upper constraint");
        if maximum == 0 {
            continue;
        }
        for raw in 0..public_count {
            let row_name = ConceptName::from_raw(raw as u32);
            if !told.is_told_subsumed(row_name, upper.source)
                || told.told_unsatisfiable.contains(&row_name)
            {
                continue;
            }
            report.candidate_rows += 1;
            let counted: Vec<_> = generators
                .iter()
                .filter(|generator| {
                    told.is_told_subsumed(row_name, generator.source)
                        && role_supers[generator.role.as_u32() as usize].contains(&upper.role)
                        && filler_definitely_subsumed(&generator.filler, &upper.filler)
                        && is_concept_in_shif_horn(&generator.filler)
                })
                .collect();
            let mut saturating_fillers = Vec::new();
            for generator in &counted {
                if generator.minimum >= maximum && !saturating_fillers.contains(&generator.filler) {
                    saturating_fillers.push(generator.filler.clone());
                }
            }
            if saturating_fillers.is_empty() {
                continue;
            }
            report.capacity_saturating_rows += 1;
            for generator in counted {
                let mut intersection = vec![generator.filler.clone()];
                for filler in &saturating_fillers {
                    if !intersection.contains(filler) {
                        intersection.push(filler.clone());
                    }
                }
                if intersection.len() == 1 {
                    continue;
                }
                let filler = Concept::and(intersection);
                let key = (row_name, generator.role, filler);
                if !derived.contains(&key) {
                    derived.push(key);
                }
            }
        }
    }
    report.derived_existential_axioms = derived.len();
    for (row, role, filler) in derived {
        projection.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::exists(Role::Atomic(role), filler),
        ));
    }
    Ok(report)
}

fn named_cardinality_equality_plan(
    source: &Ontology,
) -> (
    Vec<crate::el::CardinalityEqualityUpper>,
    Vec<crate::el::CardinalityEqualityGenerator>,
) {
    let mut constraints = Vec::new();
    let mut ignored_data = Vec::new();
    let mut generators = Vec::new();
    let mut ignored_data_generators = Vec::new();
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubClassOf(Concept::Named(named), rhs) => {
                collect_cardinality_constraints(*named, rhs, &mut constraints, &mut ignored_data);
                collect_forced_value_generators(
                    *named,
                    rhs,
                    &mut generators,
                    &mut ignored_data_generators,
                );
            }
            Axiom::EquivalentClasses(parts) => {
                for named in parts.iter().filter_map(|part| match part {
                    Concept::Named(named) => Some(*named),
                    _ => None,
                }) {
                    for consequence in parts {
                        collect_cardinality_constraints(
                            named,
                            consequence,
                            &mut constraints,
                            &mut ignored_data,
                        );
                        collect_forced_value_generators(
                            named,
                            consequence,
                            &mut generators,
                            &mut ignored_data_generators,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    let mut named_uppers = Vec::new();
    for constraint in constraints {
        let (Some(maximum), Concept::Named(filler)) = (constraint.maximum, constraint.filler)
        else {
            continue;
        };
        let upper = crate::el::CardinalityEqualityUpper {
            source: constraint.source,
            role: constraint.role,
            filler,
            maximum,
        };
        if !named_uppers.contains(&upper) {
            named_uppers.push(upper);
        }
    }
    let mut named_generators = Vec::new();
    for generator in generators {
        let Concept::Named(filler) = generator.filler else {
            continue;
        };
        let generator = crate::el::CardinalityEqualityGenerator {
            source: generator.source,
            role: generator.role,
            filler,
            minimum: generator.minimum,
        };
        if !named_generators.contains(&generator) {
            named_generators.push(generator);
        }
    }
    (named_uppers, named_generators)
}

fn data_union_domain_stats(ontology: &Ontology) -> (usize, usize) {
    let property_count = ontology.interner().data_property_count();
    let mut supers = vec![FxSet::default(); property_count];
    for (raw, row) in supers.iter_mut().enumerate() {
        row.insert(DataPropertyName::from_raw(raw as u32));
    }
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubDataPropertyOf(sub, sup) => {
                supers[sub.as_u32() as usize].insert(*sup);
            }
            Axiom::EquivalentDataProperties(properties) => {
                for &left in properties {
                    supers[left.as_u32() as usize].extend(properties.iter().copied());
                }
            }
            _ => {}
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for raw in 0..property_count {
            let inherited: Vec<_> = supers[raw]
                .iter()
                .flat_map(|property| supers[property.as_u32() as usize].iter().copied())
                .collect();
            let before = supers[raw].len();
            supers[raw].extend(inherited);
            changed |= supers[raw].len() != before;
        }
    }

    let mut active_properties: FxSet<DataPropertyName> = FxSet::default();
    let mut domain_axioms = 0;
    for (_, axiom) in ontology.axioms() {
        let Axiom::DataPropertyDomain(property, Concept::Or(branches)) = axiom else {
            continue;
        };
        if branches.is_empty()
            || !branches
                .iter()
                .all(|branch| matches!(branch, Concept::Named(_)))
        {
            continue;
        }
        domain_axioms += 1;
        active_properties.insert(*property);
    }
    if active_properties.is_empty() {
        return (0, 0);
    }

    let assertion_axioms = ontology
        .axioms()
        .filter(|(_, axiom)| {
            matches!(
                axiom,
                Axiom::DataPropertyAssertion(property, ..)
                    if supers[property.as_u32() as usize]
                        .iter()
                        .any(|super_property| active_properties.contains(super_property))
            )
        })
        .count();
    (domain_axioms, assertion_axioms)
}

/// Compact receipt for the finite-union cases observed on projected witnesses.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct UnionProjectionRefinementReport {
    pub named_unions: usize,
    pub private_union_proxies: usize,
    pub active_candidates: usize,
    pub all_live_branches_compatible: usize,
    pub no_compatible_branches: usize,
    pub singleton_compatible_branches: usize,
    pub ambiguous_multiple_branches: usize,
    pub exact_compatibility_pairs: usize,
    pub exact_incompatible_pairs: usize,
    pub multiple_branch_common_consequences: usize,
    pub data_union_domain_axioms: usize,
    pub data_union_domain_assertions: usize,
    pub ambiguous_examples: Vec<String>,
    pub certified_case_closed: bool,
}

/// Refine private finite-union proxies after one Horn saturation pass.
///
/// The construction pass preserves consequences common to every branch, but
/// does not yet know which branches are semantically empty or incompatible
/// with a particular witness. FMA relies on exactly that information: removing
/// impossible branches can make an edge witness impossible, leave one branch,
/// or expose a consequence shared only by the surviving subset. Materialize
/// those witness-local Horn outcomes without globalizing the candidate type.
fn refine_projected_union_cases(
    projection: &mut Ontology,
    source: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<UnionProjectionRefinementReport, crate::cancel::Cancelled> {
    refine_projected_union_cases_with_shared_sat(projection, source, cancel, None)
}

fn refine_projected_union_cases_with_shared_sat(
    projection: &mut Ontology,
    source: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
    out_shared_sat: Option<&mut Option<SharedProjectionSat>>,
) -> Result<UnionProjectionRefinementReport, crate::cancel::Cancelled> {
    check_cancel(cancel)?;

    // Close named finite unions over the semantic Horn completion, not only
    // the told subclass graph used while constructing the projection.  If
    // A ≡ (B₁ ⊔ ... ⊔ Bₙ), every superclass shared by all
    // satisfiable branches is a superclass of A. Empty branches contribute no
    // cases; when all branches are empty, A is empty as well.  Publishing the
    // resulting A ⊑ D inclusions into the projection lets the final completion
    // propagate them through contextual inverse/role-chain consequences.
    //
    // The local S-map is already transitively closed. Each newly discovered
    // union consequence is therefore replayed to every current subclass of
    // the union, and the small union set is iterated to a fixpoint so nested
    // named unions are handled without another saturation pass.
    let public_count = source.interner().concept_count();
    let named_unions: Vec<(ConceptName, Vec<ConceptName>)> = source
        .axioms()
        .filter_map(|(_, axiom)| {
            let Axiom::EquivalentClasses(parts) = axiom else {
                return None;
            };
            if parts.len() != 2 {
                return None;
            }
            let (union, branches) = match (&parts[0], &parts[1]) {
                (Concept::Named(union), Concept::Or(branches))
                | (Concept::Or(branches), Concept::Named(union)) => (*union, branches),
                _ => return None,
            };
            let branches = branches
                .iter()
                .map(|branch| match branch {
                    Concept::Named(branch) => Some(*branch),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            (!branches.is_empty()).then_some((union, branches))
        })
        .collect();
    let union_names: FxSet<ConceptName> = (0..projection.interner().concept_count())
        .map(|raw| ConceptName::from_raw(raw as u32))
        .filter(|&name| {
            projection.interner().is_private_concept(name)
                && projection
                    .interner()
                    .resolve_concept(name)
                    .is_some_and(|iri| iri.starts_with("__shif_union_proxy__"))
        })
        .collect();
    let (data_union_domain_axioms, data_union_domain_assertions) = data_union_domain_stats(source);
    let mut report = UnionProjectionRefinementReport {
        named_unions: named_unions.len(),
        private_union_proxies: union_names.len(),
        data_union_domain_axioms,
        data_union_domain_assertions,
        ..UnionProjectionRefinementReport::default()
    };
    check_cancel(cancel)?;
    // This pass only publishes consequences for named unions and private
    // union proxies. Without either, saturation has no consumer, but its
    // contextual witness closure can still dominate classification time.
    if named_unions.is_empty() && union_names.is_empty() {
        report.certified_case_closed = data_union_domain_assertions == 0;
        return Ok(report);
    }
    let Some(mut sat) = crate::el::SaturatedProjection::saturate_with_cancel(projection, cancel)
    else {
        return Err(crate::cancel::Cancelled);
    };
    let mut s = sat.supers_fx();
    let mut unsat = sat.unsat().clone();
    let edges = sat.edges();
    let synthetic_defs = sat.synthetic_defs.clone();
    let proj_concept_count = sat.concept_count;

    let mut inferred_union_supers: FxSet<(ConceptName, ConceptName)> = FxSet::default();
    let mut changed = true;
    while changed {
        check_cancel(cancel)?;
        changed = false;
        for (union, branches) in &named_unions {
            let live: Vec<ConceptName> = branches
                .iter()
                .copied()
                .filter(|branch| !unsat.contains(branch))
                .collect();
            if live.is_empty() {
                if unsat.insert(*union) {
                    for (raw, row) in s.iter().enumerate() {
                        let concept = ConceptName::from_raw(raw as u32);
                        if concept == *union || row.contains(union) {
                            unsat.insert(concept);
                        }
                    }
                    changed = true;
                }
                continue;
            }
            let mut common = s[live[0].as_u32() as usize].clone();
            common.insert(live[0]);
            for branch in &live[1..] {
                let row = &s[branch.as_u32() as usize];
                common.retain(|candidate| *candidate == *branch || row.contains(candidate));
            }
            common.retain(|candidate| {
                *candidate != *union && (candidate.as_u32() as usize) < public_count
            });
            for superclass in common {
                if !inferred_union_supers.insert((*union, superclass)) {
                    continue;
                }
                let mut consequences = s[superclass.as_u32() as usize].clone();
                consequences.insert(superclass);
                for (raw, row) in s.iter_mut().enumerate() {
                    if ConceptName::from_raw(raw as u32) == *union || row.contains(union) {
                        for consequence in consequences.iter().copied() {
                            changed |= row.insert(consequence);
                        }
                    }
                }
            }
        }
    }
    for (union, superclass) in inferred_union_supers {
        projection.add_axiom(Axiom::SubClassOf(
            Concept::named(union),
            Concept::named(superclass),
        ));
    }
    for (union, _) in &named_unions {
        if unsat.contains(union) {
            projection.add_axiom(Axiom::SubClassOf(Concept::named(*union), Concept::Bottom));
        }
    }

    if union_names.is_empty() {
        report.certified_case_closed = data_union_domain_assertions == 0;
        return Ok(report);
    }

    let told = crate::told::ToldFacts::extract(projection);
    let mut branches_by_union: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
    for &proxy in &union_names {
        if let Some(iri) = projection.interner().resolve_concept(proxy)
            && let Some(rest) = iri.strip_prefix("__shif_union_proxy__")
            && let Some((_, branch_list)) = rest.split_once("__")
        {
            let branches: Vec<ConceptName> = branch_list
                .split('_')
                .filter_map(|raw| raw.parse::<u32>().ok())
                .map(ConceptName::from_raw)
                .collect();
            if !branches.is_empty() {
                branches_by_union.insert(proxy, branches);
            }
        }
    }
    let mut domains: FxMap<RoleName, Vec<ConceptName>> = FxMap::default();
    let mut ranges: FxMap<RoleName, Vec<ConceptName>> = FxMap::default();
    let mut inverses: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
    let mut universals_by_role: FxMap<RoleName, FxMap<ConceptName, Vec<ConceptName>>> =
        FxMap::default();
    for (_, axiom) in projection.axioms() {
        match axiom {
            Axiom::ObjectPropertyDomain(Role::Atomic(role), Concept::Named(proxy))
                if union_names.contains(proxy) =>
            {
                domains.entry(*role).or_default().push(*proxy);
            }
            Axiom::ObjectPropertyRange(Role::Atomic(role), Concept::Named(proxy))
                if union_names.contains(proxy) =>
            {
                ranges.entry(*role).or_default().push(*proxy);
            }
            Axiom::InverseObjectProperties(Role::Atomic(left), Role::Atomic(right)) => {
                inverses.entry(*left).or_default().push(*right);
                inverses.entry(*right).or_default().push(*left);
            }
            Axiom::SubClassOf(Concept::Named(lhs), Concept::Forall(Role::Atomic(role), filler))
                if matches!(filler.as_ref(), Concept::Named(proxy) if union_names.contains(proxy)) =>
            {
                let Concept::Named(proxy) = filler.as_ref() else {
                    unreachable!()
                };
                universals_by_role
                    .entry(*role)
                    .or_default()
                    .entry(*lhs)
                    .or_default()
                    .push(*proxy);
            }
            _ => {}
        }
    }

    let mut active_by_union: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
    for (raw, row) in s.iter().enumerate() {
        if raw >= public_count {
            continue;
        }
        let candidate = ConceptName::from_raw(raw as u32);
        if unsat.contains(&candidate) {
            continue;
        }
        for &concept in row {
            if union_names.contains(&concept)
                && branches_by_union.get(&concept).is_some_and(|branches| {
                    !branches
                        .iter()
                        .any(|branch| *branch == candidate || row.contains(branch))
                })
            {
                active_by_union
                    .entry(concept)
                    .or_default()
                    .insert(candidate);
            }
        }
    }
    for (edge_idx, &(role, source, target)) in edges.iter().enumerate() {
        if edge_idx & 0x3fff == 0 {
            check_cancel(cancel)?;
        }
        for &proxy in domains.get(&role).into_iter().flatten() {
            active_by_union.entry(proxy).or_default().insert(source);
        }
        for &proxy in ranges.get(&role).into_iter().flatten() {
            active_by_union.entry(proxy).or_default().insert(target);
        }
        for &inverse in inverses.get(&role).into_iter().flatten() {
            for &proxy in ranges.get(&inverse).into_iter().flatten() {
                active_by_union.entry(proxy).or_default().insert(source);
            }
            for &proxy in domains.get(&inverse).into_iter().flatten() {
                active_by_union.entry(proxy).or_default().insert(target);
            }
        }
        if let Some(by_lhs) = universals_by_role.get(&role)
            && let Some(row) = s.get(source.as_u32() as usize)
        {
            if row.len() <= by_lhs.len() {
                for lhs in row {
                    if let Some(proxies) = by_lhs.get(lhs) {
                        for &proxy in proxies {
                            active_by_union.entry(proxy).or_default().insert(target);
                        }
                    }
                }
            } else {
                for (lhs, proxies) in by_lhs {
                    if row.contains(lhs) {
                        for &proxy in proxies {
                            active_by_union.entry(proxy).or_default().insert(target);
                        }
                    }
                }
            }
        }
    }

    let semantically_disjoint = |left: ConceptName, right: ConceptName| {
        let left_row = s.get(left.as_u32() as usize);
        let right_row = s.get(right.as_u32() as usize);
        left_row.is_some_and(|left_types| {
            right_row.is_some_and(|right_types| {
                left_types.iter().any(|&left_type| {
                    right_types
                        .iter()
                        .any(|&right_type| told.is_told_disjoint(left_type, right_type))
                })
            })
        })
    };
    let mut additions = Vec::new();
    let mut seen_additions: FxSet<(Vec<Concept>, Option<ConceptName>)> = FxSet::default();
    let mut has_unmaterializable_synthetic = false;
    let build_lhs_parts = |candidate: ConceptName, proxy: ConceptName| -> Option<Vec<Concept>> {
        let mut parts: Vec<Concept> = Vec::new();
        if (candidate.as_u32() as usize) < proj_concept_count {
            parts.push(Concept::named(candidate));
        } else {
            let def = synthetic_defs.get(&candidate)?;
            if let Concept::And(inner) = def {
                parts.extend(inner.iter().cloned());
            } else {
                parts.push(def.clone());
            }
        }
        let proxy_concept = Concept::named(proxy);
        if !parts.contains(&proxy_concept) {
            parts.push(proxy_concept);
        }
        // Deduplicate while keeping deterministic order.
        let mut unique: Vec<Concept> = Vec::with_capacity(parts.len());
        for part in parts {
            if !unique.contains(&part) {
                unique.push(part);
            }
        }
        (!unique.is_empty()).then_some(unique)
    };
    let mut push_addition =
        |candidate: ConceptName, proxy: ConceptName, target: Option<ConceptName>| -> bool {
            if let Some(t) = target
                && (t.as_u32() as usize) >= proj_concept_count
            {
                return false;
            }
            let Some(parts) = build_lhs_parts(candidate, proxy) else {
                return false;
            };
            if let Some(t) = target
                && parts.contains(&Concept::named(t))
            {
                return true;
            }
            if !seen_additions.insert((parts.clone(), target)) {
                return true;
            }
            match target {
                None => {
                    if parts.len() == 2
                        && matches!(parts[0], Concept::Named(_))
                        && matches!(parts[1], Concept::Named(_))
                    {
                        additions.push(Axiom::DisjointClasses(parts));
                    } else {
                        additions.push(Axiom::SubClassOf(Concept::and(parts), Concept::Bottom));
                    }
                }
                Some(t) => {
                    additions.push(Axiom::SubClassOf(Concept::and(parts), Concept::named(t)));
                }
            }
            true
        };
    let mut exact_cases = Vec::<(ConceptName, ConceptName, Vec<ConceptName>, usize)>::new();
    for (&proxy, candidates) in &active_by_union {
        check_cancel(cancel)?;
        let Some(branches) = branches_by_union.get(&proxy) else {
            continue;
        };
        for &candidate in candidates {
            if unsat.contains(&candidate) {
                continue;
            }
            report.active_candidates += 1;
            let live_branch_count = branches
                .iter()
                .filter(|branch| !unsat.contains(*branch))
                .count();
            let compatible = branches
                .iter()
                .copied()
                .filter(|branch| {
                    !unsat.contains(branch) && !semantically_disjoint(candidate, *branch)
                })
                .collect::<Vec<_>>();
            match compatible.as_slice() {
                [] => {
                    report.no_compatible_branches += 1;
                    if !push_addition(candidate, proxy, None) {
                        has_unmaterializable_synthetic = true;
                    }
                }
                [survivor] => {
                    report.singleton_compatible_branches += 1;
                    if *survivor != candidate && !push_addition(candidate, proxy, Some(*survivor)) {
                        has_unmaterializable_synthetic = true;
                    }
                }
                _ => {
                    exact_cases.push((proxy, candidate, compatible, live_branch_count));
                }
            }
        }
    }

    if !exact_cases.is_empty() {
        let requests: Vec<(ConceptName, Vec<ConceptName>)> = exact_cases
            .iter()
            .map(|(_, candidate, branches, _)| (*candidate, branches.clone()))
            .collect();
        report.exact_compatibility_pairs =
            requests.iter().map(|(_, branches)| branches.len()).sum();
        let Some(closures) = sat.classify_local_union_cases_with_cancel(&requests, cancel) else {
            return Err(crate::cancel::Cancelled);
        };
        for ((proxy, candidate, branches, live_branch_count), closure) in
            exact_cases.into_iter().zip(closures)
        {
            check_cancel(cancel)?;
            report.exact_incompatible_pairs += branches.len() - closure.compatible_branches.len();
            match closure.compatible_branches.as_slice() {
                [] => {
                    report.no_compatible_branches += 1;
                    if !push_addition(candidate, proxy, None) {
                        has_unmaterializable_synthetic = true;
                    }
                }
                [survivor] => {
                    report.singleton_compatible_branches += 1;
                    if *survivor != candidate && !push_addition(candidate, proxy, Some(*survivor)) {
                        has_unmaterializable_synthetic = true;
                    }
                }
                _ => {
                    let mut common = closure.common_types;
                    common.retain(|consequence| {
                        *consequence != candidate
                            && *consequence != proxy
                            && (consequence.as_u32() as usize) < proj_concept_count
                            && !s[candidate.as_u32() as usize].contains(consequence)
                            && !s[proxy.as_u32() as usize].contains(consequence)
                    });
                    for consequence in common {
                        report.multiple_branch_common_consequences += 1;
                        if !push_addition(candidate, proxy, Some(consequence)) {
                            has_unmaterializable_synthetic = true;
                        }
                    }
                    if closure.compatible_branches.len() == live_branch_count {
                        report.all_live_branches_compatible += 1;
                    } else {
                        report.ambiguous_multiple_branches += 1;
                        if report.ambiguous_examples.len() < 16 {
                            let resolve = |name: ConceptName| {
                                projection
                                    .interner()
                                    .resolve_concept(name)
                                    .unwrap_or("<synthetic>")
                            };
                            let branches = closure
                                .compatible_branches
                                .iter()
                                .map(|&branch| resolve(branch))
                                .collect::<Vec<_>>()
                                .join(" | ");
                            report.ambiguous_examples.push(format!(
                                "{} meets {} through [{}]",
                                resolve(candidate),
                                resolve(proxy),
                                branches,
                            ));
                        }
                    }
                }
            }
        }
    }
    for addition in additions {
        projection.add_axiom(addition);
    }
    // Every multi-survivor case above was replayed through the exact local
    // Horn conjunction oracle. The projection now contains every type common
    // to those compatible branches; zero/singleton cases were materialized
    // directly. Reaching this point is therefore the case-closure receipt.
    if let Some(slot) = out_shared_sat
        && named_unions.is_empty()
    {
        *slot = Some((sat, s, unsat, edges));
    }
    report.certified_case_closed =
        report.data_union_domain_assertions == 0 && !has_unmaterializable_synthetic;
    Ok(report)
}

/// Diagnose and close every active private union proxy. Multi-survivor cases
/// are retained in the report for visibility, but are certified only after an
/// exact local Horn probe materializes all consequences common to the surviving
/// branches.
#[must_use]
pub fn union_projection_refinement_report(ontology: &Ontology) -> UnionProjectionRefinementReport {
    let mut projection = in_fragment_projection(ontology);
    refine_projected_union_cases(&mut projection, ontology, None).unwrap_or_default()
}

// ---- Module re-interning -------------------------------------------------
//
// `classify_with_algo`'s fixed per-call cost sizes to the ontology's interner
// (`concept_count`), NOT the module size — so classifying a 3-axiom module that
// carries GALEN's full 2748-concept interner costs ~0.82 s. Re-interning the
// module into a FRESH interner holding only its own symbols makes that cost
// proportional to the module, which is what lets the coupling scale to large
// ontologies (otherwise every module classify is O(total interner)).
//
// Only the four name kinds are remapped (resolve the string in the source
// interner, re-intern in the fresh one). `Literal`/`DataRange`/`Datatype`
// payloads are inline values (datatypes are global, not per-ontology signature)
// and are cloned as-is. Results are mapped back to original ids by name string.

fn ri_concept_name(old: &Interner, new: &mut Interner, c: ConceptName) -> ConceptName {
    new.intern_concept(old.resolve_concept(c).expect("interned concept"))
}
fn ri_role_name(old: &Interner, new: &mut Interner, r: RoleName) -> RoleName {
    new.intern_role(old.resolve_role(r).expect("interned role"))
}
fn ri_individual(old: &Interner, new: &mut Interner, i: IndividualName) -> IndividualName {
    new.intern_individual(old.resolve_individual(i).expect("interned individual"))
}
fn ri_dprop(old: &Interner, new: &mut Interner, p: DataPropertyName) -> DataPropertyName {
    new.intern_data_property(
        old.resolve_data_property(p)
            .expect("interned data property"),
    )
}

fn ri_role(old: &Interner, new: &mut Interner, r: Role) -> Role {
    match r {
        Role::Atomic(x) => Role::Atomic(ri_role_name(old, new, x)),
        Role::Inverse(x) => Role::Inverse(ri_role_name(old, new, x)),
        Role::Top => Role::Top, // universal role has no name
    }
}

fn ri_subrole(old: &Interner, new: &mut Interner, s: &SubRoleExpression) -> SubRoleExpression {
    match s {
        SubRoleExpression::Role(r) => SubRoleExpression::Role(ri_role(old, new, *r)),
        SubRoleExpression::Chain(rs) => {
            SubRoleExpression::Chain(rs.iter().map(|r| ri_role(old, new, *r)).collect())
        }
    }
}

fn ri_concept(old: &Interner, new: &mut Interner, c: &Concept) -> Concept {
    match c {
        Concept::Top => Concept::Top,
        Concept::Bottom => Concept::Bottom,
        Concept::Named(x) => Concept::Named(ri_concept_name(old, new, *x)),
        Concept::Nominal(i) => Concept::Nominal(ri_individual(old, new, *i)),
        Concept::Not(inner) => Concept::Not(Box::new(ri_concept(old, new, inner))),
        Concept::And(parts) => {
            Concept::And(parts.iter().map(|p| ri_concept(old, new, p)).collect())
        }
        Concept::Or(parts) => Concept::Or(parts.iter().map(|p| ri_concept(old, new, p)).collect()),
        Concept::Exists(r, inner) => {
            Concept::Exists(ri_role(old, new, *r), Box::new(ri_concept(old, new, inner)))
        }
        Concept::Forall(r, inner) => {
            Concept::Forall(ri_role(old, new, *r), Box::new(ri_concept(old, new, inner)))
        }
        Concept::AtLeast(k, r, inner) => Concept::AtLeast(
            *k,
            ri_role(old, new, *r),
            Box::new(ri_concept(old, new, inner)),
        ),
        Concept::AtMost(k, r, inner) => Concept::AtMost(
            *k,
            ri_role(old, new, *r),
            Box::new(ri_concept(old, new, inner)),
        ),
        Concept::HasSelf(r) => Concept::HasSelf(ri_role(old, new, *r)),
        // Datatype payloads are global / inline — clone as-is, remap only the
        // data-property name.
        Concept::DataSomeValuesFrom(p, dr) => {
            Concept::DataSomeValuesFrom(ri_dprop(old, new, *p), dr.clone())
        }
        Concept::DataAllValuesFrom(p, dr) => {
            Concept::DataAllValuesFrom(ri_dprop(old, new, *p), dr.clone())
        }
        Concept::DataHasValue(p, l) => Concept::DataHasValue(ri_dprop(old, new, *p), l.clone()),
        Concept::DataMinCardinality(k, p, dr) => {
            Concept::DataMinCardinality(*k, ri_dprop(old, new, *p), dr.clone())
        }
        Concept::DataMaxCardinality(k, p, dr) => {
            Concept::DataMaxCardinality(*k, ri_dprop(old, new, *p), dr.clone())
        }
    }
}

fn ri_axiom(old: &Interner, new: &mut Interner, ax: &Axiom) -> Axiom {
    use Axiom::*;
    match ax {
        SubClassOf(a, b) => SubClassOf(ri_concept(old, new, a), ri_concept(old, new, b)),
        EquivalentClasses(cs) => {
            EquivalentClasses(cs.iter().map(|c| ri_concept(old, new, c)).collect())
        }
        DisjointClasses(cs) => {
            DisjointClasses(cs.iter().map(|c| ri_concept(old, new, c)).collect())
        }
        SubObjectPropertyOf(lhs, rhs) => {
            SubObjectPropertyOf(ri_subrole(old, new, lhs), ri_role(old, new, *rhs))
        }
        EquivalentObjectProperties(rs) => {
            EquivalentObjectProperties(rs.iter().map(|r| ri_role(old, new, *r)).collect())
        }
        DisjointObjectProperties(rs) => {
            DisjointObjectProperties(rs.iter().map(|r| ri_role(old, new, *r)).collect())
        }
        InverseObjectProperties(a, b) => {
            InverseObjectProperties(ri_role(old, new, *a), ri_role(old, new, *b))
        }
        ObjectPropertyDomain(r, c) => {
            ObjectPropertyDomain(ri_role(old, new, *r), ri_concept(old, new, c))
        }
        ObjectPropertyRange(r, c) => {
            ObjectPropertyRange(ri_role(old, new, *r), ri_concept(old, new, c))
        }
        FunctionalObjectProperty(r) => FunctionalObjectProperty(ri_role(old, new, *r)),
        InverseFunctionalObjectProperty(r) => {
            InverseFunctionalObjectProperty(ri_role(old, new, *r))
        }
        ReflexiveObjectProperty(r) => ReflexiveObjectProperty(ri_role(old, new, *r)),
        IrreflexiveObjectProperty(r) => IrreflexiveObjectProperty(ri_role(old, new, *r)),
        SymmetricObjectProperty(r) => SymmetricObjectProperty(ri_role(old, new, *r)),
        AsymmetricObjectProperty(r) => AsymmetricObjectProperty(ri_role(old, new, *r)),
        TransitiveObjectProperty(r) => TransitiveObjectProperty(ri_role(old, new, *r)),
        ClassAssertion(c, i) => {
            ClassAssertion(ri_concept(old, new, c), ri_individual(old, new, *i))
        }
        ObjectPropertyAssertion(r, a, b) => ObjectPropertyAssertion(
            ri_role(old, new, *r),
            ri_individual(old, new, *a),
            ri_individual(old, new, *b),
        ),
        NegativeObjectPropertyAssertion(r, a, b) => NegativeObjectPropertyAssertion(
            ri_role(old, new, *r),
            ri_individual(old, new, *a),
            ri_individual(old, new, *b),
        ),
        SameIndividual(is) => {
            SameIndividual(is.iter().map(|i| ri_individual(old, new, *i)).collect())
        }
        DifferentIndividuals(is) => {
            DifferentIndividuals(is.iter().map(|i| ri_individual(old, new, *i)).collect())
        }
        DataPropertyAssertion(p, i, l) => DataPropertyAssertion(
            ri_dprop(old, new, *p),
            ri_individual(old, new, *i),
            l.clone(),
        ),
        NegativeDataPropertyAssertion(p, i, l) => NegativeDataPropertyAssertion(
            ri_dprop(old, new, *p),
            ri_individual(old, new, *i),
            l.clone(),
        ),
        DataPropertyDomain(p, c) => {
            DataPropertyDomain(ri_dprop(old, new, *p), ri_concept(old, new, c))
        }
        DataPropertyRange(p, dr) => DataPropertyRange(ri_dprop(old, new, *p), dr.clone()),
        FunctionalDataProperty(p) => FunctionalDataProperty(ri_dprop(old, new, *p)),
        SubDataPropertyOf(a, b) => {
            SubDataPropertyOf(ri_dprop(old, new, *a), ri_dprop(old, new, *b))
        }
        EquivalentDataProperties(ps) => {
            EquivalentDataProperties(ps.iter().map(|p| ri_dprop(old, new, *p)).collect())
        }
        DisjointDataProperties(ps) => {
            DisjointDataProperties(ps.iter().map(|p| ri_dprop(old, new, *p)).collect())
        }
        DatatypeDefinition(dt, dr) => DatatypeDefinition(dt.clone(), dr.clone()),
        HasKey(c, rs, ps) => HasKey(
            ri_concept(old, new, c),
            rs.iter().map(|r| ri_role(old, new, *r)).collect(),
            ps.iter().map(|p| ri_dprop(old, new, *p)).collect(),
        ),
        DlSafeRule(rule) => {
            let mut remapped = rule.clone();
            remapped.body = rule
                .body
                .iter()
                .map(|atom| ri_rule_atom(old, new, atom))
                .collect();
            remapped.head = rule
                .head
                .iter()
                .map(|atom| ri_rule_atom(old, new, atom))
                .collect();
            DlSafeRule(remapped)
        }
    }
}

fn ri_rule_term(
    old: &Interner,
    new: &mut Interner,
    term: sroiq_syntax::Term,
) -> sroiq_syntax::Term {
    match term {
        sroiq_syntax::Term::Ind(individual) => {
            sroiq_syntax::Term::Ind(ri_individual(old, new, individual))
        }
        other => other,
    }
}

fn ri_rule_atom(
    old: &Interner,
    new: &mut Interner,
    atom: &sroiq_syntax::Atom,
) -> sroiq_syntax::Atom {
    match atom {
        sroiq_syntax::Atom::Concept { c, polarity, x } => sroiq_syntax::Atom::Concept {
            c: ri_concept_name(old, new, *c),
            polarity: *polarity,
            x: ri_rule_term(old, new, *x),
        },
        sroiq_syntax::Atom::Role { r, x, y } => sroiq_syntax::Atom::Role {
            r: ri_role(old, new, *r),
            x: ri_rule_term(old, new, *x),
            y: ri_rule_term(old, new, *y),
        },
        other => other.clone(),
    }
}

/// Build an ontology holding `module`'s axioms re-interned into a FRESH, minimal
/// interner (only the module's symbols). Equivalent semantically to
/// [`crate::locality::ontology_for_module`] but with `concept_count` proportional
/// to the module rather than the source ontology — so the matrix run on it is
/// fast even when the source interner is huge. Results are mapped back to source
/// ids by name string (see [`ModuleResult::from_reinterned`]).
/// Rebuild a locality module with a fresh interner containing only symbols
/// referenced by its axioms. Useful for diagnostic/export tooling as well as
/// the coupled classifier, because classifier setup otherwise scales with the
/// source ontology's entire interner even for a small module.
pub fn reinterned_module(src: &Ontology, module: &Module) -> Ontology {
    reinterned_module_with_check(src, module, || Ok::<_, std::convert::Infallible>(()))
        .expect("infallible module reinterning")
}

pub(crate) fn reinterned_module_with_check<E>(
    src: &Ontology,
    module: &Module,
    mut check: impl FnMut() -> Result<(), E>,
) -> Result<Ontology, E> {
    let mut out = Ontology::new();
    let old = src.interner();
    for (id, ax) in src.axioms() {
        check()?;
        if module.contains(id) {
            let new_ax = ri_axiom(old, out.interner_mut(), ax);
            out.add_axiom(new_ax);
        }
    }
    check()?;
    Ok(out)
}

// A symbol in the union-find used for the taint candidate scan.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Sym {
    C(u32),
    R(u32),
    P(u32),
    I(u32),
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]]; // path halving
        x = parent[x];
    }
    x
}

fn uf_union(parent: &mut [usize], a: usize, b: usize) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra != rb {
        parent[ra] = rb;
    }
}

/// Symbols (concepts/roles/properties/individuals) of `ax`, as `Sym`s.
fn axiom_syms(ax: &Axiom) -> Vec<Sym> {
    let mut sig = Signature::new();
    sig.extend_with_axiom(ax);
    let mut v = Vec::new();
    v.extend(sig.concepts.iter().map(|c| Sym::C(c.as_u32())));
    v.extend(sig.roles.iter().map(|r| Sym::R(r.as_u32())));
    v.extend(sig.properties.iter().map(|p| Sym::P(p.as_u32())));
    v.extend(sig.individuals.iter().map(|i| Sym::I(i.as_u32())));
    v
}

fn signature_from_syms(syms: &[Sym]) -> Signature {
    let mut signature = Signature::new();
    for sym in syms {
        match *sym {
            Sym::C(raw) => signature.add_concept(ConceptName::from_raw(raw)),
            Sym::R(raw) => signature.add_role(RoleName::from_raw(raw)),
            Sym::P(raw) => {
                signature
                    .properties
                    .insert(sroiq_syntax::DataPropertyName::from_raw(raw));
            }
            Sym::I(raw) => {
                signature
                    .individuals
                    .insert(sroiq_syntax::IndividualName::from_raw(raw));
            }
        };
    }
    signature
}

enum LocalityTriggers {
    Global,
    Symbols(Vec<Sym>),
}

fn trigger_set_cost(triggers: &[Sym], sym_freq: &FxMap<Sym, usize>) -> (usize, usize) {
    let freq_sum = triggers
        .iter()
        .map(|s| sym_freq.get(s).copied().unwrap_or(usize::MAX))
        .fold(0usize, usize::saturating_add);
    (triggers.len(), freq_sum)
}

fn pick_cheaper_triggers(
    a: Option<Vec<Sym>>,
    b: Option<Vec<Sym>>,
    sym_freq: &FxMap<Sym, usize>,
) -> Option<Vec<Sym>> {
    match (a, b) {
        (Some(va), Some(vb)) => {
            if trigger_set_cost(&va, sym_freq) <= trigger_set_cost(&vb, sym_freq) {
                Some(va)
            } else {
                Some(vb)
            }
        }
        (Some(v), None) | (None, Some(v)) => Some(v),
        (None, None) => None,
    }
}

fn dedup_syms(syms: &mut Vec<Sym>) {
    syms.sort_unstable_by_key(|sym| match sym {
        Sym::C(raw) => (0, *raw),
        Sym::R(raw) => (1, *raw),
        Sym::P(raw) => (2, *raw),
        Sym::I(raw) => (3, *raw),
    });
    syms.dedup();
}

/// Necessary trigger set for `!is_locally_bot(c, Σ)` (Theorem 11e).
///
/// Soundness invariant: if `Some(T)` is returned, then for every signature `Σ`,
/// `Σ ∩ T = ∅` implies `is_locally_bot(c, Σ) == true`.
/// When multiple conjuncts/disjunctive guards independently force `⊥`-locality
/// (such as `And(P₁, …, Pₖ)` or `Exists(R, D)`), choosing the single lowest-
/// frequency guard preserves soundness while avoiding hub-symbol fan-out.
fn necessary_non_bot_triggers(c: &Concept, sym_freq: &FxMap<Sym, usize>) -> Option<Vec<Sym>> {
    match c {
        Concept::Bottom => Some(Vec::new()),
        Concept::Top
        | Concept::Nominal(_)
        | Concept::Forall(..)
        | Concept::AtMost(..)
        | Concept::AtLeast(0, ..)
        | Concept::DataMinCardinality(0, ..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataMaxCardinality(..) => None,
        Concept::Named(n) => Some(vec![Sym::C(n.as_u32())]),
        Concept::Not(inner) => necessary_non_top_triggers(inner, sym_freq),
        Concept::And(parts) => {
            let mut best: Option<Vec<Sym>> = None;
            for p in parts {
                if let Some(cand) = necessary_non_bot_triggers(p, sym_freq) {
                    best = pick_cheaper_triggers(best, Some(cand), sym_freq);
                    if best.as_ref().is_some_and(Vec::is_empty) {
                        break;
                    }
                }
            }
            best
        }
        Concept::Or(parts) => {
            let mut union = Vec::new();
            for p in parts {
                let sub = necessary_non_bot_triggers(p, sym_freq)?;
                union.extend(sub);
            }
            dedup_syms(&mut union);
            Some(union)
        }
        Concept::Exists(r, inner) | Concept::AtLeast(1.., r, inner) => {
            let role_cand = r.name().map(|rn| vec![Sym::R(rn.as_u32())]);
            let inner_cand = necessary_non_bot_triggers(inner, sym_freq);
            pick_cheaper_triggers(role_cand, inner_cand, sym_freq)
        }
        Concept::HasSelf(r) => r.name().map(|rn| vec![Sym::R(rn.as_u32())]),
        Concept::DataSomeValuesFrom(p, _)
        | Concept::DataHasValue(p, _)
        | Concept::DataMinCardinality(1.., p, _) => Some(vec![Sym::P(p.as_u32())]),
    }
}

/// Dual necessary trigger set for `!is_locally_top(c, Σ)` (Theorem 11e).
///
/// Soundness invariant: if `Some(T)` is returned, then for every signature `Σ`,
/// `Σ ∩ T = ∅` implies `is_locally_top(c, Σ) == true`.
fn necessary_non_top_triggers(c: &Concept, sym_freq: &FxMap<Sym, usize>) -> Option<Vec<Sym>> {
    match c {
        Concept::Top | Concept::AtLeast(0, ..) => Some(Vec::new()),
        Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::Exists(..)
        | Concept::AtLeast(1.., ..)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..) => None,
        Concept::Not(inner) => necessary_non_bot_triggers(inner, sym_freq),
        Concept::And(parts) => {
            let mut union = Vec::new();
            for p in parts {
                let sub = necessary_non_top_triggers(p, sym_freq)?;
                union.extend(sub);
            }
            dedup_syms(&mut union);
            Some(union)
        }
        Concept::Or(parts) => {
            let mut best: Option<Vec<Sym>> = None;
            for p in parts {
                if let Some(cand) = necessary_non_top_triggers(p, sym_freq) {
                    best = pick_cheaper_triggers(best, Some(cand), sym_freq);
                    if best.as_ref().is_some_and(Vec::is_empty) {
                        break;
                    }
                }
            }
            best
        }
        Concept::Forall(r, inner) => {
            let role_cand = r.name().map(|rn| vec![Sym::R(rn.as_u32())]);
            let inner_cand = necessary_non_top_triggers(inner, sym_freq);
            pick_cheaper_triggers(role_cand, inner_cand, sym_freq)
        }
        Concept::AtMost(_, r, _) => r.name().map(|rn| vec![Sym::R(rn.as_u32())]),
        Concept::DataAllValuesFrom(p, _) | Concept::DataMaxCardinality(_, p, _) => {
            Some(vec![Sym::P(p.as_u32())])
        }
    }
}

/// Necessary symbol activators for one syntactic bottom-locality axiom.
///
/// Soundness invariant: whenever `LocalityTriggers::Symbols(T)` is returned,
/// any signature `Σ` disjoint from `T` keeps `is_axiom_locally_bot(axiom, Σ)`
/// true, so no bottom-module can pull `axiom` before its working signature
/// contains at least one symbol in `T`.
fn locality_triggers(
    axiom: &Axiom,
    syms: &[Sym],
    sym_freq: &FxMap<Sym, usize>,
) -> LocalityTriggers {
    if !crate::locality::is_axiom_locally_bot(axiom, &Signature::new()) {
        return LocalityTriggers::Global;
    }
    if syms.is_empty() {
        return LocalityTriggers::Symbols(Vec::new());
    }
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => {
            let lhs_t = necessary_non_bot_triggers(lhs, sym_freq);
            let rhs_t = necessary_non_top_triggers(rhs, sym_freq);
            return match pick_cheaper_triggers(lhs_t, rhs_t, sym_freq) {
                Some(t) => LocalityTriggers::Symbols(t),
                None => LocalityTriggers::Global,
            };
        }
        Axiom::EquivalentClasses(parts) => {
            let bot_t: Vec<Option<Vec<Sym>>> = parts
                .iter()
                .map(|c| necessary_non_bot_triggers(c, sym_freq))
                .collect();
            let top_t: Vec<Option<Vec<Sym>>> = parts
                .iter()
                .map(|c| necessary_non_top_triggers(c, sym_freq))
                .collect();
            let mut union = Vec::new();
            for (i, bi) in bot_t.iter().enumerate() {
                for (j, tj) in top_t.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    let Some(pair_t) = pick_cheaper_triggers(bi.clone(), tj.clone(), sym_freq)
                    else {
                        return LocalityTriggers::Global;
                    };
                    union.extend(pair_t);
                }
            }
            dedup_syms(&mut union);
            return LocalityTriggers::Symbols(union);
        }
        Axiom::DisjointClasses(parts) => {
            let bot_t: Vec<Option<Vec<Sym>>> = parts
                .iter()
                .map(|c| necessary_non_bot_triggers(c, sym_freq))
                .collect();
            let none_positions: Vec<usize> = bot_t
                .iter()
                .enumerate()
                .filter_map(|(i, t)| t.is_none().then_some(i))
                .collect();
            if none_positions.len() > 1 {
                return LocalityTriggers::Global;
            }
            let omit_idx = if let Some(&idx) = none_positions.first() {
                Some(idx)
            } else {
                bot_t
                    .iter()
                    .enumerate()
                    .max_by_key(|(_, t)| trigger_set_cost(t.as_deref().unwrap_or(&[]), sym_freq))
                    .map(|(i, _)| i)
            };
            let mut union = Vec::new();
            for (i, t) in bot_t.into_iter().enumerate() {
                if Some(i) == omit_idx {
                    continue;
                }
                if let Some(v) = t {
                    union.extend(v);
                }
            }
            dedup_syms(&mut union);
            return LocalityTriggers::Symbols(union);
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), _) => {
            return match r.name() {
                Some(rn) => LocalityTriggers::Symbols(vec![Sym::R(rn.as_u32())]),
                None => LocalityTriggers::Global,
            };
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), _) => {
            let mut best: Option<Vec<Sym>> = None;
            for r in rs {
                if let Some(rn) = r.name() {
                    best = pick_cheaper_triggers(best, Some(vec![Sym::R(rn.as_u32())]), sym_freq);
                }
            }
            return match best {
                Some(t) => LocalityTriggers::Symbols(t),
                None => LocalityTriggers::Global,
            };
        }
        _ => {}
    }
    if syms.len() > 10 {
        return LocalityTriggers::Symbols(syms.to_vec());
    }
    let mut masks: Vec<usize> = (1..(1usize << syms.len())).collect();
    masks.sort_unstable_by_key(|mask| mask.count_ones());
    let mut minimal = Vec::<usize>::new();
    for mask in masks {
        // This is bit-set inclusion, not equality with an element.
        #[allow(clippy::manual_contains)]
        if minimal.iter().any(|known| mask & *known == *known) {
            continue;
        }
        let subset: Vec<Sym> = syms
            .iter()
            .enumerate()
            .filter_map(|(index, sym)| ((mask >> index) & 1 == 1).then_some(*sym))
            .collect();
        if !crate::locality::is_axiom_locally_bot(axiom, &signature_from_syms(&subset)) {
            minimal.push(mask);
        }
    }
    let mut triggers = FxSet::default();
    for mask in minimal {
        for (index, sym) in syms.iter().enumerate() {
            if (mask >> index) & 1 == 1 {
                triggers.insert(*sym);
            }
        }
    }
    LocalityTriggers::Symbols(triggers.into_iter().collect())
}

/// Directional, sound over-approximation of residue-tainted concepts.
///
/// The legacy co-occurrence component treats every axiom as bidirectional and
/// therefore expands to nearly every class in merged biomedical ontologies.
/// Here an edge runs only from a necessary locality activator to symbols
/// learned when that axiom is pulled. Reverse reachability from residue
/// activators then contains every seed whose bottom-module can reach residue,
/// while avoiding both `A ⊑ B` false back-edges and conjunctive hub fan-out.
fn directed_residue_taint_candidates(
    ontology: &Ontology,
    residue: &BTreeSet<AxiomId>,
    n: usize,
) -> Vec<ConceptName> {
    let mut sym_freq: FxMap<Sym, usize> = FxMap::default();
    let mut cached_syms: Vec<(AxiomId, &Axiom, Vec<Sym>)> = Vec::with_capacity(ontology.len());
    for (id, axiom) in ontology.axioms() {
        let mut syms = axiom_syms(axiom);
        dedup_syms(&mut syms);
        for &sym in &syms {
            *sym_freq.entry(sym).or_insert(0) += 1;
        }
        cached_syms.push((id, axiom, syms));
    }
    let mut reverse: FxMap<Sym, FxSet<Sym>> = FxMap::default();
    let mut global_symbols = FxSet::default();
    let mut residue_targets = FxSet::default();
    let mut residue_global = false;
    for (id, axiom, syms) in cached_syms {
        match locality_triggers(axiom, &syms, &sym_freq) {
            LocalityTriggers::Global => {
                global_symbols.extend(syms.iter().copied());
                if residue.contains(&id) {
                    residue_global = true;
                }
            }
            LocalityTriggers::Symbols(triggers) => {
                for &symbol in &syms {
                    reverse
                        .entry(symbol)
                        .or_default()
                        .extend(triggers.iter().copied());
                }
                if residue.contains(&id) {
                    residue_targets.extend(triggers);
                }
            }
        }
    }
    if residue_global {
        return (0..n)
            .map(|raw| ConceptName::from_raw(raw as u32))
            .collect();
    }
    let mut reachable = residue_targets.clone();
    let mut stack: Vec<Sym> = residue_targets.into_iter().collect();
    while let Some(symbol) = stack.pop() {
        for predecessor in reverse.get(&symbol).into_iter().flatten() {
            if reachable.insert(*predecessor) {
                stack.push(*predecessor);
            }
        }
    }
    if global_symbols
        .iter()
        .any(|symbol| reachable.contains(symbol))
    {
        return (0..n)
            .map(|raw| ConceptName::from_raw(raw as u32))
            .collect();
    }
    (0..n)
        .filter_map(|raw| {
            reachable
                .contains(&Sym::C(raw as u32))
                .then_some(ConceptName::from_raw(raw as u32))
        })
        .collect()
}

/// Pre-indexed equivalent of the fixed-point bottom-locality extractor.
/// Locality of an axiom can change only when one of that axiom's own symbols
/// enters the working signature, so revisiting the axiom from a symbol index
/// is exact and avoids rescanning the complete ontology on every pass.
struct IndexedLocalityExtractor {
    axioms_by_symbol: FxMap<Sym, Vec<AxiomId>>,
    symbols_by_axiom: Vec<Vec<Sym>>,
    global_axioms: Vec<AxiomId>,
}

impl IndexedLocalityExtractor {
    fn new(ontology: &Ontology) -> Self {
        let mut axioms_by_symbol: FxMap<Sym, Vec<AxiomId>> = FxMap::default();
        let mut symbols_by_axiom = Vec::with_capacity(ontology.len());
        let mut global_axioms = Vec::new();
        for (id, axiom) in ontology.axioms() {
            let mut symbols = axiom_syms(axiom);
            symbols.sort_unstable_by_key(|sym| match sym {
                Sym::C(raw) => (0, *raw),
                Sym::R(raw) => (1, *raw),
                Sym::P(raw) => (2, *raw),
                Sym::I(raw) => (3, *raw),
            });
            symbols.dedup();
            for &symbol in &symbols {
                axioms_by_symbol.entry(symbol).or_default().push(id);
            }
            if !crate::locality::is_axiom_locally_bot(axiom, &Signature::new()) {
                global_axioms.push(id);
            }
            symbols_by_axiom.push(symbols);
        }
        Self {
            axioms_by_symbol,
            symbols_by_axiom,
            global_axioms,
        }
    }

    fn insert_symbol(
        symbol: Sym,
        signature: &mut Signature,
        present: &mut FxSet<Sym>,
        queue: &mut VecDeque<Sym>,
    ) {
        if !present.insert(symbol) {
            return;
        }
        match symbol {
            Sym::C(raw) => signature.add_concept(ConceptName::from_raw(raw)),
            Sym::R(raw) => signature.add_role(RoleName::from_raw(raw)),
            Sym::P(raw) => {
                signature
                    .properties
                    .insert(sroiq_syntax::DataPropertyName::from_raw(raw));
            }
            Sym::I(raw) => {
                signature
                    .individuals
                    .insert(sroiq_syntax::IndividualName::from_raw(raw));
            }
        }
        queue.push_back(symbol);
    }

    fn pull_axiom(
        &self,
        id: AxiomId,
        module_axioms: &mut BTreeSet<AxiomId>,
        signature: &mut Signature,
        present: &mut FxSet<Sym>,
        queue: &mut VecDeque<Sym>,
    ) {
        if !module_axioms.insert(id) {
            return;
        }
        for &symbol in &self.symbols_by_axiom[id.as_u32() as usize] {
            Self::insert_symbol(symbol, signature, present, queue);
        }
    }

    fn extract(&self, ontology: &Ontology, concept: ConceptName) -> Module {
        let mut signature = Signature::new();
        let mut present = FxSet::default();
        let mut queue = VecDeque::new();
        let mut module_axioms = BTreeSet::new();
        Self::insert_symbol(
            Sym::C(concept.as_u32()),
            &mut signature,
            &mut present,
            &mut queue,
        );
        for &id in &self.global_axioms {
            self.pull_axiom(
                id,
                &mut module_axioms,
                &mut signature,
                &mut present,
                &mut queue,
            );
        }
        while let Some(symbol) = queue.pop_front() {
            for &id in self.axioms_by_symbol.get(&symbol).into_iter().flatten() {
                if module_axioms.contains(&id) {
                    continue;
                }
                let axiom = ontology
                    .axiom(id)
                    .expect("locality index contains a source axiom id");
                if !crate::locality::is_axiom_locally_bot(axiom, &signature) {
                    self.pull_axiom(
                        id,
                        &mut module_axioms,
                        &mut signature,
                        &mut present,
                        &mut queue,
                    );
                }
            }
        }
        Module {
            axioms: module_axioms,
            signature,
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IndexedTaintReport {
    pub total_residue_axioms: usize,
    pub projected_named_union_axioms: usize,
    pub hard_residue_axioms: usize,
    pub candidates: usize,
    pub tainted_concepts: usize,
    pub union_axioms: usize,
    pub missing_residue_axioms: usize,
    pub residue_dependency_groups: usize,
    pub largest_group_concepts: usize,
    pub largest_group_union_axioms: usize,
    pub largest_group_residue_axioms: Vec<String>,
    pub group_union_axiom_sizes: Vec<usize>,
}

/// Diagnostic exact taint scan using the event-driven locality extractor.
/// The production dispatcher continues to use its established cap until this
/// path has been externally timed and differentially validated.
#[must_use]
pub fn indexed_residue_taint_report(ontology: &Ontology) -> IndexedTaintReport {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let total_residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(_, ax)| !axiom_in_fragment(ax, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    if total_residue.is_empty() {
        return IndexedTaintReport::default();
    }
    let projected_named_unions: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter_map(|(id, axiom)| {
            if !total_residue.contains(&id) {
                return None;
            }
            matches!(
                axiom,
                Axiom::EquivalentClasses(parts)
                    if parts.len() == 2
                        && matches!(
                            (&parts[0], &parts[1]),
                            (Concept::Named(_), Concept::Or(branches))
                                | (Concept::Or(branches), Concept::Named(_))
                                if !branches.is_empty()
                                    && branches.iter().all(|branch| matches!(branch, Concept::Named(_)))
                        )
            )
            .then_some(id)
        })
        .collect();
    let residue: BTreeSet<AxiomId> = total_residue
        .difference(&projected_named_unions)
        .copied()
        .collect();
    if residue.is_empty() {
        return IndexedTaintReport {
            total_residue_axioms: total_residue.len(),
            projected_named_union_axioms: projected_named_unions.len(),
            ..IndexedTaintReport::default()
        };
    }
    let candidates =
        residue_taint_candidates(ontology, &residue, ontology.interner().concept_count());
    let extractor = IndexedLocalityExtractor::new(ontology);
    let tainted: Vec<Module> = candidates
        .par_iter()
        .filter_map(|&concept| {
            let module = extractor.extract(ontology, concept);
            (!module.axioms.is_disjoint(&residue)).then_some(module)
        })
        .collect();
    let union_axioms: BTreeSet<AxiomId> = tainted
        .iter()
        .flat_map(|module| module.axioms.iter().copied())
        .collect();
    let mut groups: BTreeMap<Vec<AxiomId>, (usize, BTreeSet<AxiomId>)> = BTreeMap::new();
    for module in &tainted {
        let dependency: Vec<AxiomId> = module.axioms.intersection(&residue).copied().collect();
        let (concepts, axioms) = groups.entry(dependency).or_default();
        *concepts += 1;
        axioms.extend(module.axioms.iter().copied());
    }
    let largest_group_concepts = groups
        .values()
        .map(|(concepts, _)| *concepts)
        .max()
        .unwrap_or(0);
    let largest_group_key = groups
        .iter()
        .max_by_key(|(_, (_, axioms))| axioms.len())
        .map(|(dependency, _)| dependency.clone())
        .unwrap_or_default();
    let largest_group_residue_axioms: Vec<String> = largest_group_key
        .iter()
        .filter_map(|id| {
            ontology
                .axiom(*id)
                .map(|axiom| format!("{}: {axiom:?}", id.as_u32()))
        })
        .collect();
    let mut group_union_axiom_sizes: Vec<usize> =
        groups.values().map(|(_, axioms)| axioms.len()).collect();
    group_union_axiom_sizes.sort_unstable();
    let largest_group_union_axioms = group_union_axiom_sizes.last().copied().unwrap_or(0);
    IndexedTaintReport {
        total_residue_axioms: total_residue.len(),
        projected_named_union_axioms: projected_named_unions.len(),
        hard_residue_axioms: residue.len(),
        candidates: candidates.len(),
        tainted_concepts: tainted.len(),
        union_axioms: union_axioms.len(),
        missing_residue_axioms: residue.difference(&union_axioms).count(),
        residue_dependency_groups: groups.len(),
        largest_group_concepts,
        largest_group_union_axioms,
        largest_group_residue_axioms,
        group_union_axiom_sizes,
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IndexedInversePairSlice {
    pub left: String,
    pub right: String,
    pub concepts: usize,
    pub union_axioms: usize,
    pub dependency_groups: usize,
    pub group_concept_sizes: Vec<usize>,
    pub group_union_axiom_sizes: Vec<usize>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IndexedInverseContextReport {
    pub unsafe_roles: usize,
    pub inverse_axioms: usize,
    pub complex_role_axioms: usize,
    pub tainted_concepts: usize,
    pub union_axioms: usize,
    pub dependency_groups: usize,
    pub largest_group_concepts: usize,
    pub largest_group_union_axioms: usize,
    pub pair_slices: Vec<IndexedInversePairSlice>,
    pub example_concepts: Vec<String>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct InverseContextNearMissReport {
    pub eligible_definitions: usize,
    pub candidate_roots: usize,
    pub bounded_module_roots: usize,
    pub unique_bounded_module_fingerprints: usize,
    pub bounded_module_union_axioms: usize,
    pub contextual_inverse_signature_groups: usize,
    pub contextual_signature_roots: usize,
    pub largest_contextual_signature_roots: usize,
    pub largest_contextual_signature_union_axioms: usize,
    pub near_miss_definition_groups: usize,
    pub largest_definition_group_roots: usize,
    pub largest_definition_group_union_axioms: usize,
    pub bounded_definition_candidate_roots: usize,
    pub bounded_support_roots: usize,
    pub unique_bounded_support_fingerprints: usize,
    pub bounded_support_union_concepts: usize,
    pub example_roots: Vec<String>,
}

fn inverse_context_near_miss_pairs(ontology: &Ontology) -> Vec<(ConceptName, ConceptName)> {
    let unsafe_roles = horn_completion_unsafe_roles(ontology);
    if unsafe_roles.is_empty() {
        return Vec::new();
    }
    type ContextDefinition = (ConceptName, Vec<ConceptName>, Vec<(RoleName, ConceptName)>);
    let definitions: Vec<ContextDefinition> = ontology
        .axioms()
        .filter_map(|(_, axiom)| {
            let Axiom::EquivalentClasses(parts) = axiom else {
                return None;
            };
            if parts.len() != 2 {
                return None;
            }
            let (defined, body) = match (&parts[0], &parts[1]) {
                (Concept::Named(defined), Concept::And(body))
                | (Concept::And(body), Concept::Named(defined)) => (*defined, body),
                _ => return None,
            };
            let relevant_existential = body.iter().any(|part| {
                matches!(part, Concept::Exists(role, _) if role.name().is_some_and(|role| unsafe_roles.contains(&role)))
            });
            if !relevant_existential {
                return None;
            }
            let named: Vec<ConceptName> = body
                .iter()
                .filter_map(|part| match part {
                    Concept::Named(name) => Some(*name),
                    _ => None,
                })
                .collect();
            let existentials: Vec<(RoleName, ConceptName)> = body
                .iter()
                .filter_map(|part| match part {
                    Concept::Exists(role, filler) => match (role.name(), filler.as_ref()) {
                        (Some(role), Concept::Named(filler)) => Some((role, *filler)),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            (!named.is_empty() && !existentials.is_empty())
                .then_some((defined, named, existentials))
        })
        .collect();
    if definitions.is_empty() {
        return Vec::new();
    }
    let mut projection = in_fragment_projection(ontology);
    if refine_projected_union_cases(&mut projection, ontology, None).is_err() {
        return Vec::new();
    }
    let Some(((supers, unsat, edges), activations)) =
        crate::el::classify_s_contextual_activations_with_cancel(&projection, None)
    else {
        return Vec::new();
    };
    // Dense inverse schemas deliberately skip retaining witness-local
    // provenance after an edge-local range, inverse-domain, or universal
    // label is activated. Reconstruct the sources at which such a label can
    // actually arise. This is a necessary seed for the contextual paths
    // repaired by a local module, and is narrower than every source
    // participating in any mixed role chain.
    let mut contextual_activation_edges: FxMap<
        (RoleName, ConceptName, ConceptName),
        Vec<ConceptName>,
    > = FxMap::default();
    for (role, source, target, local_type) in activations {
        contextual_activation_edges
            .entry((role, source, target))
            .or_default()
            .push(local_type);
    }
    let mut targets: FxMap<(RoleName, ConceptName), FxSet<ConceptName>> = FxMap::default();
    let mut edge_sources = FxSet::default();
    for (role, source, target) in edges {
        targets.entry((role, source)).or_default().insert(target);
        edge_sources.insert((role, source));
    }
    let mixed_chains: Vec<(RoleName, RoleName)> = ontology
        .axioms()
        .filter_map(|(_, axiom)| {
            let Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), target) = axiom else {
                return None;
            };
            if chain.len() != 2 {
                return None;
            }
            let (Some(first), Some(second), Some(target)) =
                (chain[0].name(), chain[1].name(), target.name())
            else {
                return None;
            };
            (first != second
                && (unsafe_roles.contains(&first)
                    || unsafe_roles.contains(&second)
                    || unsafe_roles.contains(&target)))
            .then_some((first, second))
        })
        .collect();
    let mut mixed_chain_sources = FxSet::default();
    for (first, second) in mixed_chains {
        for (&(role, source), middle_nodes) in &targets {
            if role != first {
                continue;
            }
            if middle_nodes
                .iter()
                .any(|middle| edge_sources.contains(&(second, *middle)))
            {
                mixed_chain_sources.insert(source);
            }
        }
    }
    let mut candidates = FxSet::default();
    for (defined, requirements, required_existentials) in definitions {
        for raw in 0..ontology.interner().concept_count() {
            let root = ConceptName::from_raw(raw as u32);
            if root == defined || unsat.contains(&root) {
                continue;
            }
            let Some(row) = supers.get(raw) else {
                continue;
            };
            if !row.contains(&defined)
                && mixed_chain_sources.contains(&root)
                && requirements
                    .iter()
                    .all(|requirement| root == *requirement || row.contains(requirement))
                && required_existentials.iter().all(|(role, filler)| {
                    targets.get(&(*role, root)).is_some_and(|edge_targets| {
                        edge_targets.iter().any(|target| {
                            contextual_activation_edges.contains_key(&(*role, root, *target))
                                && supers.get(target.as_u32() as usize).is_some_and(
                                    |target_types| {
                                        target != filler && !target_types.contains(filler)
                                    },
                                )
                        })
                    })
                })
            {
                candidates.insert((root, defined));
            }
        }
    }
    let mut candidates: Vec<(ConceptName, ConceptName)> = candidates.into_iter().collect();
    candidates.sort_unstable();
    candidates
}

#[must_use]
pub fn inverse_context_near_miss_report(ontology: &Ontology) -> InverseContextNearMissReport {
    let unsafe_roles = horn_completion_unsafe_roles(ontology);
    let eligible_definitions = ontology
        .axioms()
        .filter(|(_, axiom)| {
            matches!(
                axiom,
                Axiom::EquivalentClasses(parts)
                    if parts.len() == 2
                        && parts.iter().any(|part| matches!(part, Concept::Named(_)))
                        && parts.iter().any(|part| matches!(part, Concept::And(body)
                            if body.iter().any(|member| matches!(member, Concept::Exists(role, _)
                                if role.name().is_some_and(|role| unsafe_roles.contains(&role))))
                            && body.iter().any(|member| matches!(member, Concept::Named(_)))))
            )
        })
        .count();
    let pairs = inverse_context_near_miss_pairs(ontology);
    let mut roots: Vec<ConceptName> = pairs.iter().map(|(root, _)| *root).collect();
    roots.sort_unstable();
    roots.dedup();
    let extractor = IndexedLocalityExtractor::new(ontology);
    let bounded_modules: Vec<(ConceptName, Module)> = roots
        .par_iter()
        .filter_map(|root| {
            let module = extractor.extract(ontology, *root);
            (module.axioms.len() <= 4_096).then_some((*root, module))
        })
        .collect();
    let bounded_module_union_axioms = bounded_modules
        .iter()
        .flat_map(|(_, module)| module.axioms.iter().copied())
        .collect::<BTreeSet<_>>()
        .len();
    let unique_bounded_module_fingerprints = bounded_modules
        .iter()
        .map(|(_, module)| {
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            module.axioms.hash(&mut hasher);
            (module.axioms.len(), hasher.finish())
        })
        .collect::<BTreeSet<_>>()
        .len();
    let mut inverse_signature_groups: BTreeMap<Vec<AxiomId>, (usize, BTreeSet<AxiomId>)> =
        BTreeMap::new();
    for (_, module) in &bounded_modules {
        let inverse_signature: Vec<AxiomId> = module
            .axioms
            .iter()
            .copied()
            .filter(|axiom| {
                matches!(
                    ontology.axiom(*axiom),
                    Some(Axiom::InverseObjectProperties(_, _))
                )
            })
            .collect();
        if inverse_signature.is_empty()
            || inverse_signature.len() * 2 > crate::el::MAX_CONTEXTUAL_INVERSE_ROLES
        {
            continue;
        }
        let group = inverse_signature_groups
            .entry(inverse_signature)
            .or_default();
        group.0 += 1;
        group.1.extend(module.axioms.iter().copied());
    }
    let contextual_signature_roots = inverse_signature_groups
        .values()
        .map(|(roots, _)| roots)
        .sum();
    let largest_contextual_signature_roots = inverse_signature_groups
        .values()
        .map(|(roots, _)| *roots)
        .max()
        .unwrap_or(0);
    let largest_contextual_signature_union_axioms = inverse_signature_groups
        .values()
        .map(|(_, axioms)| axioms.len())
        .max()
        .unwrap_or(0);
    let bounded_by_root: FxMap<ConceptName, &Module> = bounded_modules
        .iter()
        .map(|(root, module)| (*root, module))
        .collect();
    let mut definition_groups: BTreeMap<ConceptName, (FxSet<ConceptName>, BTreeSet<AxiomId>)> =
        BTreeMap::new();
    for &(root, defined) in &pairs {
        let Some(module) = bounded_by_root.get(&root) else {
            continue;
        };
        let group = definition_groups.entry(defined).or_default();
        group.0.insert(root);
        group.1.extend(module.axioms.iter().copied());
    }
    let largest_definition_group_roots = definition_groups
        .values()
        .map(|(roots, _)| roots.len())
        .max()
        .unwrap_or(0);
    let largest_definition_group_union_axioms = definition_groups
        .values()
        .map(|(_, axioms)| axioms.len())
        .max()
        .unwrap_or(0);
    let bounded_definition_candidate_roots = definition_groups
        .values()
        .filter(|(roots, _)| roots.len() <= MAX_CONTEXTUAL_DEFINITION_CANDIDATES)
        .flat_map(|(roots, _)| roots.iter().copied())
        .collect::<BTreeSet<_>>()
        .len();
    let mut projection = in_fragment_projection(ontology);
    let _ = refine_projected_union_cases(&mut projection, ontology, None);
    let unsafe_roles = horn_completion_unsafe_roles(&projection);
    let support_closures: Vec<Vec<ConceptName>> =
        if let Some((_, _, edges)) = crate::el::classify_s_edges_with_cancel(&projection, None) {
            let mut outgoing: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
            for (role, source, target) in edges {
                if unsafe_roles.contains(&role) {
                    outgoing.entry(source).or_default().push(target);
                }
            }
            roots
                .par_iter()
                .filter_map(|root| {
                    let mut closure = FxSet::from_iter([*root]);
                    let mut queue = VecDeque::from([*root]);
                    while let Some(source) = queue.pop_front() {
                        if let Some(targets) = outgoing.get(&source) {
                            for &target in targets {
                                if closure.insert(target) {
                                    if closure.len() > 256 {
                                        return None;
                                    }
                                    queue.push_back(target);
                                }
                            }
                        }
                    }
                    let mut closure: Vec<ConceptName> = closure.into_iter().collect();
                    closure.sort_unstable();
                    Some(closure)
                })
                .collect()
        } else {
            Vec::new()
        };
    let unique_bounded_support_fingerprints = support_closures
        .iter()
        .map(|closure| {
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            closure.hash(&mut hasher);
            (closure.len(), hasher.finish())
        })
        .collect::<BTreeSet<_>>()
        .len();
    let bounded_support_union_concepts = support_closures
        .iter()
        .flat_map(|closure| closure.iter().copied())
        .collect::<BTreeSet<_>>()
        .len();
    let example_roots = roots
        .iter()
        .take(64)
        .filter_map(|root| {
            ontology
                .interner()
                .resolve_concept(*root)
                .map(str::to_owned)
        })
        .collect();
    InverseContextNearMissReport {
        eligible_definitions,
        candidate_roots: roots.len(),
        bounded_module_roots: bounded_modules.len(),
        unique_bounded_module_fingerprints,
        bounded_module_union_axioms,
        contextual_inverse_signature_groups: inverse_signature_groups.len(),
        contextual_signature_roots,
        largest_contextual_signature_roots,
        largest_contextual_signature_union_axioms,
        near_miss_definition_groups: definition_groups.len(),
        largest_definition_group_roots,
        largest_definition_group_union_axioms,
        bounded_definition_candidate_roots,
        bounded_support_roots: support_closures.len(),
        unique_bounded_support_fingerprints,
        bounded_support_union_concepts,
        example_roots,
    }
}

/// Exact locality scan for rows whose own bottom module contains both an
/// unsafe inverse declaration and transitive/chain machinery on that inverse
/// component. This is the source-local candidate set for contextual Horn
/// completion; unlike backward reachability over the global canonical edge
/// graph, unrelated roots never enter the set.
#[must_use]
pub fn indexed_inverse_context_report(ontology: &Ontology) -> IndexedInverseContextReport {
    let unsafe_roles = horn_completion_unsafe_roles(ontology);
    if unsafe_roles.is_empty() {
        return IndexedInverseContextReport::default();
    }
    let mut inverse_axioms = BTreeSet::new();
    let mut complex_axioms = BTreeSet::new();
    let mut inverse_pairs = Vec::new();
    for (id, axiom) in ontology.axioms() {
        match axiom {
            Axiom::InverseObjectProperties(left, right)
                if left.name().is_some_and(|role| unsafe_roles.contains(&role))
                    || right
                        .name()
                        .is_some_and(|role| unsafe_roles.contains(&role)) =>
            {
                inverse_axioms.insert(id);
                if let (Some(left), Some(right)) = (left.name(), right.name()) {
                    inverse_pairs.push((id, left, right));
                }
            }
            Axiom::TransitiveObjectProperty(role)
                if role.name().is_some_and(|role| unsafe_roles.contains(&role)) =>
            {
                complex_axioms.insert(id);
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), target)
                if target
                    .name()
                    .is_some_and(|role| unsafe_roles.contains(&role))
                    || chain.iter().any(|role| {
                        role.name().is_some_and(|role| unsafe_roles.contains(&role))
                    }) =>
            {
                complex_axioms.insert(id);
            }
            _ => {}
        }
    }
    let extractor = IndexedLocalityExtractor::new(ontology);
    let concepts: Vec<ConceptName> = (0..ontology.interner().concept_count())
        .map(|raw| ConceptName::from_raw(raw as u32))
        .collect();
    let tainted: Vec<(ConceptName, Module)> = concepts
        .par_iter()
        .filter_map(|&concept| {
            let module = extractor.extract(ontology, concept);
            (!module.axioms.is_disjoint(&inverse_axioms)
                && !module.axioms.is_disjoint(&complex_axioms))
            .then_some((concept, module))
        })
        .collect();
    let union_axioms: BTreeSet<AxiomId> = tainted
        .iter()
        .flat_map(|(_, module)| module.axioms.iter().copied())
        .collect();
    let dependencies: BTreeSet<AxiomId> = inverse_axioms.union(&complex_axioms).copied().collect();
    let mut groups: BTreeMap<Vec<AxiomId>, (usize, BTreeSet<AxiomId>)> = BTreeMap::new();
    for (_, module) in &tainted {
        let key: Vec<AxiomId> = module.axioms.intersection(&dependencies).copied().collect();
        let (count, axioms) = groups.entry(key).or_default();
        *count += 1;
        axioms.extend(module.axioms.iter().copied());
    }
    let largest_group_concepts = groups
        .values()
        .map(|(concepts, _)| *concepts)
        .max()
        .unwrap_or(0);
    let largest_group_union_axioms = groups
        .values()
        .map(|(_, axioms)| axioms.len())
        .max()
        .unwrap_or(0);
    let pair_slices = inverse_pairs
        .into_iter()
        .map(|(inverse_id, left, right)| {
            let pair_complex: BTreeSet<AxiomId> = ontology
                .axioms()
                .filter_map(|(id, axiom)| {
                    let relevant = match axiom {
                        Axiom::TransitiveObjectProperty(role) => role
                            .name()
                            .is_some_and(|role| role == left || role == right),
                        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), target) => {
                            target
                                .name()
                                .is_some_and(|role| role == left || role == right)
                                || chain.iter().any(|role| {
                                    role.name()
                                        .is_some_and(|role| role == left || role == right)
                                })
                        }
                        _ => false,
                    };
                    relevant.then_some(id)
                })
                .collect();
            let pair_modules: Vec<&Module> = tainted
                .iter()
                .filter_map(|(_, module)| {
                    (module.axioms.contains(&inverse_id)
                        && !module.axioms.is_disjoint(&pair_complex))
                    .then_some(module)
                })
                .collect();
            let pair_union: BTreeSet<AxiomId> = pair_modules
                .iter()
                .flat_map(|module| module.axioms.iter().copied())
                .collect();
            let pair_dependencies: BTreeSet<AxiomId> = pair_complex
                .iter()
                .copied()
                .chain(std::iter::once(inverse_id))
                .collect();
            let mut pair_groups: BTreeMap<Vec<AxiomId>, (usize, BTreeSet<AxiomId>)> =
                BTreeMap::new();
            for module in &pair_modules {
                let key: Vec<AxiomId> = module
                    .axioms
                    .intersection(&pair_dependencies)
                    .copied()
                    .collect();
                let (count, axioms) = pair_groups.entry(key).or_default();
                *count += 1;
                axioms.extend(module.axioms.iter().copied());
            }
            let mut group_concept_sizes: Vec<usize> =
                pair_groups.values().map(|(count, _)| *count).collect();
            group_concept_sizes.sort_unstable();
            let mut group_union_axiom_sizes: Vec<usize> = pair_groups
                .values()
                .map(|(_, axioms)| axioms.len())
                .collect();
            group_union_axiom_sizes.sort_unstable();
            IndexedInversePairSlice {
                left: ontology
                    .interner()
                    .resolve_role(left)
                    .unwrap_or("?")
                    .to_owned(),
                right: ontology
                    .interner()
                    .resolve_role(right)
                    .unwrap_or("?")
                    .to_owned(),
                concepts: pair_modules.len(),
                union_axioms: pair_union.len(),
                dependency_groups: pair_groups.len(),
                group_concept_sizes,
                group_union_axiom_sizes,
            }
        })
        .collect();
    let mut examples: Vec<ConceptName> = tainted.iter().map(|(concept, _)| *concept).collect();
    examples.sort_unstable();
    let example_concepts = examples
        .into_iter()
        .take(32)
        .filter_map(|concept| {
            ontology
                .interner()
                .resolve_concept(concept)
                .map(str::to_owned)
        })
        .collect();
    IndexedInverseContextReport {
        unsafe_roles: unsafe_roles.len(),
        inverse_axioms: inverse_axioms.len(),
        complex_role_axioms: complex_axioms.len(),
        tainted_concepts: tainted.len(),
        union_axioms: union_axioms.len(),
        dependency_groups: groups.len(),
        largest_group_concepts,
        largest_group_union_axioms,
        pair_slices,
        example_concepts,
    }
}

/// Materialize exact inverse-context dependency groups below explicit size
/// caps. Diagnostic callers can externally classify these source-local slices
/// before any group is admitted for row replacement.
#[must_use]
pub fn indexed_inverse_context_small_groups(
    ontology: &Ontology,
    concept_cap: usize,
    axiom_cap: usize,
) -> Vec<(Vec<String>, Ontology)> {
    let unsafe_roles = horn_completion_unsafe_roles(ontology);
    let mut pairs: Vec<(AxiomId, RoleName, RoleName, BTreeSet<AxiomId>)> = Vec::new();
    for (inverse_id, axiom) in ontology.axioms() {
        let Axiom::InverseObjectProperties(left, right) = axiom else {
            continue;
        };
        let (Some(left), Some(right)) = (left.name(), right.name()) else {
            continue;
        };
        if !unsafe_roles.contains(&left) && !unsafe_roles.contains(&right) {
            continue;
        }
        let complex: BTreeSet<AxiomId> = ontology
            .axioms()
            .filter_map(|(id, axiom)| {
                let relevant = match axiom {
                    Axiom::TransitiveObjectProperty(role) => role
                        .name()
                        .is_some_and(|role| role == left || role == right),
                    Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), target) => {
                        target
                            .name()
                            .is_some_and(|role| role == left || role == right)
                            || chain.iter().any(|role| {
                                role.name()
                                    .is_some_and(|role| role == left || role == right)
                            })
                    }
                    _ => false,
                };
                relevant.then_some(id)
            })
            .collect();
        if !complex.is_empty() {
            pairs.push((inverse_id, left, right, complex));
        }
    }
    let extractor = IndexedLocalityExtractor::new(ontology);
    let concepts: Vec<ConceptName> = (0..ontology.interner().concept_count())
        .map(|raw| ConceptName::from_raw(raw as u32))
        .collect();
    let modules: Vec<(ConceptName, Module)> = concepts
        .par_iter()
        .map(|&concept| (concept, extractor.extract(ontology, concept)))
        .collect();
    type DependencyKey = (usize, Vec<AxiomId>);
    type DependencyGroup = (Vec<ConceptName>, BTreeSet<AxiomId>);
    let mut groups: BTreeMap<DependencyKey, DependencyGroup> = BTreeMap::new();
    for (concept, module) in modules {
        for (pair_index, (inverse_id, _, _, complex)) in pairs.iter().enumerate() {
            if !module.axioms.contains(inverse_id) || module.axioms.is_disjoint(complex) {
                continue;
            }
            let dependencies: BTreeSet<AxiomId> = complex
                .iter()
                .copied()
                .chain(std::iter::once(*inverse_id))
                .collect();
            let key: Vec<AxiomId> = module.axioms.intersection(&dependencies).copied().collect();
            let (group_concepts, group_axioms) = groups.entry((pair_index, key)).or_default();
            group_concepts.push(concept);
            group_axioms.extend(module.axioms.iter().copied());
        }
    }
    let mut selected: Vec<_> = groups
        .into_values()
        .filter(|(concepts, axioms)| {
            !concepts.is_empty() && concepts.len() <= concept_cap && axioms.len() <= axiom_cap
        })
        .collect();
    selected.sort_by_key(|(concepts, axioms)| (concepts.len(), axioms.len()));
    selected
        .into_iter()
        .map(|(mut concepts, axioms)| {
            concepts.sort_unstable();
            let names = concepts
                .into_iter()
                .filter_map(|concept| {
                    ontology
                        .interner()
                        .resolve_concept(concept)
                        .map(str::to_owned)
                })
                .collect();
            let group = reinterned_module(
                ontology,
                &Module {
                    axioms,
                    signature: Signature::new(),
                },
            );
            (names, group)
        })
        .collect()
}

fn projected_named_union_residue(
    ontology: &Ontology,
    total_residue: &BTreeSet<AxiomId>,
) -> BTreeSet<AxiomId> {
    ontology
        .axioms()
        .filter_map(|(id, axiom)| {
            if !total_residue.contains(&id) {
                return None;
            }
            matches!(
                axiom,
                Axiom::EquivalentClasses(parts)
                    if parts.len() == 2
                        && matches!(
                            (&parts[0], &parts[1]),
                            (Concept::Named(_), Concept::Or(branches))
                                | (Concept::Or(branches), Concept::Named(_))
                                if !branches.is_empty()
                                    && branches.iter().all(|branch| matches!(branch, Concept::Named(_)))
                        )
            )
            .then_some(id)
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq)]
pub struct IndexedResidueGroupProbe {
    pub dependency_axioms: Vec<String>,
    pub concepts: usize,
    pub axioms: usize,
    pub module_concepts: usize,
    pub sound_projection_certified: bool,
    pub overlapping_object_generators: usize,
    pub unsupported_generator_axioms: usize,
    pub capacity_unsafe_object_upper_axioms: usize,
    pub max_object_generator_demand: u32,
    pub max_definitely_counted_object_generator_demand: u32,
    pub elapsed_seconds: f64,
    pub status: String,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IndexedResidueRowCertificateReport {
    pub total_residue_axioms: usize,
    pub projected_named_union_axioms: usize,
    pub hard_residue_axioms: usize,
    pub candidate_rows: usize,
    pub tainted_rows: usize,
    pub sound_projection_certified_rows: usize,
    pub horn_completion_safe_rows: usize,
    pub fully_certified_rows: usize,
    pub uncertified_rows: usize,
    pub unique_module_fingerprints: usize,
    pub maximum_module_axioms: usize,
    pub example_uncertified_rows: Vec<String>,
}

/// Diagnose row-local completeness for hard residue without running the exact
/// tableau. Bottom locality preserves every named subsumer of the seed row;
/// after re-interning that module, the row is complete when both the collective
/// residue projection certificate and the contextual Horn completion gate
/// succeed. Named finite unions are excluded from `hard_residue` because the
/// projection already closes their semantic cases separately.
#[must_use]
pub fn indexed_residue_row_certificate_report(
    ontology: &Ontology,
) -> IndexedResidueRowCertificateReport {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let total_residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(_, axiom)| !axiom_in_fragment(axiom, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    let projected_named_unions = projected_named_union_residue(ontology, &total_residue);
    let hard_residue: BTreeSet<AxiomId> = total_residue
        .difference(&projected_named_unions)
        .copied()
        .collect();
    let mut report = IndexedResidueRowCertificateReport {
        total_residue_axioms: total_residue.len(),
        projected_named_union_axioms: projected_named_unions.len(),
        hard_residue_axioms: hard_residue.len(),
        ..IndexedResidueRowCertificateReport::default()
    };
    if hard_residue.is_empty() {
        return report;
    }

    let candidates =
        residue_taint_candidates(ontology, &hard_residue, ontology.interner().concept_count());
    report.candidate_rows = candidates.len();
    let extractor = IndexedLocalityExtractor::new(ontology);
    #[derive(Clone)]
    struct RowResult {
        row: ConceptName,
        module_axioms: BTreeSet<AxiomId>,
        sound_projection_certified: bool,
        horn_completion_safe: bool,
    }
    let rows: Vec<RowResult> = candidates
        .par_iter()
        .filter_map(|&row| {
            let module = extractor.extract(ontology, row);
            if module.axioms.is_disjoint(&hard_residue) {
                return None;
            }
            let reinterned = reinterned_module(ontology, &module);
            Some(RowResult {
                row,
                module_axioms: module.axioms,
                sound_projection_certified: sound_projection_certificate_report(&reinterned)
                    .certified,
                horn_completion_safe: horn_completion_safe(&reinterned),
            })
        })
        .collect();
    report.tainted_rows = rows.len();
    report.sound_projection_certified_rows = rows
        .iter()
        .filter(|row| row.sound_projection_certified)
        .count();
    report.horn_completion_safe_rows = rows.iter().filter(|row| row.horn_completion_safe).count();
    report.fully_certified_rows = rows
        .iter()
        .filter(|row| row.sound_projection_certified && row.horn_completion_safe)
        .count();
    report.uncertified_rows = report.tainted_rows - report.fully_certified_rows;
    report.unique_module_fingerprints = rows
        .iter()
        .map(|row| {
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            row.module_axioms.hash(&mut hasher);
            (row.module_axioms.len(), hasher.finish())
        })
        .collect::<BTreeSet<_>>()
        .len();
    report.maximum_module_axioms = rows
        .iter()
        .map(|row| row.module_axioms.len())
        .max()
        .unwrap_or(0);
    report.example_uncertified_rows = rows
        .iter()
        .filter(|row| !(row.sound_projection_certified && row.horn_completion_safe))
        .take(32)
        .filter_map(|row| {
            ontology
                .interner()
                .resolve_concept(row.row)
                .map(str::to_owned)
        })
        .collect();
    report
}

/// Time each exact hard-residue dependency group under an independent
/// cooperative deadline. Diagnostic only: no group result is published into a
/// source taxonomy, and one slow group cannot consume every later group.
#[must_use]
pub fn indexed_residue_group_probe(
    ontology: &Ontology,
    deadline_seconds: f64,
) -> Vec<IndexedResidueGroupProbe> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let total_residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(_, axiom)| !axiom_in_fragment(axiom, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    let projected_unions = projected_named_union_residue(ontology, &total_residue);
    let hard_residue: BTreeSet<AxiomId> = total_residue
        .difference(&projected_unions)
        .copied()
        .collect();
    if hard_residue.is_empty() {
        return Vec::new();
    }
    let candidates =
        residue_taint_candidates(ontology, &hard_residue, ontology.interner().concept_count());
    let extractor = IndexedLocalityExtractor::new(ontology);
    let tainted: Vec<(ConceptName, Module)> = candidates
        .par_iter()
        .filter_map(|&concept| {
            let module = extractor.extract(ontology, concept);
            (!module.axioms.is_disjoint(&hard_residue)).then_some((concept, module))
        })
        .collect();
    let mut groups: BTreeMap<Vec<AxiomId>, Vec<(ConceptName, Module)>> = BTreeMap::new();
    for (concept, module) in tainted {
        let dependency: Vec<AxiomId> = module.axioms.intersection(&hard_residue).copied().collect();
        groups
            .entry(dependency)
            .or_default()
            .push((concept, module));
    }
    let timeout = std::time::Duration::from_secs_f64(deadline_seconds.max(0.001));
    groups
        .into_iter()
        .map(|(dependency, group)| {
            let group_axioms: BTreeSet<AxiomId> = group
                .iter()
                .flat_map(|(_, module)| module.axioms.iter().copied())
                .collect();
            let module = Module {
                axioms: group_axioms,
                signature: Signature::new(),
            };
            let reinterned = reinterned_module(ontology, &module);
            let projection = sound_projection_certificate_report(&reinterned);
            let token = crate::cancel::CancellationToken::with_deadline(
                std::time::Instant::now() + timeout,
            );
            let started = std::time::Instant::now();
            let status =
                match classify_with_algo_and_cancel(&reinterned, ClassifyAlgo::Matrix, &token) {
                    Ok(_) => "complete".to_owned(),
                    Err(crate::reasoner::ReasonerError::Cancelled) => "deadline".to_owned(),
                    Err(_) if token.is_cancelled() => "deadline".to_owned(),
                    Err(error) => format!("error:{error}"),
                };
            IndexedResidueGroupProbe {
                dependency_axioms: dependency
                    .iter()
                    .filter_map(|id| {
                        ontology
                            .axiom(*id)
                            .map(|axiom| format!("{}: {axiom:?}", id.as_u32()))
                    })
                    .collect(),
                concepts: group.len(),
                axioms: module.axioms.len(),
                module_concepts: reinterned.interner().concept_count(),
                sound_projection_certified: projection.certified,
                overlapping_object_generators: projection
                    .cardinalities
                    .overlapping_object_generators,
                unsupported_generator_axioms: projection.cardinalities.unsupported_generator_axioms,
                capacity_unsafe_object_upper_axioms: projection
                    .cardinalities
                    .capacity_unsafe_object_upper_axioms,
                max_object_generator_demand: projection.cardinalities.max_object_generator_demand,
                max_definitely_counted_object_generator_demand: projection
                    .cardinalities
                    .max_definitely_counted_object_generator_demand,
                elapsed_seconds: started.elapsed().as_secs_f64(),
                status,
            }
        })
        .collect()
}

/// Candidate tainted concepts — a SOUND over-approximation of
/// `{ c : ⊥-module({c}) ∩ residue ≠ ∅ }`, computed in O(axioms·|sig|) (cheap
/// pre-filter; the caller confirms each candidate by its actual ⊥-module).
///
/// Build a union-find over all symbols where every symbol co-occurring in an
/// axiom is unioned; a concept is a candidate iff it lands in a component
/// containing a residue-axiom symbol. Sound (never under-marks): ⊥-module
/// extraction only pulls a *subset* of co-occurring axioms (locality is stricter
/// than co-occurrence), so any axiom in `⊥-module({c})` is reachable from `c`
/// through a chain of symbol-sharing axioms — i.e. `c` is in the residue
/// component. Concepts in no residue component are *provably* untainted (shif's
/// row is complete; no extraction needed).
///
/// IMPORTANT: this is over-approximate and, on a dense ontology, may return the
/// whole graph (it's one co-occurrence component). The caller must therefore
/// confirm taint per-concept via the actual (directed, much smaller) ⊥-module —
/// NOT by lumping all candidates into one cluster-union module (that re-inflates
/// to the whole ontology and wrongly trips the cap).
fn residue_taint_candidates(
    ontology: &Ontology,
    residue: &BTreeSet<AxiomId>,
    n: usize,
) -> Vec<ConceptName> {
    let mut index: FxMap<Sym, usize> = FxMap::default();
    let mut parent: Vec<usize> = Vec::new();
    let intern = |sym: Sym, index: &mut FxMap<Sym, usize>, parent: &mut Vec<usize>| -> usize {
        if let Some(&i) = index.get(&sym) {
            i
        } else {
            let i = parent.len();
            index.insert(sym, i);
            parent.push(i);
            i
        }
    };
    for (_, ax) in ontology.axioms() {
        let syms = axiom_syms(ax);
        let mut prev: Option<usize> = None;
        for sym in syms {
            let id = intern(sym, &mut index, &mut parent);
            if let Some(p) = prev {
                uf_union(&mut parent, p, id);
            }
            prev = Some(id);
        }
    }
    // Component roots that contain a residue-axiom symbol.
    let mut residue_roots: FxSet<usize> = FxSet::default();
    for (id, ax) in ontology.axioms() {
        if !residue.contains(&id) {
            continue;
        }
        for sym in axiom_syms(ax) {
            if let Some(&i) = index.get(&sym) {
                let r = uf_find(&mut parent, i);
                residue_roots.insert(r);
            }
        }
    }
    if residue_roots.is_empty() {
        return Vec::new();
    }
    // FLAT candidate list: concepts in a residue-touching co-occurrence
    // component. This is a SOUND over-approximation of the truly-tainted set
    // (co-occurrence connectivity ⊇ ⊥-module membership). It is deliberately
    // NOT grouped into one cluster-union module: on a dense ontology the whole
    // graph is one component, so a cluster-union ⊥-module would span everything
    // and the cap would wrongly decline. Instead the caller extracts each
    // candidate's OWN (tiny) ⊥-module and keeps only the genuinely
    // residue-touching ones (`classify_coupled_opt_capped`).
    let mut candidates: Vec<ConceptName> = Vec::new();
    for ci in 0..n {
        if let Some(&i) = index.get(&Sym::C(ci as u32))
            && residue_roots.contains(&uf_find(&mut parent, i))
        {
            candidates.push(ConceptName::from_raw(ci as u32));
        }
    }
    candidates
}

/// Diagnostic: the per-concept ⊥-module axiom count of every TRULY-tainted
/// concept (one whose own ⊥-module contains a residue axiom). Small counts ⇒
/// the coupling fast-path applies; a count over the cap ⇒ that concept's residue
/// is on a hub and the coupling declines for it. Empty ⇒ no residue, nothing is
/// tainted (pure shif), or the candidate safety cap was exceeded; callers that
/// need to distinguish those cases should use [`coupling_admission_report`].
/// This is the *directed* taint — it does NOT lump a dense co-occurrence
/// component into one giant module.
#[must_use]
pub fn residue_taint_report(ontology: &Ontology) -> Vec<usize> {
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(_, ax)| !axiom_in_fragment(ax, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    if residue.is_empty() {
        return Vec::new();
    }
    let n = ontology.interner().concept_count();
    let candidates = residue_taint_candidates(ontology, &residue, n);
    if candidates.len() > candidate_concept_cap() {
        return Vec::new();
    }
    candidates
        .par_iter()
        .filter_map(|&c| {
            let m = extract_module(ontology, Signature::new().with_concept(c));
            (!m.axioms.is_disjoint(&residue)).then_some(m.axioms.len())
        })
        .collect()
}

/// Exact read-only explanation of the partial-SHIF coupling admission gate.
/// This performs the same directed module extraction as the dispatcher but
/// never runs either classifier and never changes the selected policy.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CouplingAdmissionReport {
    pub total_axioms: usize,
    pub residue_axioms: usize,
    pub candidate_concepts: usize,
    pub candidate_concept_cap: usize,
    pub candidate_cap_exceeded: bool,
    pub directed_candidate_concepts: usize,
    pub directed_candidate_cap_exceeded: bool,
    pub residue_seed_module_axioms: usize,
    pub taxonomy_inert_residue: TaxonomyInertResidueReport,
    pub sound_projection_certified: bool,
    pub tainted_concepts: usize,
    pub union_axioms: usize,
    pub missing_residue_axioms: usize,
    pub module_axiom_cap: usize,
    pub builtins_present: bool,
    pub builtins_blocking: bool,
    pub global_residue: bool,
    pub admitted: bool,
}

pub fn coupling_admission_report(
    ontology: &Ontology,
) -> Result<CouplingAdmissionReport, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    let total_axioms = ontology.axioms().count();
    let module_axiom_cap = module_axiom_cap(total_axioms);
    let candidate_concept_cap = candidate_concept_cap();
    let builtins_present = crate::builtins::present(ontology);
    let builtins_blocking = crate::builtins::blocks_horn_shif(ontology);
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(_, ax)| !axiom_in_fragment(ax, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    let global_residue = ontology
        .axioms()
        .filter(|(id, _)| residue.contains(id))
        .any(|(_, ax)| axiom_mentions_top_concept(ax));
    let has_universal_residue = ontology.axioms().any(|(id, axiom)| {
        residue.contains(&id)
            && matches!(
                axiom,
                Axiom::SubClassOf(_, Concept::Forall(_, _))
                    | Axiom::ClassAssertion(Concept::Forall(_, _), _)
            )
    });
    let taxonomy_inert_residue = taxonomy_inert_residue_report(ontology);
    let sound_projection_certified = if residue.is_empty() {
        false
    } else {
        sound_projection_certificate_report(ontology).certified
    };
    let mut report = CouplingAdmissionReport {
        total_axioms,
        residue_axioms: residue.len(),
        module_axiom_cap,
        candidate_concept_cap,
        taxonomy_inert_residue,
        sound_projection_certified,
        builtins_present,
        builtins_blocking,
        global_residue,
        ..CouplingAdmissionReport::default()
    };
    if builtins_blocking || residue.is_empty() {
        report.admitted = !builtins_blocking && !global_residue && residue.is_empty();
        return Ok(report);
    }
    if report.sound_projection_certified {
        report.admitted = true;
        return Ok(report);
    }

    let mut residue_signature = Signature::new();
    for (id, axiom) in ontology.axioms() {
        if residue.contains(&id) {
            residue_signature.extend_with_axiom(axiom);
        }
    }
    report.residue_seed_module_axioms = extract_module(ontology, residue_signature).axioms.len();

    let n = ontology.interner().concept_count();
    let candidates = residue_taint_candidates(ontology, &residue, n);
    report.candidate_concepts = candidates.len();
    report.candidate_cap_exceeded = candidates.len() > candidate_concept_cap;
    let directed_candidates = directed_residue_taint_candidates(ontology, &residue, n);
    report.directed_candidate_concepts = directed_candidates.len();
    report.directed_candidate_cap_exceeded = directed_candidates.len() > candidate_concept_cap;
    if report.directed_candidate_cap_exceeded {
        return Ok(report);
    }
    let extractor = IndexedLocalityExtractor::new(ontology);
    let tainted: Vec<Module> = directed_candidates
        .par_iter()
        .filter_map(|&c| {
            let module = extractor.extract(ontology, c);
            (!module.axioms.is_disjoint(&residue)).then_some(module)
        })
        .collect();
    report.tainted_concepts = tainted.len();
    let union_axioms: BTreeSet<AxiomId> = tainted
        .iter()
        .flat_map(|module| module.axioms.iter().copied())
        .collect();
    report.union_axioms = union_axioms.len();
    report.missing_residue_axioms = residue.difference(&union_axioms).count();
    report.admitted = !global_residue
        && (!has_universal_residue || report.taxonomy_inert_residue.certified)
        && report.missing_residue_axioms == 0
        && report.union_axioms <= report.module_axiom_cap;
    Ok(report)
}

/// Stage 4 — sound-first residue coupling for ontologies PARTIALLY in the
/// Horn-SHIF fragment (`0 < in_frag < total`).
///
/// shif's forward saturation is sound everywhere and **complete** for any
/// concept whose ⊥-module contains no residue (non-Horn-SHIF) axiom. For the
/// remaining "tainted" concepts — those whose ⊥-module pulls in a residue axiom
/// — the complete subsumer set is recomputed with the **matrix** tableau on
/// that (small) module: the ⊥-module of `{c}` preserves *all* of `c`'s
/// subsumers AND `c`'s (un)satisfiability (`Sig(c⊑D) ⊆ {c,D}` and `Sig(c⊑⊥) =
/// {c}` are covered by ⊥-locality), so matrix-on-module is sound + complete for
/// `c` — including residue-induced global inconsistency (which forces `c`'s
/// module to contain the offending residue axioms, hence taints `c`).
///
/// The result overwrites only the tainted rows of shif's closed S-map and
/// reduces once via [`crate::el::build_hierarchy_from_s_map`]. Sound + complete
/// by construction; the matrix runs only on residue-touching modules.
///
/// Eager wrapper used by direct callers (tests, benches): always returns a
/// sound + complete hierarchy. When the coupling DECLINES (a residue cluster's
/// union ⊥-module exceeds the size cap — i.e. residue is not localized), this
/// falls back to a full matrix classification.
pub fn classify_coupled(
    ontology: &Ontology,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    match classify_coupled_validated_opt(ontology) {
        Some(hierarchy) => Ok(hierarchy),
        None => classify_with_algo(ontology, ClassifyAlgo::Matrix),
    }
}

/// Cap on the UNION of the truly-tainted concepts' ⊥-modules — i.e. how much of
/// the ontology the residue's actual cone spans.
///
/// Above this, the matrix on the union is no cheaper than the full tableau and
/// risks far worse: residue affecting a *hub* (and so a large descendant cone)
/// gives a union module spanning most of the ontology, and running the
/// (nondeterministic) tableau on it can blow memory sky-high (a disjunction on a
/// GALEN hub → tens of GB). So when the union exceeds this, the coupling
/// DECLINES and the caller uses the standard classifier — guaranteeing the
/// coupling is never worse than today's "partial-SHIF → tableau" path. The `256`
/// floor keeps the coupling unconditionally on for small ontologies (the whole
/// conformance corpus), where a module-sized tableau is trivially cheap.
fn module_axiom_cap(total_axioms: usize) -> usize {
    256.max(total_axioms / 4)
}

/// Upper bound on directed per-concept module extractions during coupling
/// admission. A dense co-occurrence component can contain every named class;
/// declining before that O(candidates * axioms) scan keeps the optional fast
/// path from making the standard tableau fallback materially slower.
fn candidate_concept_cap() -> usize {
    4_096
}

/// Small complex TBoxes can be classified exactly one named row at a time
/// without forcing the full source through the matrix classifier. Bottom
/// locality preserves every named subsumer and unsatisfiability result for the
/// seed row; grouping identical modules amortizes the exact tableau work.
const EXACT_LOCAL_ROW_CONCEPT_CAP: usize = 512;
const EXACT_LOCAL_ROW_FINGERPRINT_CAP: usize = 512;
const EXACT_LOCAL_ROW_AXIOM_CAP: usize = 1_024;
const CHECKED_PROJECTION_MIN_AXIOMS: usize = 512;
const CHECKED_PROJECTION_MAX_AXIOMS: usize = 2_048;
const CHECKED_PROJECTION_MIN_CONCEPTS: usize = 64;
const CHECKED_PROJECTION_MAX_CONCEPTS: usize = 512;
const CHECKED_PROJECTION_MAX_SOLVES: usize = 2_048;
const CHECKED_PROJECTION_MAX_QUERY_MISSES_PER_ROOT: usize = 8;
const CHECKED_PROJECTION_TOTAL_TIME: std::time::Duration = std::time::Duration::from_secs(3);

/// Promote a sound projection only after checked whole-source models witness
/// every absent named subsumption. One witness for `A` commonly excludes most
/// unrelated named classes at once; additional `A ⋢ B` solves are requested
/// only for classes true in the earlier witness. Every returned interpretation
/// is independently validated against the exact source ontology, so a solver
/// miss merely declines this optional certificate.
pub(crate) fn classify_checked_projection_opt_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    let axiom_count = ontology.axioms().count();
    let concept_count = ontology.interner().concept_count();
    if !(CHECKED_PROJECTION_MIN_AXIOMS..=CHECKED_PROJECTION_MAX_AXIOMS).contains(&axiom_count)
        || !(CHECKED_PROJECTION_MIN_CONCEPTS..=CHECKED_PROJECTION_MAX_CONCEPTS)
            .contains(&concept_count)
    {
        return Ok(None);
    }
    check_cancel(cancel)?;

    let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
    refine_projected_union_cases(&mut projection, ontology, cancel)?;
    let hierarchy = crate::el::classify_validated_with_resumed_contextual_probe_and_cancel(
        &projection,
        &[],
        &[],
        cancel,
    )?;

    // Reconstruct the closed named rows from the reduced hierarchy.
    let mut adjacency = vec![FxSet::<ConceptName>::default(); concept_count];
    for (raw, row) in adjacency.iter_mut().enumerate() {
        row.insert(ConceptName::from_raw(raw as u32));
    }
    for &(sub, sup) in &hierarchy.direct_subsumptions {
        adjacency[sub.as_u32() as usize].insert(sup);
    }
    for class in &hierarchy.equivalence_classes {
        for &left in class {
            adjacency[left.as_u32() as usize].extend(class.iter().copied());
        }
    }
    let mut closed = vec![FxSet::<ConceptName>::default(); concept_count];
    for raw in 0..concept_count {
        check_cancel(cancel)?;
        let mut pending: Vec<ConceptName> = adjacency[raw].iter().copied().collect();
        while let Some(current) = pending.pop() {
            if !closed[raw].insert(current) {
                continue;
            }
            pending.extend(adjacency[current.as_u32() as usize].iter().copied());
        }
    }

    let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
        Ok(session) => session
            .with_finite_models(true)
            .with_conditioned_models(true)
            .with_countermodel_reuse(true)
            .with_positive_implications(true)
            .with_countermodel_capacity(128),
        Err(_) => return Ok(None),
    };
    let started = std::time::Instant::now();
    // Moderate disjunctive sources can require several carrier sizes before a
    // named witness exists. The ordinary interactive allowance is deliberately
    // short; this exact classification certificate gets a bounded per-query SAT
    // slice capped by an overall wall-clock budget so hard sources decline
    // promptly to the tableau instead of burning seconds in repeated timeouts.
    let total_budget = if cfg!(not(debug_assertions)) && axiom_count <= 1_024 {
        std::time::Duration::from_millis(40)
    } else {
        CHECKED_PROJECTION_TOTAL_TIME
    };
    let per_query_time = if cfg!(not(debug_assertions)) && axiom_count <= 1_024 {
        std::time::Duration::from_millis(20)
    } else {
        std::time::Duration::from_secs(2)
    };
    let limits = crate::finite_model::CandidateLimits {
        operations: 500_000_000,
        rust_bytes: 2 * 1024 * 1024 * 1024,
        propagations: 500_000_000,
        time: per_query_time,
        ..crate::finite_model::CandidateLimits::default()
    };
    let query_model = |query: crate::finite_model::ModelQuery<'_>| {
        let remaining_time = total_budget.saturating_sub(started.elapsed());
        if remaining_time.is_zero() {
            return Err(crate::finite_model::CandidateMiss::Budget);
        }
        let query_limits = crate::finite_model::CandidateLimits {
            time: remaining_time.min(limits.time),
            ..limits
        };
        session.prepare_query_countermodel(query, &query_limits, cancel)
    };

    // A model of `⊤` separately proves full-source consistency. This also
    // covers the degenerate case in which every public class is projected
    // unsatisfiable and no per-row witness would otherwise be requested.
    let top = Concept::Top;
    match query_model(crate::finite_model::ModelQuery::Satisfiable(&top)) {
        Ok(_) => {}
        Err(crate::finite_model::CandidateMiss::Cancelled) => {
            return Err(crate::cancel::Cancelled);
        }
        Err(miss) => {
            tracing::debug!(
                target: "sroiq::shif",
                ?miss,
                "checked projection could not certify source consistency"
            );
            return Ok(None);
        }
    }

    let public: Vec<ConceptName> = hierarchy.concepts.clone();
    let mut solves = 1usize;
    for &root in &public {
        check_cancel(cancel)?;
        if hierarchy.unsatisfiable.contains(&root) {
            continue;
        }
        let mut remaining: FxSet<ConceptName> = public
            .iter()
            .copied()
            .filter(|candidate| !closed[root.as_u32() as usize].contains(candidate))
            .collect();
        if remaining.is_empty() {
            let root_concept = Concept::named(root);
            match query_model(crate::finite_model::ModelQuery::Satisfiable(&root_concept)) {
                Ok(_) => {
                    solves += 1;
                    continue;
                }
                Err(crate::finite_model::CandidateMiss::Cancelled) => {
                    return Err(crate::cancel::Cancelled);
                }
                Err(miss) => {
                    tracing::debug!(
                        target: "sroiq::shif",
                        root = root.as_u32(),
                        ?miss,
                        "checked projection could not certify named satisfiability"
                    );
                    return Ok(None);
                }
            }
        }

        let root_concept = Concept::named(root);
        // Reuse every already checked source model before requesting another
        // solve. A model object in `root` simultaneously proves root
        // satisfiability and discharges every candidate absent at that object.
        for model in session.cached_countermodels() {
            let Some(object) =
                (0..model.object_count()).find(|&object| model.class_member(root, object))
            else {
                continue;
            };
            remaining.retain(|candidate| model.class_member(*candidate, object));
            if remaining.is_empty() {
                break;
            }
        }

        let mut missed = FxSet::<ConceptName>::default();
        while let Some(&candidate) = remaining
            .iter()
            .find(|&&candidate| !missed.contains(&candidate))
        {
            check_cancel(cancel)?;
            if solves >= CHECKED_PROJECTION_MAX_SOLVES {
                tracing::debug!(
                    target: "sroiq::shif",
                    checked_model_solves = solves,
                    root = root.as_u32(),
                    candidate = candidate.as_u32(),
                    "checked projection solve cap reached"
                );
                return Ok(None);
            }
            solves += 1;
            let candidate_concept = Concept::named(candidate);
            let witness = match query_model(crate::finite_model::ModelQuery::NotSubsumed(
                &root_concept,
                &candidate_concept,
            )) {
                Ok(witness) => witness,
                Err(crate::finite_model::CandidateMiss::Cancelled) => {
                    return Err(crate::cancel::Cancelled);
                }
                Err(miss) => {
                    tracing::debug!(
                        target: "sroiq::shif",
                        root = root.as_u32(),
                        candidate = candidate.as_u32(),
                        checked_model_solves = solves,
                        ?miss,
                        "checked projection query miss; trying another non-edge"
                    );
                    missed.insert(candidate);
                    if matches!(miss, crate::finite_model::CandidateMiss::Budget)
                        || started.elapsed() >= total_budget
                        || missed.len() == CHECKED_PROJECTION_MAX_QUERY_MISSES_PER_ROOT
                    {
                        tracing::debug!(
                            target: "sroiq::shif",
                            root = root.as_u32(),
                            checked_model_solves = solves,
                            query_misses = missed.len(),
                            "checked projection miss or wall-clock cap reached"
                        );
                        return Ok(None);
                    }
                    continue;
                }
            };
            remaining.retain(|other| witness.model().class_member(*other, witness.object()));
            missed.retain(|other| remaining.contains(other));
            // The requested denial must be discharged by the checked model.
            // Retaining it would indicate a broken witness/model contract.
            if remaining.contains(&candidate) {
                return Ok(None);
            }
        }
        if !remaining.is_empty() {
            tracing::debug!(
                target: "sroiq::shif",
                root = root.as_u32(),
                checked_model_solves = solves,
                unresolved_non_edges = remaining.len(),
                "checked projection exhausted distinct countermodel queries"
            );
            return Ok(None);
        }
    }

    tracing::debug!(
        target: "sroiq::shif",
        source_axioms = axiom_count,
        public_concepts = public.len(),
        checked_model_solves = solves,
        "checked whole-source models certified every projection non-edge"
    );
    Ok(Some(hierarchy))
}

fn classify_exact_local_rows_opt_with_cancel(
    ontology: &Ontology,
    module_cap: usize,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    let public_count = ontology.interner().concept_count();
    if public_count == 0 || public_count > EXACT_LOCAL_ROW_CONCEPT_CAP {
        return Ok(None);
    }
    check_cancel(cancel)?;

    let extractor = IndexedLocalityExtractor::new(ontology);
    let modules: Vec<(ConceptName, Module)> = (0..public_count)
        .into_par_iter()
        .map(
            |raw| -> Result<(ConceptName, Module), crate::cancel::Cancelled> {
                check_cancel(cancel)?;
                let concept = ConceptName::from_raw(raw as u32);
                let module = extractor.extract(ontology, concept);
                check_cancel(cancel)?;
                Ok((concept, module))
            },
        )
        .collect::<Result<_, _>>()?;
    if modules
        .iter()
        .any(|(_, module)| module.axioms.len() > module_cap)
    {
        return Ok(None);
    }

    let mut grouped: BTreeMap<BTreeSet<AxiomId>, Vec<ConceptName>> = BTreeMap::new();
    for (concept, module) in modules {
        grouped.entry(module.axioms).or_default().push(concept);
    }
    if grouped.len() > EXACT_LOCAL_ROW_FINGERPRINT_CAP {
        return Ok(None);
    }
    // Decline when locality decomposition does not meaningfully shrink the
    // average module: compiling overlapping large copies of a medium/large
    // ontology is strictly slower than classifying the single complete source
    // ontology once. Keep star-shaped ontologies (1 large root module + many
    // tiny leaf modules) admitted so independent axes stay fast.
    let total_axioms = ontology.axioms().count();
    let total_group_axioms: usize = grouped.keys().map(BTreeSet::len).sum();
    if total_axioms >= 200
        && ((grouped.len() > 8
            && total_group_axioms.saturating_mul(3) > total_axioms.saturating_mul(grouped.len())
            && total_group_axioms > total_axioms.saturating_mul(6))
            || (grouped.len() >= 3
                && total_group_axioms.saturating_mul(2)
                    > total_axioms.saturating_mul(grouped.len())))
    {
        return Ok(None);
    }

    // A locality module preserves TBox consequences, but an inconsistent
    // source entails every row even when the inconsistency is outside an
    // individual seed module. Require an exact full-source consistency verdict
    // before publishing independently classified rows.
    let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
        Ok(session) => session,
        Err(_) => return Ok(None),
    };
    let consistency = match cancel {
        Some(token) => session.check_consistency_with_cancel(token)?,
        None => session.check_consistency(),
    };
    if consistency != crate::reasoner::Consistency::Consistent {
        return Ok(None);
    }

    tracing::debug!(
        target: "sroiq::shif",
        exact_rows = public_count,
        exact_module_fingerprints = grouped.len(),
        exact_module_axiom_cap = module_cap,
        "classifying small complex source by exact bottom-locality rows"
    );
    let mut supers = vec![FxSet::default(); public_count];
    let mut unsat = FxSet::default();
    let grouped_vec: Vec<(std::collections::BTreeSet<AxiomId>, Vec<ConceptName>)> =
        grouped.into_iter().collect();
    type MappedLocalRow = (ConceptName, FxSet<ConceptName>, bool);
    type LocalModuleRowsResult = Result<Option<Vec<MappedLocalRow>>, crate::cancel::Cancelled>;
    // Classify each distinct bottom-locality module in parallel when multiple
    // modules exist, collecting results in deterministic source order.
    let classify_one_module = |axioms: &std::collections::BTreeSet<AxiomId>,
                               roots: &Vec<ConceptName>|
     -> LocalModuleRowsResult {
        check_cancel(cancel)?;
        let mut local = reinterned_module(
            ontology,
            &Module {
                axioms: axioms.clone(),
                signature: Signature::new(),
            },
        );
        // A seed can have no syntactic occurrence in its own module: its
        // only source axiom may be a tautology, or it may be declaration-only.
        // It still inherits global consequences such as Top <= B. Preserve
        // every requested root in the local vocabulary before classifying;
        // filtering missing roots would silently publish an incomplete row.
        let mapped_roots: Vec<(ConceptName, ConceptName)> = roots
            .iter()
            .filter_map(|&source| {
                let iri = ontology.interner().resolve_concept(source)?;
                Some((source, local.interner_mut().intern_concept(iri)))
            })
            .collect();
        let local_roots: Vec<ConceptName> = mapped_roots.iter().map(|(_, local)| *local).collect();
        if local_roots.is_empty() {
            return Ok(Some(Vec::new()));
        }
        // Pure Horn-SHIF fast path for individual bottom-locality modules:
        // when a localized module has zero non-SHIF residue and satisfies the
        // Horn-completion safety guard, classify it directly via `el::classify_s_map`
        // instead of compiling a full `ReasonerSession` + `AlchReasoner` tableau.
        let local_no_inv_ifp = ifp_roles_without_declared_inverse(&local);
        let local_pure_horn = !crate::builtins::blocks_horn_shif(&local)
            && local
                .axioms()
                .all(|(_, ax)| axiom_in_fragment(ax, &local_no_inv_ifp))
            && horn_completion_safe(&local);
        if local_pure_horn
            && let Some((local_s, local_unsat)) =
                crate::el::classify_s_map_with_cancel(&local, cancel)
        {
            let mut out = Vec::with_capacity(mapped_roots.len());
            for &(source_root, local_root) in &mapped_roots {
                let is_unsat = local_unsat.contains(&local_root);
                let mapped_supers: FxSet<ConceptName> = if is_unsat {
                    FxSet::default()
                } else {
                    local_s
                        .get(local_root.as_u32() as usize)
                        .into_iter()
                        .flat_map(|row| row.iter().copied())
                        .filter_map(|local_sup| {
                            let iri = local.interner().resolve_concept(local_sup)?;
                            let source_sup = ontology.interner().get_concept(iri)?;
                            (source_sup != source_root).then_some(source_sup)
                        })
                        .collect()
                };
                out.push((source_root, mapped_supers, is_unsat));
            }
            return Ok(Some(out));
        }
        let owned_token = crate::cancel::CancellationToken::new();
        let token = cancel.unwrap_or(&owned_token);
        let rows =
            match crate::services::classify_named_rows_with_cancel(&local, &local_roots, token) {
                Ok(rows) => rows,
                Err(crate::reasoner::ReasonerError::Cancelled) => {
                    return Err(crate::cancel::Cancelled);
                }
                Err(error) => {
                    tracing::debug!(
                        target: "sroiq::shif",
                        local_axioms = local.axioms().count(),
                        local_concepts = local.interner().concept_count(),
                        requested_rows = local_roots.len(),
                        requested_root_ids = ?local_roots,
                        requested_source_rows = ?mapped_roots
                            .iter()
                            .filter_map(|(source, _)| ontology.interner().resolve_concept(*source))
                            .collect::<Vec<_>>(),
                        ?error,
                        "exact local-row module declined"
                    );
                    return Ok(None);
                }
            };
        let source_by_local: FxMap<ConceptName, ConceptName> = mapped_roots
            .iter()
            .map(|(source, local)| (*local, *source))
            .collect();
        let mut out = Vec::with_capacity(rows.len());
        for (local_root, local_supers, is_unsat) in rows {
            let source_root = source_by_local[&local_root];
            let mapped_supers: FxSet<ConceptName> = local_supers
                .into_iter()
                .filter_map(|local_sup| {
                    let iri = local.interner().resolve_concept(local_sup)?;
                    let source_sup = ontology.interner().get_concept(iri)?;
                    (source_sup != source_root).then_some(source_sup)
                })
                .collect();
            out.push((source_root, mapped_supers, is_unsat));
        }
        Ok(Some(out))
    };
    let module_results: Vec<LocalModuleRowsResult> = if grouped_vec.len() >= 2 {
        grouped_vec
            .par_iter()
            .map(|(axioms, roots)| classify_one_module(axioms, roots))
            .collect()
    } else {
        grouped_vec
            .iter()
            .map(|(axioms, roots)| classify_one_module(axioms, roots))
            .collect()
    };
    for result in module_results {
        let Some(rows) = result? else {
            return Ok(None);
        };
        for (source_root, mapped_supers, is_unsat) in rows {
            let index = source_root.as_u32() as usize;
            supers[index] = mapped_supers;
            if is_unsat {
                unsat.insert(source_root);
            }
        }
    }
    Ok(Some(crate::el::build_hierarchy_from_s_map(
        &supers, &unsat, ontology,
    )))
}

/// Inner coupling. `Some(hierarchy)` when the truly-tainted set's union ⊥-module
/// is within the size cap (residue localized) — sound + complete. `None` when it
/// exceeds the cap (or a module classify errors): the caller should fall through
/// to the standard classifier. The cap is checked AFTER the (cheap) directed
/// taint scan but BEFORE any shif saturation or matrix run, so a declined input
/// costs only the scan + the parallel per-concept ⊥-module extractions.
pub fn classify_coupled_opt(
    ontology: &Ontology,
) -> Result<Option<ClassHierarchy>, crate::reasoner::ReasonerError> {
    crate::input_validation::validate_ontology_references(ontology)?;
    Ok(classify_coupled_validated_opt(ontology))
}

pub(crate) fn classify_coupled_validated_opt(ontology: &Ontology) -> Option<ClassHierarchy> {
    classify_coupled_validated_opt_with_cancel(ontology, None).expect("uncancellable")
}

pub(crate) fn classify_coupled_validated_opt_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    classify_coupled_opt_capped_impl(
        ontology,
        module_axiom_cap(ontology.axioms().count()),
        cancel,
        false,
    )
}

/// Same as [`classify_coupled_validated_opt_with_cancel`], except it skips
/// re-running `classify_checked_projection_opt_with_cancel` and
/// `classify_exact_local_rows_opt_with_cancel` when the caller (`classify_inner`)
/// already tried them and received `None`.
pub(crate) fn classify_coupled_after_prechecks_validated_opt_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    classify_coupled_opt_capped_impl(
        ontology,
        module_axiom_cap(ontology.axioms().count()),
        cancel,
        true,
    )
}

/// Fast-path Horn-SHIF projection certificates (`positive_contextual`,
/// `equality_contextual`, `horn_abox_taxonomy`, and `sound_projection`).
/// Runs in O(|O|) and returns `Ok(Some(hierarchy))` when the ontology's
/// taxonomy is completely certified by a Horn-SHIF projection + consistency
/// check, avoiding hundreds of exact locality-module tableau compilations
/// (e.g. `ore_ont_12084.owl`: 171 ms → ~5 ms).
pub(crate) fn classify_sound_projection_validated_opt_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    check_cancel(cancel)?;
    if crate::builtins::blocks_horn_shif(ontology) {
        return Ok(None);
    }
    let module_cap = module_axiom_cap(ontology.axioms().count());
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let vacuous_dp = vacuous_data_property_axioms(ontology);
    let residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(id, ax)| !vacuous_dp.contains(id) && !axiom_in_fragment(ax, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    if residue.is_empty() {
        return Ok(None);
    }
    if positive_contextual_projection_certified_with_cancel(ontology, cancel)? {
        let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        refine_projected_union_cases(&mut projection, ontology, cancel)?;
        let projection = positive_horn_abox_free_projection_with_cancel(&projection, cancel)?
            .unwrap_or(projection);
        return crate::el::classify_validated_with_resumed_contextual_probe_and_cancel(
            &projection,
            &[],
            &[],
            cancel,
        )
        .map(Some);
    }
    if equality_contextual_projection_certified(ontology) {
        let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        refine_projected_union_cases(&mut projection, ontology, cancel)?;
        let (cardinality_uppers, cardinality_generators) =
            named_cardinality_equality_plan(ontology);
        return crate::el::classify_validated_with_resumed_contextual_probe_and_cancel(
            &projection,
            &cardinality_uppers,
            &cardinality_generators,
            cancel,
        )
        .map(Some);
    }
    let horn_abox_taxonomy = horn_abox_taxonomy_extension_admissible(ontology);
    let sound_projection_refined = if horn_abox_taxonomy {
        None
    } else {
        sound_projection_certified_refined_with_cancel(ontology, cancel)?
    };
    let sound_projection = sound_projection_refined.is_some();
    if horn_abox_taxonomy || sound_projection {
        let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
            Ok(session) => session,
            Err(_) => return Ok(None),
        };
        let consistency = match cancel {
            Some(token) => session.check_consistency_with_cancel(token)?,
            None => session.check_consistency(),
        };
        if consistency == crate::reasoner::Consistency::Consistent {
            let projection = if let Some(Some(refined)) = sound_projection_refined {
                refined
            } else {
                let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
                if sound_projection {
                    refine_projected_union_cases(&mut projection, ontology, cancel)?;
                }
                projection
            };
            let projection = if horn_abox_taxonomy {
                positive_horn_abox_free_projection_with_cancel(&projection, cancel)?
                    .unwrap_or(projection)
            } else {
                projection
            };
            return classify_unsafe_horn_corrected_opt_with_cancel(&projection, module_cap, cancel);
        }
    }
    Ok(None)
}

pub(crate) fn classify_exact_local_rows_validated_opt_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    classify_exact_local_rows_opt_with_cancel(
        ontology,
        module_axiom_cap(ontology.axioms().count()).max(EXACT_LOCAL_ROW_AXIOM_CAP),
        cancel,
    )
}

/// Named roots whose forward-reachable Horn canonical graph is also a model
/// of the complete source ontology. This is a sufficient satisfiability
/// certificate, not a completeness assumption: unsupported source features or
/// one failed axiom simply omit the row and leave it to the exact tableau.
/// [`classify_coupled_opt`] with an explicit module-size cap (for testing the
/// decline path without a large ontology).
#[cfg(test)]
pub(crate) fn classify_coupled_opt_capped(
    ontology: &Ontology,
    module_cap: usize,
) -> Option<ClassHierarchy> {
    classify_coupled_opt_capped_with_cancel(ontology, module_cap, None).expect("uncancellable")
}

fn check_cancel(
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<(), crate::cancel::Cancelled> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::cancel::Cancelled);
    }
    Ok(())
}

/// Remove the positive ABox from a pure Horn-SHIF source while retaining the
/// original interner.  This projection is taxonomy-equivalent only after the
/// complete source has been proved consistent: a TBox countermodel can then be
/// combined disjointly with the source model, whose component interprets all
/// named individuals. Horn-SHIF contains no nominals, and its role hierarchy,
/// inverse, transitive, reflexive, and functionality constraints are preserved
/// by that disjoint union.
fn positive_horn_abox_free_projection_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<Ontology>, crate::cancel::Cancelled> {
    let mut projection = Ontology::with_interner(ontology.interner().clone());
    let mut removed = false;
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        if index & 0x3fff == 0 {
            check_cancel(cancel)?;
        }
        match axiom {
            Axiom::ClassAssertion(..)
            | Axiom::ObjectPropertyAssertion(..)
            | Axiom::SameIndividual(..) => removed = true,
            _ => {
                projection.add_axiom(axiom.clone());
            }
        }
    }
    Ok(removed.then_some(projection))
}

/// Classify the ABox-free projection when the complete pure Horn source has a
/// canonical model. `None` is a deliberate fail-closed result: no ABox was
/// present, its assertion shape was unsupported, or the source was
/// inconsistent, so the caller retains the established full-source path.
fn classify_consistent_horn_abox_projection_opt_with_cancel(
    ontology: &Ontology,
    module_cap: usize,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    let Some(projection) = positive_horn_abox_free_projection_with_cancel(ontology, cancel)? else {
        return Ok(None);
    };
    if crate::el::check_horn_abox_consistency_with_cancel(ontology, cancel)? != Some(true) {
        return Ok(None);
    }
    classify_unsafe_horn_corrected_opt_with_cancel(&projection, module_cap, cancel)
}

/// Correct the rows whose canonical Horn completion can observe an
/// inverse/complex-role predecessor context.  The fast completion remains a
/// sound lower bound; each potentially affected public row is replaced by the
/// exact result of its bottom-locality module.  Backward reachability includes
/// ordinary incoming canonical edges and named subclasses, because a local
/// predecessor consequence can flow back through either before reaching the
/// queried root.
fn classify_unsafe_horn_corrected_opt_with_cancel(
    ontology: &Ontology,
    module_cap: usize,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    if horn_completion_safe(ontology) {
        return classify_validated_with_cancel(ontology, cancel).map(Some);
    }
    let unsafe_roles = horn_completion_unsafe_roles(ontology);
    if unsafe_roles.is_empty() {
        return classify_validated_with_cancel(ontology, cancel).map(Some);
    }
    if ontology.interner().individual_count() > 0
        && crate::el::check_consistency_validated_with_cancel(ontology, cancel)?
            == crate::reasoner::Consistency::Inconsistent
    {
        return classify_validated_with_cancel(ontology, cancel).map(Some);
    }
    let Some((mut supers, mut unsat, edges)) =
        crate::el::classify_s_edges_with_cancel(ontology, cancel)
    else {
        return Err(crate::cancel::Cancelled);
    };
    check_cancel(cancel)?;

    let public_count = ontology.interner().concept_count();
    let mut affected: FxSet<ConceptName> = FxSet::default();
    for &(role, source, _) in &edges {
        if unsafe_roles.contains(&role) {
            affected.insert(source);
        }
    }
    let mut changed = true;
    while changed {
        check_cancel(cancel)?;
        changed = false;
        for &(_, source, target) in &edges {
            if affected.contains(&target) {
                changed |= affected.insert(source);
            }
        }
        for (raw, row) in supers.iter().enumerate() {
            if row.iter().any(|name| affected.contains(name)) {
                changed |= affected.insert(ConceptName::from_raw(raw as u32));
            }
        }
    }
    let candidates: Vec<ConceptName> = affected
        .into_iter()
        .filter(|name| (name.as_u32() as usize) < public_count)
        .collect();
    tracing::debug!(
        target: "sroiq::shif",
        unsafe_roles = unsafe_roles.len(),
        canonical_edges = edges.len(),
        correction_candidates = candidates.len(),
        "unsafe Horn exact-correction candidate closure"
    );
    if candidates.is_empty() {
        return Ok(Some(crate::el::build_hierarchy_from_s_map(
            &supers, &unsat, ontology,
        )));
    }
    if candidates.len() > candidate_concept_cap() {
        return Ok(None);
    }

    let modules: Vec<(ConceptName, Module)> = candidates
        .par_iter()
        .map(
            |&concept| -> Result<(ConceptName, Module), crate::cancel::Cancelled> {
                check_cancel(cancel)?;
                let module = extract_module(ontology, Signature::new().with_concept(concept));
                check_cancel(cancel)?;
                Ok((concept, module))
            },
        )
        .collect::<Result<_, _>>()?;
    let union_axioms: BTreeSet<AxiomId> = modules
        .iter()
        .flat_map(|(_, module)| module.axioms.iter().copied())
        .collect();
    tracing::debug!(
        target: "sroiq::shif",
        correction_modules = modules.len(),
        correction_union_axioms = union_axioms.len(),
        correction_module_cap = module_cap,
        "unsafe Horn exact-correction module union"
    );
    if union_axioms.len() > module_cap {
        return Ok(None);
    }
    let union_module = Module {
        axioms: union_axioms,
        signature: Signature::new(),
    };
    let reint = reinterned_module(ontology, &union_module);
    check_cancel(cancel)?;
    let hierarchy = match cancel {
        Some(token) => match classify_with_algo_and_cancel(&reint, ClassifyAlgo::Matrix, token) {
            Ok(hierarchy) => hierarchy,
            Err(crate::reasoner::ReasonerError::Cancelled) => {
                return Err(crate::cancel::Cancelled);
            }
            Err(_) => return Ok(None),
        },
        None => match classify_with_algo(&reint, ClassifyAlgo::Matrix) {
            Ok(hierarchy) => hierarchy,
            Err(_) => return Ok(None),
        },
    };
    let exact = ModuleResult::from_reinterned(
        &hierarchy,
        reint.interner(),
        ontology.interner(),
        public_count,
    );
    if supers.len() < public_count {
        supers.resize_with(public_count, FxSet::default);
    }
    for (concept, _) in modules {
        let ci = concept.as_u32() as usize;
        supers[ci] = exact.supers.get(&concept).cloned().unwrap_or_default();
        if exact.unsat.contains(&concept) {
            unsat.insert(concept);
        } else {
            unsat.swap_remove(&concept);
        }
    }
    Ok(Some(crate::el::build_hierarchy_from_s_map(
        &supers, &unsat, ontology,
    )))
}

#[cfg(test)]
fn classify_coupled_opt_capped_with_cancel(
    ontology: &Ontology,
    module_cap: usize,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    classify_coupled_opt_capped_impl(ontology, module_cap, cancel, false)
}

/// Identify `DataPropertyDomain(p, _)` and `DataPropertyRange(p, _)` axioms
/// whose data property `p` is completely inactive across the ontology (never
/// appears in any data property assertion, negative assertion, `HasKey`, or
/// data restriction concept expression, nor transitively via sub/equivalent
/// data property axioms from an active property).
///
/// Soundness (Theorem 11a, `Track9Frontiers.lean`): Every model of
/// `O \ V` extends to a model of `O` by setting `p^I = ∅` for every inactive
/// data property `p`, vacuously satisfying every `DataPropertyDomain`/`Range`
/// axiom in `V`. Thus `V` is conservative over all consistency, taxonomy, and
/// realization entailments and may be safely excluded from the non-Horn residue.
fn vacuous_data_property_axioms(ontology: &Ontology) -> FxSet<AxiomId> {
    fn collect_concept_data_props(c: &Concept, active: &mut FxSet<DataPropertyName>) {
        match c {
            Concept::DataSomeValuesFrom(p, _)
            | Concept::DataAllValuesFrom(p, _)
            | Concept::DataHasValue(p, _)
            | Concept::DataMinCardinality(_, p, _)
            | Concept::DataMaxCardinality(_, p, _) => {
                active.insert(*p);
            }
            Concept::Not(inner)
            | Concept::Exists(_, inner)
            | Concept::Forall(_, inner)
            | Concept::AtLeast(_, _, inner)
            | Concept::AtMost(_, _, inner) => collect_concept_data_props(inner, active),
            Concept::And(items) | Concept::Or(items) => {
                for item in items {
                    collect_concept_data_props(item, active);
                }
            }
            Concept::Top
            | Concept::Bottom
            | Concept::Named(_)
            | Concept::Nominal(_)
            | Concept::HasSelf(_) => {}
        }
    }

    let mut active: FxSet<DataPropertyName> = FxSet::default();
    let mut dp_edges: FxMap<DataPropertyName, Vec<DataPropertyName>> = FxMap::default();
    let mut candidate_axioms: Vec<(AxiomId, DataPropertyName)> = Vec::new();
    for (id, ax) in ontology.axioms() {
        match ax {
            Axiom::DataPropertyDomain(p, c) => {
                collect_concept_data_props(c, &mut active);
                candidate_axioms.push((id, *p));
            }
            Axiom::DataPropertyRange(p, _) => {
                candidate_axioms.push((id, *p));
            }
            Axiom::DataPropertyAssertion(p, _, _)
            | Axiom::NegativeDataPropertyAssertion(p, _, _) => {
                active.insert(*p);
            }
            Axiom::SubDataPropertyOf(sub, sup) => {
                dp_edges.entry(*sub).or_default().push(*sup);
            }
            Axiom::EquivalentDataProperties(props) => {
                for &a in props {
                    for &b in props {
                        if a != b {
                            dp_edges.entry(a).or_default().push(b);
                        }
                    }
                }
            }
            Axiom::DisjointDataProperties(props) => {
                for &p in props {
                    active.insert(p);
                }
            }
            Axiom::FunctionalDataProperty(_) => {}
            Axiom::HasKey(c, _, dprops) => {
                collect_concept_data_props(c, &mut active);
                for &p in dprops {
                    active.insert(p);
                }
            }
            Axiom::SubClassOf(l, r) => {
                collect_concept_data_props(l, &mut active);
                collect_concept_data_props(r, &mut active);
            }
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                for c in cs {
                    collect_concept_data_props(c, &mut active);
                }
            }
            Axiom::ObjectPropertyDomain(_, c)
            | Axiom::ObjectPropertyRange(_, c)
            | Axiom::ClassAssertion(c, _) => {
                collect_concept_data_props(c, &mut active);
            }
            _ => {}
        }
    }
    if candidate_axioms.is_empty() {
        return FxSet::default();
    }
    let mut queue: Vec<DataPropertyName> = active.iter().copied().collect();
    while let Some(p) = queue.pop() {
        if let Some(supers) = dp_edges.get(&p) {
            for &sup in supers {
                if active.insert(sup) {
                    queue.push(sup);
                }
            }
        }
    }
    candidate_axioms
        .into_iter()
        .filter_map(|(id, p)| (!active.contains(&p)).then_some(id))
        .collect()
}

/// True iff `ontology` contains no nominals (`Concept::Nominal`), no universal
/// role (`Role::Top`), and no `Axiom::HasKey`. Under this condition, any
/// consistent ontology `O = T ∪ R ∪ A` is closed under disjoint union with any
/// model of `T ∪ R` (Theorem 11d, `Track9Frontiers.lean`), so ABox assertions
/// cannot affect named-class TBox subsumptions.
fn abox_free_tbox_taxonomy_safe(ontology: &Ontology) -> bool {
    fn role_uses_top(r: &Role) -> bool {
        matches!(r, Role::Top)
    }
    fn concept_blocks_disjoint_union(c: &Concept) -> bool {
        match c {
            Concept::Nominal(_) => true,
            Concept::HasSelf(r) => role_uses_top(r),
            Concept::Not(inner) => concept_blocks_disjoint_union(inner),
            Concept::Exists(r, inner)
            | Concept::Forall(r, inner)
            | Concept::AtLeast(_, r, inner)
            | Concept::AtMost(_, r, inner) => {
                role_uses_top(r) || concept_blocks_disjoint_union(inner)
            }
            Concept::And(items) | Concept::Or(items) => {
                items.iter().any(concept_blocks_disjoint_union)
            }
            Concept::Top
            | Concept::Bottom
            | Concept::Named(_)
            | Concept::DataSomeValuesFrom(..)
            | Concept::DataAllValuesFrom(..)
            | Concept::DataHasValue(..)
            | Concept::DataMinCardinality(..)
            | Concept::DataMaxCardinality(..) => false,
        }
    }
    for (_, ax) in ontology.axioms() {
        match ax {
            Axiom::HasKey(..) => return false,
            Axiom::SubClassOf(l, r) => {
                if concept_blocks_disjoint_union(l) || concept_blocks_disjoint_union(r) {
                    return false;
                }
            }
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                if cs.iter().any(concept_blocks_disjoint_union) {
                    return false;
                }
            }
            Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
                if role_uses_top(r) || concept_blocks_disjoint_union(c) {
                    return false;
                }
            }
            Axiom::DataPropertyDomain(_, c) | Axiom::ClassAssertion(c, _) => {
                if concept_blocks_disjoint_union(c) {
                    return false;
                }
            }
            Axiom::SubObjectPropertyOf(lhs, r) => {
                let lhs_top = match lhs {
                    SubRoleExpression::Role(lr) => role_uses_top(lr),
                    SubRoleExpression::Chain(chain) => chain.iter().any(role_uses_top),
                };
                if lhs_top || role_uses_top(r) {
                    return false;
                }
            }
            Axiom::InverseObjectProperties(l, r) => {
                if role_uses_top(l) || role_uses_top(r) {
                    return false;
                }
            }
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
                if rs.iter().any(role_uses_top) {
                    return false;
                }
            }
            Axiom::FunctionalObjectProperty(r)
            | Axiom::InverseFunctionalObjectProperty(r)
            | Axiom::ReflexiveObjectProperty(r)
            | Axiom::IrreflexiveObjectProperty(r)
            | Axiom::SymmetricObjectProperty(r)
            | Axiom::AsymmetricObjectProperty(r)
            | Axiom::TransitiveObjectProperty(r)
            | Axiom::ObjectPropertyAssertion(r, _, _)
            | Axiom::NegativeObjectPropertyAssertion(r, _, _) => {
                if role_uses_top(r) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn strip_abox_for_consistent_tbox(ontology: &Ontology) -> Ontology {
    let mut out = Ontology::with_interner(ontology.interner().clone());
    for (_, ax) in ontology.axioms() {
        if !matches!(
            ax,
            Axiom::ClassAssertion(..)
                | Axiom::ObjectPropertyAssertion(..)
                | Axiom::NegativeObjectPropertyAssertion(..)
                | Axiom::DataPropertyAssertion(..)
                | Axiom::NegativeDataPropertyAssertion(..)
                | Axiom::SameIndividual(..)
                | Axiom::DifferentIndividuals(..)
        ) {
            out.add_axiom(ax.clone());
        }
    }
    out
}

/// Semantically equivalent splitting of non-Horn `EquivalentClasses([Named(A),
/// And(..., Or(b₁, …, bₖ), ...)])` and `SubClassOf(Named(A), And(..., Or(...),
/// ...))` residue axioms (Theorem 11f, `Track9Frontiers.lean`).
///
/// - For `A ≡ C₁ ⊓ … ⊓ (B₁ ⊔ … ⊔ Bₖ) ⊓ … ⊓ Cₘ`, emit the Horn-preserving RHS
///   inclusions `A ⊑ Cᵢ` plus the single compact disjunction `A ⊑ B₁ ⊔ … ⊔ Bₖ`,
///   and distribute the top-level `Or` on the LHS into `k` pure-Horn inclusions
///   `C₁ ⊓ … ⊓ Bⱼ ⊓ … ⊓ Cₘ ⊑ A`.
/// - Only rewrites when at least one residue axiom qualifies and the Cartesian
///   product of top-level `Or` branch counts per axiom is `<= 16`.
fn split_disjunctive_named_equivalences(
    ontology: &Ontology,
    residue: &BTreeSet<AxiomId>,
) -> Option<Ontology> {
    const MAX_DISTRIBUTED_BRANCHES: usize = 16;

    fn extract_named_and_conjunction(ax: &Axiom) -> Option<(ConceptName, &[Concept], bool)> {
        match ax {
            Axiom::EquivalentClasses(parts) if parts.len() == 2 => match (&parts[0], &parts[1]) {
                (Concept::Named(a), Concept::And(cs)) | (Concept::And(cs), Concept::Named(a))
                    if cs.iter().any(|c| matches!(c, Concept::Or(_))) =>
                {
                    Some((*a, cs.as_slice(), true))
                }
                _ => None,
            },
            Axiom::SubClassOf(Concept::Named(a), Concept::And(cs))
                if cs.iter().any(|c| matches!(c, Concept::Or(_))) =>
            {
                Some((*a, cs.as_slice(), false))
            }
            _ => None,
        }
    }

    fn branch_product(cs: &[Concept]) -> Option<usize> {
        let mut prod = 1usize;
        for c in cs {
            if let Concept::Or(branches) = c {
                if branches.is_empty() {
                    return Some(0);
                }
                prod = prod.checked_mul(branches.len())?;
                if prod > MAX_DISTRIBUTED_BRANCHES {
                    return None;
                }
            }
        }
        Some(prod)
    }

    let qualifies = ontology.axioms().any(|(id, ax)| {
        residue.contains(&id)
            && extract_named_and_conjunction(ax)
                .is_some_and(|(_, cs, is_equiv)| !is_equiv || branch_product(cs).is_some())
    });
    if !qualifies {
        return None;
    }

    let mut out = Ontology::with_interner(ontology.interner().clone());
    for (id, ax) in ontology.axioms() {
        if residue.contains(&id)
            && let Some((a, cs, is_equiv)) = extract_named_and_conjunction(ax)
            && (!is_equiv || branch_product(cs).is_some())
        {
            // Direction 1: A ⊑ c_i for each conjunct c_i.
            for c in cs {
                out.add_axiom(Axiom::SubClassOf(Concept::Named(a), c.clone()));
            }
            // Direction 2 (for EquivalentClasses): distribute top-level Or on LHS.
            if is_equiv {
                let mut combos: Vec<Vec<Concept>> = vec![Vec::with_capacity(cs.len())];
                for c in cs {
                    if let Concept::Or(branches) = c {
                        let mut next = Vec::with_capacity(combos.len() * branches.len());
                        for combo in &combos {
                            for b in branches {
                                let mut extended = combo.clone();
                                extended.push(b.clone());
                                next.push(extended);
                            }
                        }
                        combos = next;
                    } else {
                        for combo in &mut combos {
                            combo.push(c.clone());
                        }
                    }
                }
                for combo in combos {
                    let lhs = if combo.len() == 1 {
                        combo.into_iter().next().unwrap()
                    } else {
                        Concept::And(combo)
                    };
                    out.add_axiom(Axiom::SubClassOf(lhs, Concept::Named(a)));
                }
            }
            continue;
        }
        out.add_axiom(ax.clone());
    }
    Some(out)
}

/// Horn-Strengthening Sandwich Completeness for pure-Horn + positive-disjunction
/// TBoxes (Theorem 11g, `Track9Frontiers.lean`).
///
/// Given a consistent ABox-free `horn_completion_safe` TBox `work_ont = H ∪ U`
/// where every residue axiom in `U` has the form `L ⊑ B₁ ⊔ … ⊔ Bₖ` with each
/// `L ⊑ Bⱼ` inside the Horn-SHIF fragment:
/// - **Lower bound**: `H ⊆ work_ont`, so every entailment of `H` is sound for
///   `work_ont`.
/// - **Upper bound**: For any branch assignment `σ` choosing one disjunct
///   `B_{σ(i)}` per axiom, `H_σ = H ∪ {Lᵢ ⊑ B_{i,σ(i)}} ⊨ work_ont`, so
///   `⋂_r Ent(H_{σ_r})` is a sound over-approximation of `Ent(work_ont)`.
/// - When the lower and upper bounds coincide (or leave at most a small gap
///   discharged by exact tableau queries), the resulting hierarchy is provably
///   sound and complete for the full OWL 2 DL ontology.
fn classify_disjunctive_horn_sandwich_opt_with_cancel(
    source_ontology: &Ontology,
    work_ont: &Ontology,
    work_residue: &BTreeSet<AxiomId>,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    const MAX_GAP_TABLEAU_QUERIES: usize = 256;
    const MAX_SANDWICH_BRANCHES: usize = 8;

    check_cancel(cancel)?;
    let n = source_ontology.interner().concept_count();
    let no_inv_ifp = ifp_roles_without_declared_inverse(work_ont);
    let vac_dp = vacuous_data_property_axioms(work_ont);

    let mut disjunctions: Vec<(&Concept, &[Concept])> = Vec::with_capacity(work_residue.len());
    for (id, ax) in work_ont.axioms() {
        if !work_residue.contains(&id) {
            continue;
        }
        let Axiom::SubClassOf(lhs, Concept::Or(branches)) = ax else {
            return Ok(None);
        };
        if branches.is_empty() {
            return Ok(None);
        }
        for branch in branches {
            let probe = Axiom::SubClassOf(lhs.clone(), branch.clone());
            if !axiom_in_fragment(&probe, &no_inv_ifp) {
                return Ok(None);
            }
        }
        disjunctions.push((lhs, branches.as_slice()));
    }
    if disjunctions.is_empty() {
        return Ok(None);
    }

    // Build base Horn-SHIF ontology H = work_ont \ (work_residue ∪ vac_dp).
    let mut base_horn = Ontology::with_interner(work_ont.interner().clone());
    for (id, ax) in work_ont.axioms() {
        if !work_residue.contains(&id) && !vac_dp.contains(&id) {
            base_horn.add_axiom(ax.clone());
        }
    }
    if !horn_completion_safe(&base_horn) {
        return Ok(None);
    }

    let build_branch_horn = |branch_idx: usize| -> Option<Ontology> {
        let mut h = base_horn.clone();
        for &(lhs, branches) in &disjunctions {
            let chosen = &branches[branch_idx % branches.len()];
            h.add_axiom(Axiom::SubClassOf(lhs.clone(), chosen.clone()));
        }
        horn_completion_safe(&h).then_some(h)
    };

    let max_k = disjunctions
        .iter()
        .map(|(_, bs)| bs.len())
        .max()
        .unwrap_or(1);
    let init_runs = max_k.min(2);
    let mut branch_onts = Vec::with_capacity(init_runs);
    for r in 0..init_runs {
        let Some(h) = build_branch_horn(r) else {
            return Ok(None);
        };
        branch_onts.push(h);
    }

    // Run base Horn saturation and initial branch strengthenings in parallel.
    let (base_res, branch_results) = rayon::join(
        || crate::el::classify_s_map_with_cancel(&base_horn, cancel),
        || {
            branch_onts
                .par_iter()
                .map(|h| crate::el::classify_s_map_with_cancel(h, cancel))
                .collect::<Vec<_>>()
        },
    );
    let Some((mut s_lo, mut unsat_lo)) = base_res else {
        return Err(crate::cancel::Cancelled);
    };
    if s_lo.len() < n {
        s_lo.resize_with(n, FxSet::default);
    }

    // Upper-bound state per public concept: `None` means every strengthening so
    // far entailed `c ⊑ ⊥` (universal upper bound); `Some(set)` is the
    // intersection of superclasses over all strengthenings where `c` was
    // satisfiable.
    let mut upper_supers: Vec<Option<FxSet<ConceptName>>> = vec![None; n];
    let intersect_run = |upper: &mut [Option<FxSet<ConceptName>>],
                         s_r: &[FxSet<ConceptName>],
                         unsat_r: &FxSet<ConceptName>| {
        for (raw, slot) in upper.iter_mut().enumerate().take(n) {
            let c = ConceptName::from_raw(raw as u32);
            if unsat_r.contains(&c) {
                continue;
            }
            let row = s_r.get(raw);
            match slot {
                None => {
                    let mut pub_set = FxSet::default();
                    if let Some(rset) = row {
                        for &sup in rset {
                            if (sup.as_u32() as usize) < n && sup != c {
                                pub_set.insert(sup);
                            }
                        }
                    }
                    *slot = Some(pub_set);
                }
                Some(existing) => {
                    if let Some(rset) = row {
                        existing.retain(|sup| rset.contains(sup));
                    } else {
                        existing.clear();
                    }
                }
            }
        }
    };

    for res in branch_results {
        let Some((s_r, unsat_r)) = res else {
            return Err(crate::cancel::Cancelled);
        };
        intersect_run(&mut upper_supers, &s_r, &unsat_r);
    }

    let collect_gaps = |s_lo: &[FxSet<ConceptName>],
                        unsat_lo: &FxSet<ConceptName>,
                        upper: &[Option<FxSet<ConceptName>>]|
     -> (Vec<ConceptName>, Vec<(ConceptName, ConceptName)>) {
        let mut gap_unsat = Vec::new();
        let mut gap_pairs = Vec::new();
        for (raw, slot) in upper.iter().enumerate().take(n) {
            let c = ConceptName::from_raw(raw as u32);
            if unsat_lo.contains(&c) {
                continue;
            }
            match slot {
                None => gap_unsat.push(c),
                Some(hi) => {
                    let lo = &s_lo[raw];
                    for &sup in hi {
                        if sup != c && !lo.contains(&sup) {
                            gap_pairs.push((c, sup));
                        }
                    }
                }
            }
        }
        (gap_unsat, gap_pairs)
    };

    let (mut gap_unsat, mut gap_pairs) = collect_gaps(&s_lo, &unsat_lo, &upper_supers);
    if (!gap_unsat.is_empty() || !gap_pairs.is_empty()) && max_k > init_runs {
        let extra_end = max_k.min(MAX_SANDWICH_BRANCHES);
        let mut extra_onts = Vec::with_capacity(extra_end - init_runs);
        for r in init_runs..extra_end {
            let Some(h) = build_branch_horn(r) else {
                return Ok(None);
            };
            extra_onts.push(h);
        }
        let extra_results: Vec<_> = extra_onts
            .par_iter()
            .map(|h| crate::el::classify_s_map_with_cancel(h, cancel))
            .collect();
        for res in extra_results {
            let Some((s_r, unsat_r)) = res else {
                return Err(crate::cancel::Cancelled);
            };
            intersect_run(&mut upper_supers, &s_r, &unsat_r);
        }
        let (gu, gp) = collect_gaps(&s_lo, &unsat_lo, &upper_supers);
        gap_unsat = gu;
        gap_pairs = gp;
    }

    tracing::debug!(
        target: "sroiq::shif",
        disjunctions = disjunctions.len(),
        max_branches = max_k,
        gap_unsat = gap_unsat.len(),
        gap_pairs = gap_pairs.len(),
        "disjunctive Horn-strengthening sandwich result"
    );

    if gap_unsat.len() + gap_pairs.len() > MAX_GAP_TABLEAU_QUERIES {
        return Ok(None);
    }

    if !gap_unsat.is_empty() || !gap_pairs.is_empty() {
        let session = match crate::services::ReasonerSession::from_ontology(work_ont.clone()) {
            Ok(session) => session,
            Err(_) => return Ok(None),
        };
        for c in gap_unsat {
            check_cancel(cancel)?;
            let sat = match cancel {
                Some(token) => match session.is_named_satisfiable_with_cancel(c, token) {
                    Ok(v) => v,
                    Err(crate::reasoner::ReasonerError::Cancelled) => {
                        return Err(crate::cancel::Cancelled);
                    }
                    Err(_) => return Ok(None),
                },
                None => match session.is_named_satisfiable(c) {
                    Ok(v) => v,
                    Err(_) => return Ok(None),
                },
            };
            if sat == crate::services::SatisfiabilityResult::Unsatisfiable {
                unsat_lo.insert(c);
            } else {
                // Satisfiable in full ontology but unsatisfiable in every tested
                // strengthening: no finite upper bound for `c`'s superclasses, so
                // fail closed.
                return Ok(None);
            }
        }
        for (sub, sup) in gap_pairs {
            check_cancel(cancel)?;
            let subsumed = match cancel {
                Some(token) => match session.is_named_subsumed_by_with_cancel(sub, sup, token) {
                    Ok(v) => v,
                    Err(crate::reasoner::ReasonerError::Cancelled) => {
                        return Err(crate::cancel::Cancelled);
                    }
                    Err(_) => return Ok(None),
                },
                None => match session.is_named_subsumed_by(sub, sup) {
                    Ok(v) => v,
                    Err(_) => return Ok(None),
                },
            };
            if subsumed == crate::services::SubsumptionResult::Subsumed {
                s_lo[sub.as_u32() as usize].insert(sup);
            }
        }
    }

    Ok(Some(crate::el::build_hierarchy_from_s_map(
        &s_lo,
        &unsat_lo,
        source_ontology,
    )))
}

fn classify_coupled_opt_capped_impl(
    ontology: &Ontology,
    module_cap: usize,
    cancel: Option<&crate::cancel::CancellationToken>,
    skip_prechecks: bool,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    check_cancel(cancel)?;
    if crate::builtins::blocks_horn_shif(ontology) {
        return Ok(None);
    }
    // Residue axiom ids: those the Horn-SHIF saturation does not handle,
    // excluding provably vacuous DataPropertyDomain/Range axioms whose data
    // property is completely inactive.
    let no_inverse_ifp = ifp_roles_without_declared_inverse(ontology);
    let vacuous_dp = vacuous_data_property_axioms(ontology);
    let residue: BTreeSet<AxiomId> = ontology
        .axioms()
        .filter(|(id, ax)| !vacuous_dp.contains(id) && !axiom_in_fragment(ax, &no_inverse_ifp))
        .map(|(id, _)| id)
        .collect();
    if residue.is_empty() {
        if let Some(hierarchy) =
            classify_consistent_horn_abox_projection_opt_with_cancel(ontology, module_cap, cancel)?
        {
            return Ok(Some(hierarchy));
        }
        // Dense inverse vocabularies used to fall straight through to the
        // general tableau once the exact-module correction exceeded its
        // union cap. The frontier replay is the same exact Horn completion
        // used by bounded locality rows; admit it globally only while its
        // source and retained probe state remain under explicit hard caps.
        if !horn_completion_safe(ontology)
            && let Some(hierarchy) =
                crate::el::classify_validated_with_bounded_resumed_contextual_probe_and_cancel(
                    ontology, cancel,
                )?
        {
            tracing::debug!(
                target: "sroiq::shif",
                source_axioms = ontology.axioms().count(),
                source_concepts = ontology.interner().concept_count(),
                "classifying bounded dense Horn source by contextual frontier replay"
            );
            return Ok(Some(hierarchy));
        }
        // Pure Horn sources normally need no correction.  If inverse witness
        // edges interact with chains/transitivity, replace only the backward-
        // reachable rows with exact bottom-module results.
        return classify_unsafe_horn_corrected_opt_with_cancel(ontology, module_cap, cancel);
    }
    if positive_contextual_projection_certified_with_cancel(ontology, cancel)? {
        let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        refine_projected_union_cases(&mut projection, ontology, cancel)?;
        let projection = positive_horn_abox_free_projection_with_cancel(&projection, cancel)?
            .unwrap_or(projection);
        tracing::debug!(
            target: "sroiq::shif",
            residue_axioms = residue.len(),
            projection_axioms = projection.axioms().count(),
            "classifying positive-source contextual taxonomy projection"
        );
        return crate::el::classify_validated_with_resumed_contextual_probe_and_cancel(
            &projection,
            &[],
            &[],
            cancel,
        )
        .map(Some);
    }
    if equality_contextual_projection_certified(ontology) {
        let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
        refine_projected_union_cases(&mut projection, ontology, cancel)?;
        let (cardinality_uppers, cardinality_generators) =
            named_cardinality_equality_plan(ontology);
        tracing::debug!(
            target: "sroiq::shif",
            residue_axioms = residue.len(),
            cardinality_uppers = cardinality_uppers.len(),
            cardinality_generators = cardinality_generators.len(),
            "classifying consistency-certified frontier-closed equality projection"
        );
        return crate::el::classify_validated_with_resumed_contextual_probe_and_cancel(
            &projection,
            &cardinality_uppers,
            &cardinality_generators,
            cancel,
        )
        .map(Some);
    }
    // COLLECTIVE SOUND-PROJECTION CERTIFICATE. Every accepted residue axiom
    // is covered by a fail-closed family certificate: positive nominal/ABox
    // identity separation, isolated cardinality multiplicity, checked
    // datatype ranges/domains, named-union case closure, and edge-local named
    // universals. A full-source consistency check remains mandatory because
    // the projection intentionally erases ABox inequality and literal facts.
    let horn_abox_taxonomy = horn_abox_taxonomy_extension_admissible(ontology);
    tracing::debug!(
        target: "sroiq::shif",
        residue_axioms = residue.len(),
        horn_abox_taxonomy,
        "Horn ABox taxonomy projection admission"
    );
    let sound_projection = if horn_abox_taxonomy {
        false
    } else {
        sound_projection_certified_with_cancel(ontology, cancel)?
    };
    if horn_abox_taxonomy || sound_projection {
        let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
            Ok(session) => session,
            Err(_) => return Ok(None),
        };
        let consistency = match cancel {
            Some(token) => session.check_consistency_with_cancel(token)?,
            None => session.check_consistency(),
        };
        if consistency == crate::reasoner::Consistency::Consistent {
            let mut projection = in_fragment_projection_with_cancel(ontology, cancel)?;
            if sound_projection {
                refine_projected_union_cases(&mut projection, ontology, cancel)?;
            }
            let projection = if horn_abox_taxonomy {
                positive_horn_abox_free_projection_with_cancel(&projection, cancel)?
                    .unwrap_or(projection)
            } else {
                projection
            };
            tracing::debug!(
                target: "sroiq::shif",
                projection_axioms = projection.axioms().count(),
                "classifying consistency-certified Horn taxonomy projection"
            );
            // A certified residue projection can still contain a dense
            // inverse/complex-role component. Do not discard the collective
            // certificate solely because the cheap Horn completion is
            // incomplete there: the established exact-row correction is
            // sound, complete, cancellation-aware, and cap-guarded. A
            // correction that exceeds either cap still declines to the
            // tableau through `None`.
            return classify_unsafe_horn_corrected_opt_with_cancel(&projection, module_cap, cancel);
        }
        return Ok(None);
    }
    if !skip_prechecks {
        if let Some(hierarchy) = classify_checked_projection_opt_with_cancel(ontology, cancel)? {
            return Ok(Some(hierarchy));
        }
        if let Some(hierarchy) =
            classify_exact_local_rows_opt_with_cancel(ontology, module_cap, cancel)?
        {
            return Ok(Some(hierarchy));
        }
    }
    if !horn_completion_safe(ontology) {
        return Ok(None);
    }
    // GLOBAL-RESIDUE GUARD. The taint scan finds concepts by symbol
    // co-occurrence with residue axioms, but an axiom constraining `⊤`
    // (e.g. `⊤ ⊑ B`) affects EVERY concept while co-occurring with
    // almost none — it even passes the union-module completeness check
    // below (non-⊥-local axioms land in every extracted module), yet
    // the untainted concepts' shif rows were computed WITHOUT it.
    // Decline to the tableau whenever any residue axiom mentions `⊤`
    // in a concept position.
    let residue_is_global = ontology
        .axioms()
        .filter(|(id, _)| residue.contains(id))
        .any(|(_, ax)| axiom_mentions_top_concept(ax));
    if residue_is_global {
        return Ok(None);
    }
    check_cancel(cancel)?;

    // CONSERVATIVE-RESIDUE CERTIFICATE. Isolated nominal enumerations only
    // force their named classes to be non-empty; on a full-source-consistent
    // ontology they add no named TBox subsumption. Union-valued domains/ranges
    // on roles that cannot acquire an edge are vacuous. Together these facts
    // make the Horn projection taxonomy-complete, not merely sound. Keep the
    // recognizer deliberately small: larger or any unsupported residue follows
    // the general locality coupling / tableau fallback below.
    if residue.len() <= 64 && taxonomy_inert_residue_report_with_cancel(ontology, cancel)?.certified
    {
        let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
            Ok(session) => session,
            Err(_) => return Ok(None),
        };
        let consistency = match cancel {
            Some(token) => session.check_consistency_with_cancel(token)?,
            None => session.check_consistency(),
        };
        if consistency == crate::reasoner::Consistency::Consistent {
            let projection = in_fragment_projection_with_cancel(ontology, cancel)?;
            return classify_validated_with_cancel(&projection, cancel).map(Some);
        }
        return Ok(None);
    }
    check_cancel(cancel)?;
    // An active universal restriction is ⊤-local until its role is pulled
    // into a module. Even when every residue axiom appears in the eventual
    // union, the directed scan can fail to mark the universal's LHS row as
    // tainted (reflexive roles are the minimal counterexample). Universals not
    // discharged by the conservative certificate therefore require the exact
    // full tableau; never let the locality coupling publish a partial row.
    if ontology.axioms().any(|(id, axiom)| {
        residue.contains(&id)
            && matches!(
                axiom,
                Axiom::SubClassOf(_, Concept::Forall(_, _))
                    | Axiom::ClassAssertion(Concept::Forall(_, _), _)
            )
    }) {
        return Ok(None);
    }
    let n = ontology.interner().concept_count();

    // ABOX-FREE TBOX TAXONOMY REDUCTION (Theorem 11d, `Track9Frontiers.lean`).
    // When `ontology` has ABox assertions but no nominals, no `Role::Top`, and
    // no `HasKey`, proving full-source consistency allows stripping ABox
    // assertions before directed-taint locality extraction so global ABox edges
    // cannot explode the residue's bottom-locality cone (e.g. NCI Thesaurus
    // `ore_ont_6682.owl`: 110,717 classes, 89k ABox edges, 67 `Or` axioms).
    let mut owned_tbox: Option<Ontology> = None;
    let mut owned_residue: Option<BTreeSet<AxiomId>> = None;
    let mut source_consistency_verified = false;
    if ontology.interner().individual_count() > 0 && abox_free_tbox_taxonomy_safe(ontology) {
        let has_abox = ontology.axioms().any(|(_, ax)| {
            matches!(
                ax,
                Axiom::ClassAssertion(..)
                    | Axiom::ObjectPropertyAssertion(..)
                    | Axiom::NegativeObjectPropertyAssertion(..)
                    | Axiom::DataPropertyAssertion(..)
                    | Axiom::NegativeDataPropertyAssertion(..)
                    | Axiom::SameIndividual(..)
                    | Axiom::DifferentIndividuals(..)
            )
        });
        if has_abox {
            let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
                Ok(session) => session,
                Err(_) => return Ok(None),
            };
            let consistency = match cancel {
                Some(token) => session.check_consistency_with_cancel(token)?,
                None => session.check_consistency(),
            };
            if consistency != crate::reasoner::Consistency::Consistent {
                return Ok(None);
            }
            source_consistency_verified = true;
            let stripped = strip_abox_for_consistent_tbox(ontology);
            let stripped_no_inv_ifp = ifp_roles_without_declared_inverse(&stripped);
            let stripped_vac_dp = vacuous_data_property_axioms(&stripped);
            let stripped_residue: BTreeSet<AxiomId> = stripped
                .axioms()
                .filter(|(id, ax)| {
                    !stripped_vac_dp.contains(id) && !axiom_in_fragment(ax, &stripped_no_inv_ifp)
                })
                .map(|(id, _)| id)
                .collect();
            if stripped_residue.is_empty() {
                return classify_validated_with_cancel(&stripped, cancel).map(Some);
            }
            owned_tbox = Some(stripped);
            owned_residue = Some(stripped_residue);
        }
    }
    if let Some(split_ont) = split_disjunctive_named_equivalences(
        owned_tbox.as_ref().unwrap_or(ontology),
        owned_residue.as_ref().unwrap_or(&residue),
    ) {
        let split_no_inv_ifp = ifp_roles_without_declared_inverse(&split_ont);
        let split_vac_dp = vacuous_data_property_axioms(&split_ont);
        let split_residue: BTreeSet<AxiomId> = split_ont
            .axioms()
            .filter(|(id, ax)| {
                !split_vac_dp.contains(id) && !axiom_in_fragment(ax, &split_no_inv_ifp)
            })
            .map(|(id, _)| id)
            .collect();
        if split_residue.is_empty() {
            if !source_consistency_verified && ontology.interner().individual_count() > 0 {
                let session =
                    match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
                        Ok(session) => session,
                        Err(_) => return Ok(None),
                    };
                let consistency = match cancel {
                    Some(token) => session.check_consistency_with_cancel(token)?,
                    None => session.check_consistency(),
                };
                if consistency != crate::reasoner::Consistency::Consistent {
                    return Ok(None);
                }
            }
            return classify_validated_with_cancel(&split_ont, cancel).map(Some);
        }
        owned_tbox = Some(split_ont);
        owned_residue = Some(split_residue);
    }
    let work_ont: &Ontology = owned_tbox.as_ref().unwrap_or(ontology);
    let work_residue: &BTreeSet<AxiomId> = owned_residue.as_ref().unwrap_or(&residue);

    // DISJUNCTIVE HORN-STRENGTHENING SANDWICH (Theorem 11g, `Track9Frontiers.lean`).
    // When `work_ont` is ABox-free (or ABox-stripped after proving full-source
    // consistency) and every residue axiom is a positive disjunction whose
    // branches individually fit in Horn-SHIF, sandwich `Ent(work_ont)` between
    // the base Horn lower bound and the intersection of deterministic Horn
    // branch strengthenings (classifying 110,717-class NCI Thesaurus
    // `ore_ont_6682.owl` in <1 s).
    let work_is_abox_free =
        source_consistency_verified || (ontology.interner().individual_count() == 0);
    if work_is_abox_free
        && module_cap >= 256
        && let Some(hierarchy) = classify_disjunctive_horn_sandwich_opt_with_cancel(
            ontology,
            work_ont,
            work_residue,
            cancel,
        )?
    {
        return Ok(Some(hierarchy));
    }

    // DIRECTED taint. Reverse reachability through necessary bottom-locality
    // activators is a sound over-approximation of the concepts whose own
    // bottom module can pull residue. Unlike undirected symbol co-occurrence,
    // it does not turn a large one-way named taxonomy into one giant candidate
    // component. The event-driven extractor is exact and visits only axioms
    // whose symbols enter the growing signature. Both stages run before any
    // Horn saturation or matrix work, and both established caps remain
    // fail-closed.
    let candidates = directed_residue_taint_candidates(work_ont, work_residue, n);
    tracing::debug!(
        target: "sroiq::shif",
        work_residue = work_residue.len(),
        directed_candidates = candidates.len(),
        "coupled directed residue taint candidates"
    );
    if candidates.len() > candidate_concept_cap() {
        return Ok(None);
    }
    check_cancel(cancel)?;
    let extractor = IndexedLocalityExtractor::new(work_ont);
    check_cancel(cancel)?;
    let tainted: Vec<(ConceptName, Module)> = candidates
        .par_iter()
        .map(
            |&c| -> Result<Option<(ConceptName, Module)>, crate::cancel::Cancelled> {
                check_cancel(cancel)?;
                let m = extractor.extract(work_ont, c);
                check_cancel(cancel)?;
                Ok((!m.axioms.is_disjoint(work_residue)).then_some((c, m)))
            },
        )
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .flatten()
        .collect();
    check_cancel(cancel)?;

    // UNION the truly-tainted per-concept ⊥-modules into ONE module. This is
    // SOUND + COMPLETE for every tainted concept: the union ⊆ the ontology (so
    // the matrix derives only real entailments) and ⊇ each `⊥-module({c})` (so
    // it preserves each c's subsumers — monotone). Crucially it is the residue's
    // ACTUAL cone (the directed-tainted set), NOT the co-occurrence component —
    // so on a dense ontology it stays small, and ONE matrix handles all tainted
    // concepts (vs one-per-concept, which is redundant when many share a cone).
    let union_axioms: BTreeSet<AxiomId> = tainted
        .iter()
        .flat_map(|(_, m)| m.axioms.iter().copied())
        .collect();

    // COMPLETENESS GUARD. The matrix sees ONLY the union module, so the coupling
    // is complete only if EVERY residue axiom is captured there. Some residue
    // escapes ⊥-locality and is NOT pulled into any concept's ⊥-module:
    //   - `∀R.C` is ⊤-local (`∀R.C` with `R` absent is vacuously ⊤), so a
    //     `C ⊑ ∀R.D` axiom is never pulled ⇒ its (and any reflexive/role
    //     interaction's) consequences would be missed;
    //   - role-only characteristic residue (`Irreflexive`/`Asymmetric`/
    //     `DisjointObjectProperties`) anchors to no concept, so nothing taints —
    //     it can cause GLOBAL inconsistency the per-concept scan never sees.
    // If any residue axiom is absent from the union, DECLINE to the (now
    // complete — see the reflexive-domain probe fix) tableau. Keeps the coupling
    // SOUND + COMPLETE, just narrower: it accelerates residue whose effect
    // ⊥-locality localises (disjunction, cardinality), and defers the rest.
    if !work_residue.iter().all(|id| union_axioms.contains(id)) {
        return Ok(None);
    }
    // residue ⊆ union ∧ residue ≠ ∅ ⇒ the union (hence `tainted`) is non-empty.

    // CAP on the union: if the residue cone spans too much of the ontology, the
    // matrix on it is no cheaper than (and risks worse than) the full tableau —
    // decline so the caller uses the standard path (never worse than today).
    if union_axioms.len() > module_cap {
        return Ok(None);
    }

    // An ABox inconsistency outside the directed-taint union module entails
    // that every public concept is unsatisfiable even though neither `in_frag`'s
    // raw S-map nor the local union module observes the clash. Guard with an
    // exact full-source consistency check whenever the ontology has individuals
    // (zero overhead on pure TBoxes).
    if !source_consistency_verified && ontology.interner().individual_count() > 0 {
        let session = match crate::services::ReasonerSession::from_ontology(ontology.clone()) {
            Ok(session) => session,
            Err(_) => return Ok(None),
        };
        let consistency = match cancel {
            Some(token) => session.check_consistency_with_cancel(token)?,
            None => session.check_consistency(),
        };
        if consistency != crate::reasoner::Consistency::Consistent {
            return Ok(None);
        }
    }

    // shif's saturation must only ever see its OWN fragment (the EL/SHIF engine
    // does not understand residue constructs `∀`/`HasSelf`/`⊔` and can even
    // diverge on them — e.g. `ObjectHasSelf`). Project onto the in-fragment
    // axioms (same interner ⇒ aligned ids); dropping residue is sound (a subset
    // of axioms derives only real entailments; the residue's effect is recovered
    // for tainted concepts below).
    let in_frag = in_fragment_projection_with_cancel(work_ont, cancel)?;
    check_cancel(cancel)?;
    let Some((mut s, mut unsat)) = crate::el::classify_s_map_with_cancel(&in_frag, cancel) else {
        return Err(crate::cancel::Cancelled);
    };
    if s.len() < n {
        s.resize_with(n, FxSet::default);
    }

    // ONE MATRIX run on the re-interned union module (cost O(module), not
    // O(source interner)).
    let union_module = crate::locality::Module {
        axioms: union_axioms,
        signature: Signature::new(),
    };
    let reint = reinterned_module(work_ont, &union_module);
    check_cancel(cancel)?;
    let h = match cancel {
        Some(token) => match classify_with_algo_and_cancel(&reint, ClassifyAlgo::Matrix, token) {
            Ok(hierarchy) => hierarchy,
            Err(crate::reasoner::ReasonerError::Cancelled) => {
                return Err(crate::cancel::Cancelled);
            }
            Err(_) => return Ok(None),
        },
        None => match classify_with_algo(&reint, ClassifyAlgo::Matrix) {
            Ok(hierarchy) => hierarchy,
            Err(_) => return Ok(None),
        },
    };
    let mr = ModuleResult::from_reinterned(&h, reint.interner(), ontology.interner(), n);

    // Overwrite each tainted concept's row from the union module's result. The
    // module preserves every tainted concept's subsumers, so each matrix row is
    // that concept's complete subsumer set (residue-derived AND in-fragment).
    for (c, _) in &tainted {
        check_cancel(cancel)?;
        let ci = c.as_u32() as usize;
        s[ci] = mr.supers.get(c).cloned().unwrap_or_default();
        if mr.unsat.contains(c) {
            unsat.insert(*c);
        } else {
            unsat.swap_remove(c);
        }
    }

    check_cancel(cancel)?;
    Ok(Some(crate::el::build_hierarchy_from_s_map(
        &s, &unsat, ontology,
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn classify(ontology: &Ontology) -> ClassHierarchy {
        super::classify(ontology).expect("valid Horn-SHIF test ontology")
    }
    fn classify_coupled(ontology: &Ontology) -> ClassHierarchy {
        super::classify_coupled(ontology).expect("valid coupled test ontology")
    }
    fn classify_coupled_opt(ontology: &Ontology) -> Option<ClassHierarchy> {
        super::classify_coupled_opt(ontology).expect("valid coupled test ontology")
    }
    use sroiq_syntax::{Concept, ConceptName, Ontology, Role};

    /// The IFP rules copy `S(b)` AT EDGE TIME — this pins the
    /// self-healing invariant that makes the fixpoint
    /// order-independent anyway: the copy always includes the seed
    /// member `b` itself, and `b ∈ S(A)` makes the saturation
    /// re-derive every later consequence of `S(b)` at `A` (CR1/CR3
    /// re-fire from the copied member). Here `C` enters `S(B)` only
    /// AFTER the edge event (intern order A, M, B, C pins the pop
    /// order), yet `A ⊑ C` must still come out. Order-independence is
    /// what licenses the parallel saturation's content differential.
    #[test]
    fn ifp_t1_sees_labels_derived_after_the_edge() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let m = o.interner_mut().intern_concept("M");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let r = o.interner_mut().intern_role("r");
        let q = o.interner_mut().intern_role("q");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::Exists(Role::Atomic(q), Box::new(Concept::named(m))),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(m),
            Concept::Exists(Role::Atomic(r), Box::new(Concept::named(b))),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(q),
        ));
        let (in_frag, total) = shif_horn_fraction(&o);
        assert_eq!((in_frag, total), (5, 5), "fixture must be pure Horn-SHIF");
        let h = classify(&o);
        let same_class = |x: ConceptName, y: ConceptName| {
            h.equivalence_classes
                .iter()
                .any(|cl| cl.contains(&x) && cl.contains(&y))
        };
        // Transitive closure over direct edges + equivalence classes.
        let subsumed = |sub: ConceptName, sup: ConceptName| {
            if same_class(sub, sup) {
                return true;
            }
            let mut seen = std::collections::BTreeSet::new();
            let mut stack = vec![sub];
            while let Some(cur) = stack.pop() {
                if cur == sup || same_class(cur, sup) {
                    return true;
                }
                for &(s2, p2) in &h.direct_subsumptions {
                    if (s2 == cur || same_class(s2, cur)) && seen.insert(p2) {
                        stack.push(p2);
                    }
                }
            }
            false
        };
        // Sanity: the edge-time half already worked.
        assert!(subsumed(a, b), "A ⊑ B must hold (edge-time T1)");
        // The gap: C entered S(B) after the edge event.
        assert!(
            subsumed(a, c),
            "A ⊑ C must hold (post-edge S(B) growth must reach A)"
        );
    }

    #[test]
    fn sparse_inverse_witnesses_in_complex_roles_use_contextual_completion() {
        // Minimized from ORE rank 75. Canonical Horn successors lose the
        // edge-local predecessor identity needed when both directions of an
        // inverse feed recursive chains. Sparse contextual predecessor
        // provenance now carries those identities through the Horn completion.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let base = o.interner_mut().intern_concept("Base");
        let u = o.interner_mut().intern_concept("U");
        let top_type = o.interner_mut().intern_concept("TopType");
        let e = o.interner_mut().intern_concept("E");
        let d = o.interner_mut().intern_concept("D");
        let d_kind = o.interner_mut().intern_concept("DKind");
        let m = o.interner_mut().intern_concept("M");
        let q = o.interner_mut().intern_concept("Q");
        let u_kind = o.interner_mut().intern_concept("UKind");
        let seed = o.interner_mut().intern_concept("Seed");
        let goal = o.interner_mut().intern_concept("Goal");
        let p = o.interner_mut().intern_role("p");
        let r = o.interner_mut().intern_role("r");
        let r_inverse = o.interner_mut().intern_role("rInverse");
        let s = o.interner_mut().intern_role("s");
        let other = o.interner_mut().intern_role("other");

        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(base)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(p), Concept::named(u)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(base),
            Concept::named(top_type),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(e),
            Concept::exists(Role::Atomic(r), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(e),
            Concept::exists(Role::Atomic(s), Concept::named(m)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(m),
            Concept::and([
                Concept::exists(Role::Atomic(other), Concept::named(e)),
                Concept::named(q),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(d_kind),
            Concept::named(u_kind),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(d),
            Concept::and([
                Concept::exists(Role::Atomic(r_inverse), Concept::named(e)),
                Concept::named(d_kind),
            ]),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(u),
            Concept::and([
                Concept::exists(Role::Atomic(r_inverse), Concept::named(seed)),
                Concept::named(u_kind),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(u),
            Concept::exists(Role::Atomic(p), Concept::named(e)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(goal),
            Concept::and([
                Concept::exists(Role::Atomic(s), Concept::named(q)),
                Concept::named(top_type),
            ]),
        ]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r_inverse),
            Role::Atomic(r),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(p), Role::Atomic(r)]),
            Role::Atomic(r),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r), Role::Atomic(p)]),
            Role::Atomic(r),
        ));

        assert_eq!(shif_horn_fraction(&o), (17, 17));
        assert!(horn_completion_safe(&o));
        let completed = super::classify(&o).expect("sparse inverse completion");
        assert!(
            shif_entails(&completed, a, goal),
            "edge-local inverse/transitive completion must recover A ⊑ Goal"
        );
        assert!(
            super::classify_coupled_opt_capped(&o, 1).is_some(),
            "sparse contextual completion must not require exact modules"
        );

        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix classification");
        assert!(shif_entails(&matrix, a, goal));
        let corrected = super::classify_coupled_opt_capped(&o, usize::MAX)
            .expect("unsafe Horn rows should be corrected by exact modules");
        assert!(shif_entails(&corrected, a, goal));
        assert_eq!(corrected.direct_subsumptions, matrix.direct_subsumptions);
        let dispatched = crate::services::classify(&o).expect("fallback classification");
        assert_eq!(dispatched.concepts, matrix.concepts);
        assert_eq!(dispatched.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(dispatched.unsatisfiable, matrix.unsatisfiable);
        assert_eq!(dispatched.equivalence_classes, matrix.equivalence_classes);
        let repaired = classify_horn_projection_rows_diagnostic(&o, &[a])
            .expect("source-local projection repair");
        assert!(
            shif_entails(&repaired, a, goal),
            "the exact A-module must preserve the contextual inverse consequence"
        );

        // Three additional witness-generating complex pairs reach the shared
        // four-pair boundary without disabling contextual provenance.
        for index in 0..3 {
            let noise = o
                .interner_mut()
                .intern_concept(&format!("DenseNoise{index}"));
            let left = o.interner_mut().intern_role(&format!("denseLeft{index}"));
            let right = o.interner_mut().intern_role(&format!("denseRight{index}"));
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(left),
                Role::Atomic(right),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(left), Concept::named(base)),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(right), Concept::named(base)),
            ));
            o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(left)));
        }
        assert!(horn_completion_safe(&o));

        // A fifth active pair pushes the schema over that bound.
        let overflow_noise = o.interner_mut().intern_concept("DenseNoiseOverflow");
        let left = o.interner_mut().intern_role("denseLeftOverflow");
        let right = o.interner_mut().intern_role("denseRightOverflow");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(left),
            Role::Atomic(right),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overflow_noise),
            Concept::exists(Role::Atomic(left), Concept::named(base)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overflow_noise),
            Concept::exists(Role::Atomic(right), Concept::named(base)),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(left)));
        assert!(!horn_completion_safe(&o));
        assert!(super::classify(&o).is_err());
        let dense_production = super::classify_coupled_opt_capped(&o, 1)
            .expect("bounded contextual replay must avoid the exact-module cap");
        let scoped = classify_horn_projection_contextual_rows_diagnostic(&o, &[a])
            .expect("source-scoped contextual projection");
        assert!(
            shif_entails(&scoped, a, goal),
            "dense unrelated inverse pairs must not disable A's scoped contextual proof"
        );
        let probed = classify_horn_projection_probe_contextual_diagnostic(&o)
            .expect("probe-selected contextual projection");
        assert!(
            shif_entails(&probed, a, goal),
            "the first-generation origin/filler probe must retain A's proof source"
        );
        assert_eq!(dense_production.concepts, probed.concepts);
        assert_eq!(
            dense_production.direct_subsumptions,
            probed.direct_subsumptions
        );
        assert_eq!(dense_production.unsatisfiable, probed.unsatisfiable);
        assert_eq!(
            dense_production.equivalence_classes,
            probed.equivalence_classes
        );
        let mut eager_projection = in_fragment_projection(&o);
        refine_projected_union_cases(&mut eager_projection, &o, None)
            .expect("uncancellable union refinement");
        let eager =
            crate::el::classify_validated_with_eager_contextual_completion(&eager_projection);
        assert_eq!(probed.concepts, eager.concepts);
        assert_eq!(probed.direct_subsumptions, eager.direct_subsumptions);
        assert_eq!(probed.unsatisfiable, eager.unsatisfiable);
        assert_eq!(probed.equivalence_classes, eager.equivalence_classes);
        let automatic = classify_horn_projection_auto_contextual_diagnostic(&o)
            .expect("automatically scoped contextual projection");
        assert!(
            shif_entails(&automatic, a, goal),
            "bounded near-miss discovery must retain A's proof support"
        );

        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cancel(&o, a, goal, None)
                .expect("uncancellable exact row"),
            Some(SubsumptionResult::Subsumed),
            "locality must discard unrelated dense inverse pairs and retain the exact positive row"
        );
        let unrelated = o.interner_mut().intern_concept("UnrelatedGoal");
        let mut negative = Ontology::new();
        let negative_sub = negative.interner_mut().intern_concept("NegativeSub");
        let negative_parent = negative.interner_mut().intern_concept("NegativeParent");
        let negative_sup = negative.interner_mut().intern_concept("NegativeSup");
        negative.add_axiom(Axiom::SubClassOf(
            Concept::named(negative_sub),
            Concept::named(negative_parent),
        ));
        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cancel(
                &negative,
                negative_sub,
                negative_sup,
                None,
            )
            .expect("uncancellable exact row"),
            Some(SubsumptionResult::NotSubsumed),
            "an inert local row must certify a missing superclass"
        );
        let cancelled = crate::cancel::CancellationToken::new();
        cancelled.cancel();
        assert!(
            exact_contextual_named_subsumption_opt_with_cancel(
                &negative,
                negative_sub,
                negative_sup,
                Some(&cancelled),
            )
            .is_err(),
            "pre-cancelled local completion must abort before extraction"
        );

        // Pull every otherwise-unrelated dense inverse pair into A's locality
        // module. The active edge-local provenance is now a real premise for
        // the guarded rule family, so the exact row must discover and replay
        // the matched contextual frontier.
        for name in [
            "DenseNoise0",
            "DenseNoise1",
            "DenseNoise2",
            "DenseNoiseOverflow",
        ] {
            let noise = o.interner().get_concept(name).expect("dense noise name");
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(noise)));
        }
        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cancel(&o, a, unrelated, None)
                .expect("uncancellable exact row"),
            Some(SubsumptionResult::NotSubsumed),
            "frontier-closed provenance must certify the active negative row"
        );
        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cancel(&o, a, goal, None)
                .expect("uncancellable exact positive row"),
            Some(SubsumptionResult::Subsumed),
            "frontier-closed provenance must preserve the active inverse/chain consequence"
        );

        let cardinality_role = o.interner_mut().intern_role("cardinalityRole");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([
                Concept::at_least(2, Role::Atomic(cardinality_role), Concept::named(base)),
                Concept::at_most(2, Role::Atomic(cardinality_role), Concept::named(base)),
            ]),
        ));
        let certified = classify_horn_projection_certified_rows_diagnostic(&o)
            .expect("certified row-local contextual projection");
        assert!(
            shif_entails(&certified, a, goal),
            "a certified residue module must retain full local contextual provenance"
        );
    }

    #[test]
    fn exact_contextual_row_admits_local_fillers_without_origins() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let base = o.interner_mut().intern_concept("Base");
        let local_type = o.interner_mut().intern_concept("LocalType");
        let unrelated = o.interner_mut().intern_concept("Unrelated");
        let ranged = o.interner_mut().intern_role("ranged");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(ranged), Concept::named(base)),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(ranged),
            Concept::named(local_type),
        ));

        // Keep five witness-generating inverse pairs in A's bottom-locality
        // module. Their ten inverse roles exceed the sparse contextual bound,
        // so the exact row must exercise source-scoped completion instead of
        // the ordinary safe Horn path.
        for index in 0..5 {
            let noise = o.interner_mut().intern_concept(&format!("Noise{index}"));
            let left = o.interner_mut().intern_role(&format!("left{index}"));
            let right = o.interner_mut().intern_role(&format!("right{index}"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(noise)));
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(left),
                Role::Atomic(right),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(left), Concept::named(base)),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(right), Concept::named(base)),
            ));
            o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(left)));
        }

        let module = crate::locality::extract_module(
            &o,
            Signature::new().with_concept(a).with_concept(unrelated),
        );
        let local = reinterned_module(&o, &module);
        assert!(!horn_completion_safe(&local));
        let local_a = local.interner().get_concept("A").expect("local A");
        let support = contextual_support_roots(&local, &[local_a]);
        let (_, stats) =
            crate::el::classify_validated_with_contextual_sources_and_stats(&local, &support);
        assert_eq!(stats.origin_edges, 0);
        assert_eq!(stats.origins, 0);
        assert_eq!(stats.origin_sources, 0);
        assert_eq!(stats.matched_edges, 0);
        assert!(stats.local_filler_edges > 0);
        assert!(stats.local_fillers > 0);

        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cancel(&o, a, unrelated, None,)
                .expect("uncancellable exact row"),
            Some(SubsumptionResult::NotSubsumed),
            "local fillers with no predecessor origin must not block an exact verdict"
        );
    }

    #[test]
    fn exact_contextual_row_uses_active_frontier_not_support_count() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let unrelated = o.interner_mut().intern_concept("Unrelated");
        let mut path = vec![a];
        for index in 0..70 {
            path.push(o.interner_mut().intern_concept(&format!("Path{index}")));
        }
        let forward = o.interner_mut().intern_role("forward");
        let reverse = o.interner_mut().intern_role("reverse");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(forward),
            Role::Atomic(reverse),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(forward)));
        for pair in path.windows(2) {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(pair[0]),
                Concept::exists(Role::Atomic(forward), Concept::named(pair[1])),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(pair[0]),
                Concept::exists(Role::Atomic(reverse), Concept::named(pair[1])),
            ));
        }

        // Four additional inverse pairs make the module dense enough to take
        // the guarded contextual path. They are connected to A so locality
        // retains them, but they do not create an origin/filler match.
        for index in 0..4 {
            let noise = o.interner_mut().intern_concept(&format!("Noise{index}"));
            let left = o.interner_mut().intern_role(&format!("left{index}"));
            let right = o.interner_mut().intern_role(&format!("right{index}"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(noise)));
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(left),
                Role::Atomic(right),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(left), Concept::named(path[1])),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(right), Concept::named(path[1])),
            ));
            o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(left)));
        }

        let module = crate::locality::extract_module(
            &o,
            Signature::new().with_concept(a).with_concept(unrelated),
        );
        let local = reinterned_module(&o, &module);
        assert!(!horn_completion_safe(&local));
        let local_a = local.interner().get_concept("A").expect("local A");
        let support = contextual_support_roots(&local, &[local_a]);
        assert!(
            support.len() > 64,
            "fixture must exceed the former arbitrary support cap: {}",
            support.len()
        );
        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cancel(&o, a, unrelated, None)
                .expect("uncancellable exact row"),
            Some(SubsumptionResult::NotSubsumed),
            "a large inactive support graph must not prevent a frontier-closed exact verdict"
        );
    }

    #[test]
    fn exact_contextual_module_cache_reuses_full_axiom_key_for_new_target() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let d = o.interner_mut().intern_concept("D");
        let e = o.interner_mut().intern_concept("E");
        let f = o.interner_mut().intern_concept("F");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let cache = std::sync::Mutex::new(ExactContextualModuleCache::default());

        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cache_and_cancel(
                &o,
                a,
                c,
                Some(&cache),
                None,
            )
            .expect("uncancellable first exact row"),
            Some(ExactContextualDecision {
                verdict: SubsumptionResult::NotSubsumed,
                cache_hit: false,
            })
        );
        assert_eq!(cache.lock().unwrap().entries.len(), 1);
        assert_eq!(
            exact_contextual_named_subsumption_opt_with_cache_and_cancel(
                &o,
                a,
                b,
                Some(&cache),
                None,
            )
            .expect("cached positive exact row"),
            Some(ExactContextualDecision {
                verdict: SubsumptionResult::Subsumed,
                cache_hit: true,
            }),
            "the cached hierarchy must answer a positive target introduced by the module axioms"
        );
        assert_eq!(
            cached_exact_contextual_named_subsumption_opt_with_cancel(&o, a, d, &cache, None)
                .expect("cache-only negative exact row"),
            Some(SubsumptionResult::NotSubsumed),
            "a target absent from the cached local interner is an isolated open-world name"
        );
        assert_eq!(
            cached_exact_contextual_named_subsumption_opt_with_cancel(&o, e, f, &cache, None)
                .expect("unrelated cache-only query"),
            None,
            "a query disjoint from every cached module must bypass locality extraction"
        );
        assert_eq!(
            cache.lock().unwrap().entries.len(),
            1,
            "all three signatures extract the same full axiom-ID key"
        );
    }

    #[test]
    fn exact_contextual_module_cache_has_a_fixed_fifo_bound() {
        let mut cache = ExactContextualModuleCache::default();
        for raw in 0..=EXACT_CONTEXTUAL_MODULE_CACHE_CAP {
            cache.insert(
                vec![AxiomId::from_raw(raw as u32)],
                ExactContextualModuleResult::default(),
            );
        }
        assert_eq!(cache.entries.len(), EXACT_CONTEXTUAL_MODULE_CACHE_CAP);
        assert!(
            cache
                .decide(
                    &[AxiomId::from_raw(0)],
                    ConceptName::from_raw(0),
                    ConceptName::from_raw(1)
                )
                .is_none()
        );
        assert!(
            cache
                .decide(
                    &[AxiomId::from_raw(EXACT_CONTEXTUAL_MODULE_CACHE_CAP as u32)],
                    ConceptName::from_raw(0),
                    ConceptName::from_raw(1)
                )
                .is_some()
        );
    }

    #[test]
    fn inverse_and_functional_are_in_fragment_but_disjunction_is_not() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let d = o.interner_mut().intern_concept("D");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        // EL-ish + inverse ∃ + functional + inverse pair: all in-fragment.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Inverse(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        // Disjunction + cardinality: residue.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(d)]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::at_most(2, Role::Atomic(r), Concept::named(b)),
        ));
        let (in_frag, total) = shif_horn_fraction(&o);
        assert_eq!(total, 5);
        // The inverse-∃ GCI is residue too: the saturation's normaliser
        // SKIPS `∃r⁻.B` (el.rs inverse-existential guard), so accepting
        // it in-fragment silently lost subsumptions (evaluation §5.2).
        assert_eq!(
            in_frag, 2,
            "functional + inverse-pair are Horn-SHIF; inverse-∃, ⊔ and ≤2 are residue"
        );
    }

    #[test]
    fn horn_told_seed_derives_non_syntactic_pairs() {
        // A ⊑ ∃r.B, ∃r.B ⊑ C: A ⊑ C is a SEMANTIC consequence the
        // syntactic told extractor cannot see; the saturation seed
        // must surface it (and nothing unsound alongside it).
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(b)),
            Concept::named(c),
        ));
        let (pairs, unsat) = horn_told_seed(&o);
        assert!(
            pairs.contains(&(a, c)),
            "saturation must derive A ⊑ C; got {pairs:?}"
        );
        assert!(!pairs.contains(&(c, a)), "no spurious reverse edge");
        assert!(!pairs.contains(&(a, b)), "A ⊑ B is not entailed");
        assert!(unsat.is_empty());
        let _ = b;
    }

    #[test]
    fn syntactic_inverse_roles_are_residue() {
        // The implemented fragment's `I` is DECLARED inverses
        // (InverseObjectProperties); a syntactic `Role::Inverse` in an
        // engine-consumed position is skipped by the normaliser, so the
        // gate must reject it (evaluation §5.2).
        assert!(!is_role_in_shif(Role::Inverse(
            sroiq_syntax::RoleName::from_raw(0)
        )));
        assert!(!crate::profile::is_role_in_el(Role::Inverse(
            sroiq_syntax::RoleName::from_raw(0)
        )));
    }

    // ---------------------------------------------------------------
    // `shif_matches_matrix` — the soundness gate. Every SHIF rule must
    // produce a hierarchy byte-identical to the tableau matrix. A rule
    // that is unsound shows up as a SPURIOUS subsumption (shif has an
    // edge the matrix doesn't); an incomplete rule shows up as a
    // MISSING one. Both fail this assertion.
    // ---------------------------------------------------------------

    fn assert_shif_matches_matrix(o: &Ontology) {
        let shif = classify(o);
        let matrix = crate::services::classify_with_algo(o, crate::services::ClassifyAlgo::Matrix)
            .expect("matrix classify");
        assert_eq!(
            shif.direct_subsumptions, matrix.direct_subsumptions,
            "direct subsumptions diverge (shif vs matrix)"
        );
        assert_eq!(
            shif.unsatisfiable, matrix.unsatisfiable,
            "unsatisfiable set diverges"
        );
        assert_eq!(
            shif.equivalence_classes, matrix.equivalence_classes,
            "equivalence classes diverge"
        );
    }

    #[test]
    fn functional_merge_matches_matrix() {
        // The GALEN "Intrinsically X ⊑ X" pattern, minimised. Functional
        // super-role `sa` (StatusAttribute) forces the two status
        // successors to be the SAME node, so the intrinsic value
        // (`abnormal`) transfers onto the general-status filler:
        //   sa functional;  hasI ⊑ sa;  hasG ⊑ sa;  abnormal ⊑ nonNormal
        //   (BS ⊓ ∃hasI.nonNormal) ⊑ ∃hasG.nonNormal      [GALEN GCI]
        //   IABS ≡ BS ⊓ ∃hasI.abnormal
        //   ABS  ≡ BS ⊓ ∃hasG.abnormal
        // ⟹ IABS ⊑ ABS (the hasG-successor merges with the hasI-successor,
        //   gaining `abnormal`). Matrix derives it; shif must too.
        let mut o = Ontology::new();
        let bs = o.interner_mut().intern_concept("BS");
        let abn = o.interner_mut().intern_concept("abnormal");
        let nn = o.interner_mut().intern_concept("nonNormal");
        let iabs = o.interner_mut().intern_concept("IABS");
        let abs = o.interner_mut().intern_concept("ABS");
        let has_i = o.interner_mut().intern_role("hasI");
        let has_g = o.interner_mut().intern_role("hasG");
        let sa = o.interner_mut().intern_role("sa");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(sa)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(has_i)),
            Role::Atomic(sa),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(has_g)),
            Role::Atomic(sa),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(abn), Concept::named(nn)));
        // GCI: (BS ⊓ ∃hasI.nonNormal) ⊑ ∃hasG.nonNormal.
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([
                Concept::named(bs),
                Concept::exists(Role::Atomic(has_i), Concept::named(nn)),
            ]),
            Concept::exists(Role::Atomic(has_g), Concept::named(nn)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(iabs),
            Concept::and([
                Concept::named(bs),
                Concept::exists(Role::Atomic(has_i), Concept::named(abn)),
            ]),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(abs),
            Concept::and([
                Concept::named(bs),
                Concept::exists(Role::Atomic(has_g), Concept::named(abn)),
            ]),
        ]));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn inverse_functional_backedge_matches_matrix() {
        // The GALEN `TricuspidValve ⊑ ForamenOvale` pattern, minimised.
        //   isAlphaOf functional;  hasAlpha ≡ isAlphaOf⁻
        //   TV ≡ HeartValve ⊓ ∃hasAlpha.RightAtrium
        //   ForamenOvale ⊑ HeartValve            (necessary-only!)
        //   RightAtrium ⊑ ∃isAlphaOf.ForamenOvale
        // ⟹ TV ⊑ ForamenOvale: TV has a hasAlpha-successor RightAtrium; by the
        //   inverse, RightAtrium has an isAlphaOf-successor TV; RightAtrium also
        //   has an isAlphaOf-successor ForamenOvale (its def); isAlphaOf is
        //   functional, so those coincide ⟹ TV inherits ForamenOvale's label.
        let mut o = Ontology::new();
        let hv = o.interner_mut().intern_concept("HeartValve");
        let ra = o.interner_mut().intern_concept("RightAtrium");
        let fo = o.interner_mut().intern_concept("ForamenOvale");
        let tv = o.interner_mut().intern_concept("TV");
        let has_alpha = o.interner_mut().intern_role("hasAlpha");
        let is_alpha_of = o.interner_mut().intern_role("isAlphaOf");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(is_alpha_of)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(has_alpha),
            Role::Atomic(is_alpha_of),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(tv),
            Concept::and([
                Concept::named(hv),
                Concept::exists(Role::Atomic(has_alpha), Concept::named(ra)),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(Concept::named(fo), Concept::named(hv)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(ra),
            Concept::exists(Role::Atomic(is_alpha_of), Concept::named(fo)),
        ));
        // NOTE: the SROIQ matrix/tableau is itself INCOMPLETE on this
        // inverse-functional pattern (it does not derive TV⊑ForamenOvale —
        // verified, and it's the same sroiq-ET gap Konclude/HermiT expose on
        // GALEN). So we cannot gate against the matrix here; instead assert the
        // HermiT-confirmed entailment directly, plus its DIRECTION (the merge
        // must not be symmetric — ForamenOvale ⋢ TV).
        let shif = classify(&o);
        assert!(
            shif_entails(&shif, tv, fo),
            "shif must derive TV ⊑ ForamenOvale (inverse-functional back-edge merge)"
        );
        assert!(
            !shif_entails(&shif, fo, tv),
            "ForamenOvale ⋢ TV — the back-edge merge must be DIRECTIONAL (sound)"
        );
        assert!(
            shif_entails(&shif, tv, hv),
            "TV ⊑ HeartValve (via ForamenOvale)"
        );
    }

    /// Transitive-closure membership over `h`'s direct subsumptions +
    /// equivalence classes — for asserting specific entailments when the
    /// matrix oracle is itself incomplete on the pattern.
    fn shif_entails(h: &ClassHierarchy, sub: ConceptName, sup: ConceptName) -> bool {
        use std::collections::BTreeSet;
        let mut supers: std::collections::BTreeMap<ConceptName, Vec<ConceptName>> =
            Default::default();
        for &(a, b) in &h.direct_subsumptions {
            supers.entry(a).or_default().push(b);
        }
        for class in &h.equivalence_classes {
            for &a in class {
                for &b in class {
                    if a != b {
                        supers.entry(a).or_default().push(b);
                    }
                }
            }
        }
        let mut seen: BTreeSet<ConceptName> = BTreeSet::new();
        let mut stack = vec![sub];
        while let Some(n) = stack.pop() {
            if n == sup {
                return true;
            }
            if !seen.insert(n) {
                continue;
            }
            if let Some(ss) = supers.get(&n) {
                stack.extend(ss.iter().copied());
            }
        }
        false
    }

    #[test]
    fn contextual_completion_merges_nested_inverse_functional_superrole_sources() {
        let mut o = Ontology::new();
        let anonymous = o.interner_mut().intern_concept("Anonymous");
        let level = o.interner_mut().intern_concept("Level");
        let process_activity = o.interner_mut().intern_concept("ProcessActivity");
        let consciousness = o.interner_mut().intern_concept("Consciousness");
        let active = o.interner_mut().intern_concept("active");
        let root = o.interner_mut().intern_concept("LevelOfConsciousness");
        let has_quantity = o.interner_mut().intern_role("hasQuantity");
        let is_quantity_of = o.interner_mut().intern_role("isQuantityOf");
        let has_absolute_state = o.interner_mut().intern_role("hasAbsoluteState");
        let is_absolute_state_of = o.interner_mut().intern_role("isAbsoluteStateOf");
        let is_state_of = o.interner_mut().intern_role("isStateOf");
        let is_process_activity_of = o.interner_mut().intern_role("isProcessActivityOf");

        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(anonymous),
            Concept::and([
                Concept::exists(Role::Atomic(has_quantity), Concept::named(level)),
                Concept::named(process_activity),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(anonymous),
            Concept::exists(Role::Atomic(has_absolute_state), Concept::named(active)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(root),
            Concept::and([
                Concept::exists(
                    Role::Atomic(is_quantity_of),
                    Concept::and([
                        Concept::exists(
                            Role::Atomic(is_process_activity_of),
                            Concept::named(consciousness),
                        ),
                        Concept::named(process_activity),
                    ]),
                ),
                Concept::named(level),
            ]),
        ]));
        for (left, right) in [
            (has_quantity, is_quantity_of),
            (has_absolute_state, is_absolute_state_of),
        ] {
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(left),
                Role::Atomic(right),
            ));
        }
        for (sub, sup) in [
            (is_quantity_of, is_state_of),
            (is_absolute_state_of, is_state_of),
        ] {
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(sub)),
                Role::Atomic(sup),
            ));
        }
        o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(
            is_state_of,
        )));

        let hierarchy = classify_horn_projection_probe_contextual_diagnostic(&o)
            .expect("the reduced GALEN fragment is a valid Horn-SHIF projection");
        assert!(
            shif_entails(&hierarchy, root, active),
            "the particular ProcessActivity witness has both inverse-state predecessors; \
             inverse functionality therefore identifies the root with active"
        );
        assert!(
            !shif_entails(&hierarchy, active, root),
            "witness-local identity must remain directional at the named taxonomy boundary"
        );
        assert!(
            !shif_entails(&hierarchy, level, active) && !shif_entails(&hierarchy, active, level),
            "canonical filler classes do not denote the same particular witnesses"
        );
    }

    #[test]
    fn contextual_completion_composes_signed_role_view_with_local_transitive_edge() {
        let mut o = Ontology::new();
        let root = o.interner_mut().intern_concept("Root");
        let cavity = o.interner_mut().intern_concept("Cavity");
        let local_cavity = o.interner_mut().intern_concept("LocalCavity");
        let lymph = o.interner_mut().intern_concept("Lymph");
        let goal = o.interner_mut().intern_concept("Goal");
        let inside = o.interner_mut().intern_role("inside");
        let contains = o.interner_mut().intern_role("contains");
        let location_of = o.interner_mut().intern_role("locationOf");
        let has_location = o.interner_mut().intern_role("hasLocation");
        let causal = o.interner_mut().intern_role("causal");
        let locative = o.interner_mut().intern_role("locative");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(root),
            Concept::exists(Role::Atomic(inside), Concept::named(cavity)),
        ));
        // The inverse edge's domain constrains this particular cavity
        // witness. It must not turn every canonical Cavity into LocalCavity.
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(contains),
            Concept::named(local_cavity),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(local_cavity),
            Concept::exists(Role::Atomic(causal), Concept::named(lymph)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(locative), Concept::named(lymph)),
            Concept::named(goal),
        ));
        for (left, right) in [(inside, contains), (location_of, has_location)] {
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(left),
                Role::Atomic(right),
            ));
        }
        for (sub, sup) in [
            (contains, location_of),
            (has_location, locative),
            (causal, locative),
        ] {
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(sub)),
                Role::Atomic(sup),
            ));
        }
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(locative)));

        let hierarchy = classify_horn_projection_probe_contextual_diagnostic(&o)
            .expect("the reduced Chylothorax pattern is a valid Horn-SHIF projection");
        assert!(
            shif_entails(&hierarchy, root, goal),
            "inside(root,cavity) has a same-direction locative view through two inversions; \
             composing it with the cavity-local causal/locative edge entails Root ⊑ Goal"
        );
        assert!(
            !shif_entails(&hierarchy, cavity, local_cavity),
            "the inverse-domain constraint belongs only to the particular cavity witness"
        );
    }

    #[test]
    fn range_forward_matches_matrix() {
        // range(r) ⊑ Rc, A ⊑ ∃r.B, ∃r.Rc ⊑ D  ⟹  A ⊑ D.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let rc = o.interner_mut().intern_concept("Rc");
        let d = o.interner_mut().intern_concept("D");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(r),
            Concept::named(rc),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(rc)),
            Concept::named(d),
        ));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn domain_forward_matches_matrix() {
        // domain(r) ⊑ Dm, A ⊑ ∃r.B  ⟹  A ⊑ Dm.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let dm = o.interner_mut().intern_concept("Dm");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(dm),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn range_via_inverse_matches_matrix() {
        // The sound inverse rule. InverseObjectProperties(r, s),
        // range(s) ⊑ Rc, A ⊑ ∃r.B  ⟹  A ⊑ Rc (A is an s-successor of B).
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let rc = o.interner_mut().intern_concept("Rc");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(s),
            Concept::named(rc),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn cr4_via_inverse_stays_witness_local() {
        // A-r-B and s = inverse(r) give this particular B witness an
        // s-successor in A. Thus exists s.A subClassOf C applies to the
        // witness, and exists r.C subClassOf Goal applies back at A. C must
        // not be published as a superclass of every B instance.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let goal = o.interner_mut().intern_concept("Goal");
        let unrelated = o.interner_mut().intern_concept("Unrelated");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(a)),
            Concept::named(c),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(c)),
            Concept::named(goal),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(unrelated),
            Concept::named(b),
        ));

        let hierarchy = super::classify(&o).expect("Horn-SHIF fixture");
        assert!(shif_entails(&hierarchy, a, goal));
        assert!(!shif_entails(&hierarchy, b, c));
        assert!(!shif_entails(&hierarchy, unrelated, c));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn joint_inverse_labels_reach_local_superrole_view() {
        // Minimized from the last ORE rank-75 family. The End witness gets
        // two labels through the inverse of `develops`; only their conjunction
        // makes it an A. Since `develops subPropertyOf related`, that local A
        // label must satisfy the Goal CR4 rule on the super-role view.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let parent = o.interner_mut().intern_concept("Parent");
        let parent_kind = o.interner_mut().intern_concept("ParentKind");
        let child = o.interner_mut().intern_concept("Child");
        let end = o.interner_mut().intern_concept("End");
        let end_kind = o.interner_mut().intern_concept("EndKind");
        let refined = o.interner_mut().intern_concept("Refined");
        let base = o.interner_mut().intern_concept("Base");
        let goal = o.interner_mut().intern_concept("Goal");
        let part_of = o.interner_mut().intern_role("partOf");
        let generated_by = o.interner_mut().intern_role("generatedBy");
        let develops = o.interner_mut().intern_role("develops");
        let related = o.interner_mut().intern_role("related");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(parent),
            Concept::named(parent_kind),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(child),
            Concept::exists(Role::Atomic(part_of), Concept::named(end)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(end),
            Concept::named(end_kind),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(refined),
            Concept::and([
                Concept::exists(Role::Atomic(generated_by), Concept::named(parent_kind)),
                Concept::named(end_kind),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(refined),
            Concept::named(base),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::and([
                Concept::exists(Role::Atomic(generated_by), Concept::named(parent)),
                Concept::named(base),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(develops), Concept::named(child)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(goal),
            Concept::and([
                Concept::exists(Role::Atomic(related), Concept::named(a)),
                Concept::named(base),
            ]),
        ]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(develops)),
            Role::Atomic(related),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(generated_by),
            Role::Atomic(develops),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(develops)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(develops), Role::Atomic(part_of)]),
            Role::Atomic(develops),
        ));

        let completed = super::classify_validated(&o);
        assert!(shif_entails(&completed, a, goal));
        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix classification");
        assert_eq!(completed.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(completed.equivalence_classes, matrix.equivalence_classes);
        assert_eq!(completed.unsatisfiable, matrix.unsatisfiable);
    }

    #[test]
    fn inverse_range_inherits_partner_superrole_constraints() {
        // A-r-B, r ⊑ p, p ≡ q⁻, q ⊑ t, range(t) ⊑ C. The p edge
        // reverses to q(B,A), which is also t(B,A), so A is in C.
        // SWEET's temporalPartOf/subsetOf/supersetOf/setRelation chain
        // exercises this exact pattern.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let r = o.interner_mut().intern_role("r");
        let p = o.interner_mut().intern_role("p");
        let q = o.interner_mut().intern_role("q");
        let t = o.interner_mut().intern_role("t");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Atomic(p),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(p),
            Role::Atomic(q),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(q)),
            Role::Atomic(t),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(t),
            Concept::named(c),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));

        let hierarchy = super::classify(&o).expect("Horn-SHIF fixture");
        assert!(shif_entails(&hierarchy, a, c));
    }

    #[test]
    fn symmetric_role_is_its_own_inverse_for_range_propagation() {
        // symmetric(r), range(r) ⊑ Rc, A ⊑ ∃r.B. The witness edge
        // A-r-B reverses to B-r-A, so A is also in the range.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let rc = o.interner_mut().intern_concept("Rc");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(r),
            Concept::named(rc),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));

        assert_eq!(shif_horn_fraction(&o), (3, 3));
        assert_shif_matches_matrix(&o);
        assert!(shif_entails(&super::classify(&o).unwrap(), a, rc));
    }

    #[test]
    fn exact_named_universal_fires_when_either_join_side_arrives_last() {
        // The two paths force both incremental directions of
        // `C ⊑ ∀r.D`: an edge that exists before C reaches the source,
        // and a source label that exists before its edge is derived.
        let mut o = Ontology::new();
        let early = o.interner_mut().intern_concept("EarlyEdge");
        let late = o.interner_mut().intern_concept("LateEdge");
        let c = o.interner_mut().intern_concept("C");
        let b = o.interner_mut().intern_concept("B");
        let d = o.interner_mut().intern_concept("D");
        let e = o.interner_mut().intern_concept("E");
        let r = o.interner_mut().intern_role("r");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(early),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(early), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::forall(Role::Atomic(r), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(late), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(d)),
            Concept::named(e),
        ));

        assert_eq!(shif_horn_fraction(&o), (5, 6));
        assert!(super::classify(&o).is_err());
        let h = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("exact matrix classify");
        assert!(shif_entails(&h, early, e));
        assert!(shif_entails(&h, late, e));
    }

    #[test]
    fn named_universal_does_not_globalize_edge_local_filler_type() {
        // A's r-witness is both C and B, but arbitrary C instances need not be
        // B. Completion must keep the universal contribution edge-local rather
        // than publishing the invalid global consequence C ⊑ B.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));

        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(!shif_entails(&matrix, c, b));
        assert_eq!(shif_horn_fraction(&o), (1, 2));
        assert!(super::classify(&o).is_err());
    }

    #[test]
    fn top_object_property_super_axiom_is_a_horn_tautology() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Top,
        ));

        assert!(!crate::builtins::blocks_horn_shif(&o));
        assert_eq!(shif_horn_fraction(&o), (2, 2));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn range_via_super_role_matches_matrix() {
        // range on a SUPER-role must constrain sub-role successors:
        // r ⊑ q, range(q) ⊑ Rc, A ⊑ ∃r.B, ∃r.Rc ⊑ D  ⟹  A ⊑ D.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let rc = o.interner_mut().intern_concept("Rc");
        let d = o.interner_mut().intern_concept("D");
        let r = o.interner_mut().intern_role("r");
        let q = o.interner_mut().intern_role("q");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Atomic(q),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(q),
            Concept::named(rc),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(rc)),
            Concept::named(d),
        ));
        assert_shif_matches_matrix(&o);
    }

    #[test]
    fn pure_el_still_matches_matrix() {
        // No range/domain/inverse → the SHIF additions must be inert.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));
        assert_shif_matches_matrix(&o);
    }

    // -----------------------------------------------------------------
    // Completeness-via-replay regression suite (the "T3" question).
    //
    // The inverse-functional back-edge merge (`fire_inverse_functional_edge`)
    // copies a SNAPSHOT of the forward successor's `S` set on edge-add. A
    // design caveat worried this is incomplete when that successor's label
    // GROWS afterwards (the absent "T3" S-growth trigger). It is NOT: the
    // snapshot always copies the named successor itself (`Z ∈ S(Z)`), recording
    // `recipient ⊑ Z` and re-queuing the recipient, after which CR3 replays all
    // of `Z`'s told existentials — rebuilding identical outgoing edges to the
    // SAME global named successors, so every CR4 / functional-merge /
    // inverse-functional consequence re-fires on the recipient regardless of
    // snapshot timing. (Structural lemma: `S(Z)` is a position-independent
    // function of `Z` — no rule labels a node from its incoming edges in a
    // non-replayable way.) An adversarial fan-out across eight distinct
    // mechanisms found no counterexample; each is pinned below. These guard the
    // property: any future change that copies `S(Z) \ {Z}`, or stops re-queuing
    // the recipient, or otherwise breaks the replay, turns one of these red.
    //
    // Every asserted subsumption is independently sound (hand-verified
    // model-theoretically); the point is that the no-T3 saturation derives it.
    // -----------------------------------------------------------------

    /// CR4 growth on the forward successor after the T2 snapshot. X⊑Z (T2 via
    /// functional `s`, `r≡s⁻`); Z gains G via CR4 (Z→t W, W⊑A, ∃t.A⊑G) AFTER
    /// the snapshot. Recovered because X replays Z⊑∃t.W and the CR4 trigger
    /// enumerates predecessors (incl. X) of the shared successor W.
    #[test]
    fn replay_recovers_cr4_growth_of_forward_successor() {
        let mut o = Ontology::new();
        let x = o.interner_mut().intern_concept("X");
        let b = o.interner_mut().intern_concept("B");
        let z = o.interner_mut().intern_concept("Z");
        let w = o.interner_mut().intern_concept("W");
        let a = o.interner_mut().intern_concept("A");
        let g = o.interner_mut().intern_concept("G");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let t = o.interner_mut().intern_role("t");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(t), Concept::named(w)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(w), Concept::named(a)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(t), Concept::named(a)),
            Concept::named(g),
        ));
        assert!(
            shif_entails(&classify(&o), x, g),
            "X ⊑ G (CR4 growth replayed via X ⊑ Z)"
        );
    }

    /// Nested inverse-functional: the outer forward successor Z is itself the
    /// recipient of a second functional merge (Z→p D, D→t W, `t` functional,
    /// `p≡t⁻`), so S(Z) grows from Z's own position. A inherits Z, replays
    /// Z⊑∃p.D, becomes a co-recipient of the inner merge, and reaches W⊑G.
    #[test]
    fn replay_recovers_nested_inverse_functional() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let z = o.interner_mut().intern_concept("Z");
        let d = o.interner_mut().intern_concept("D");
        let w = o.interner_mut().intern_concept("W");
        let g = o.interner_mut().intern_concept("G");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let p = o.interner_mut().intern_role("p");
        let t = o.interner_mut().intern_role("t");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(p),
            Role::Atomic(t),
        ));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(t)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(p), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(d),
            Concept::exists(Role::Atomic(t), Concept::named(w)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(w), Concept::named(g)));
        assert!(
            shif_entails(&classify(&o), a, g),
            "A ⊑ G (nested inverse-functional replayed)"
        );
    }

    /// Functional-merge soundness guard (a malformed counterexample turned
    /// into a real soundness test). Z has a g1-successor P and a g2-successor Q
    /// (g1,g2 ⊑ functional `h`); the merge of P/Q makes Z's h-successor carry
    /// QL, so `∃g1.QL ⊑ M` fires ⟹ **Z ⊑ M** (genuinely entailed — exercises the
    /// functional merge). BUT X and Z are merely two *forward* s-successors of B
    /// (`B ⊑ ∃s.X`, `B ⊑ ∃s.Z`, `s` functional): that constrains B's successor
    /// (`B ⊑ ∃s.(X⊓Z)`), it does NOT make the named concepts X and Z
    /// subsumption-related. So **X ⋢ M** and **X ⋢ Z** (counter-model: domain
    /// {x₀}, X={x₀}, all else ∅ — every axiom holds vacuously, x₀ ∈ X∖M). A
    /// forward-forward functional merge that leaked into a named subsumption
    /// would be UNSOUND; this pins that it must not. (The `r≡s⁻` axioms are
    /// inert here — X owns no r-edge, so the inverse-functional rule never fires
    /// for X; contrast the recipient-owns-the-back-edge fixtures above.)
    #[test]
    fn functional_merge_does_not_leak_to_co_forward_successor() {
        let mut o = Ontology::new();
        let b = o.interner_mut().intern_concept("B");
        let x = o.interner_mut().intern_concept("X");
        let z = o.interner_mut().intern_concept("Z");
        let p = o.interner_mut().intern_concept("P");
        let q = o.interner_mut().intern_concept("Q");
        let ql = o.interner_mut().intern_concept("QL");
        let m = o.interner_mut().intern_concept("M");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let h = o.interner_mut().intern_role("h");
        let g1 = o.interner_mut().intern_role("g1");
        let g2 = o.interner_mut().intern_role("g2");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(h)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(g1)),
            Role::Atomic(h),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(g2)),
            Role::Atomic(h),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(x)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(g1), Concept::named(p)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(g2), Concept::named(q)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(q), Concept::named(ql)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(g1), Concept::named(ql)),
            Concept::named(m),
        ));
        let h = classify(&o);
        assert!(
            shif_entails(&h, z, m),
            "Z ⊑ M (Z's own functional merge of g1/g2 successors)"
        );
        assert!(
            !shif_entails(&h, x, m),
            "X ⋢ M — co-forward-successor merge must not leak (sound)"
        );
        assert!(
            !shif_entails(&h, x, z),
            "X ⋢ Z — forward-forward merge is not a named subsumption (sound)"
        );
    }

    /// Chain-derived recipient edge: X's r-edge to hub B is built by a role
    /// chain `p∘q⊑r` (X→p M→q B), not a told existential. Z⊑L via Z's own
    /// forward t-structure. Recovered: X⊑Z, then X replays Z's t-existential.
    #[test]
    fn replay_recovers_chain_derived_recipient_edge() {
        let mut o = Ontology::new();
        let x = o.interner_mut().intern_concept("X");
        let m = o.interner_mut().intern_concept("M");
        let bb = o.interner_mut().intern_concept("B");
        let z = o.interner_mut().intern_concept("Z");
        let w = o.interner_mut().intern_concept("W");
        let l = o.interner_mut().intern_concept("L");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let p = o.interner_mut().intern_role("p");
        let q = o.interner_mut().intern_role("q");
        let t = o.interner_mut().intern_role("t");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(p), Role::Atomic(q)]),
            Role::Atomic(r),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(p), Concept::named(m)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(m),
            Concept::exists(Role::Atomic(q), Concept::named(bb)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bb),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(t), Concept::named(w)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(t), Concept::named(w)),
            Concept::named(l),
        ));
        assert!(
            shif_entails(&classify(&o), x, l),
            "X ⊑ L (chain-derived recipient edge replayed)"
        );
    }

    /// Transitivity: two inverse-functional levels (TV⊑FO⊑GO) then a transitive
    /// `t`-chain at the deepest successor (GO→t M1→t P1, ∃t.P1⊑C). Recovered by
    /// replaying the told hasAlpha-edges and GO's told transitive chain.
    #[test]
    fn replay_recovers_transitive_chain_growth() {
        let mut o = Ontology::new();
        let tv = o.interner_mut().intern_concept("TV");
        let ra = o.interner_mut().intern_concept("RA");
        let fo = o.interner_mut().intern_concept("FO");
        let rb = o.interner_mut().intern_concept("RB");
        let go = o.interner_mut().intern_concept("GO");
        let m1 = o.interner_mut().intern_concept("M1");
        let p1 = o.interner_mut().intern_concept("P1");
        let c = o.interner_mut().intern_concept("C");
        let has_alpha = o.interner_mut().intern_role("hasAlpha");
        let is_alpha_of = o.interner_mut().intern_role("isAlphaOf");
        let t = o.interner_mut().intern_role("t");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(is_alpha_of)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(has_alpha),
            Role::Atomic(is_alpha_of),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(t)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(tv),
            Concept::exists(Role::Atomic(has_alpha), Concept::named(ra)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(ra),
            Concept::exists(Role::Atomic(is_alpha_of), Concept::named(fo)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(fo),
            Concept::exists(Role::Atomic(has_alpha), Concept::named(rb)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(rb),
            Concept::exists(Role::Atomic(is_alpha_of), Concept::named(go)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(go),
            Concept::exists(Role::Atomic(t), Concept::named(m1)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(m1),
            Concept::exists(Role::Atomic(t), Concept::named(p1)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(t), Concept::named(p1)),
            Concept::named(c),
        ));
        assert!(
            shif_entails(&classify(&o), tv, c),
            "TV ⊑ C (two inverse-functional levels + transitive chain)"
        );
    }

    /// Super-role functional merge feeding a T2 recipient. Functionality on the
    /// SUPER-role `f`; edges on sub-roles c1,c2. X0⊑Z (T2); Z gains G via the
    /// super-role merge of K/L. Recovered: X0 replays Z's c1/c2 existentials and
    /// `add_r` propagates them to the super-role before the merge fires on X0.
    #[test]
    fn replay_recovers_super_role_functional_merge() {
        let mut o = Ontology::new();
        let x0 = o.interner_mut().intern_concept("X0");
        let b = o.interner_mut().intern_concept("B");
        let z = o.interner_mut().intern_concept("Z");
        let k = o.interner_mut().intern_concept("K");
        let l = o.interner_mut().intern_concept("L");
        let m = o.interner_mut().intern_concept("M");
        let g = o.interner_mut().intern_concept("G");
        let s = o.interner_mut().intern_role("s");
        let r = o.interner_mut().intern_role("r");
        let f = o.interner_mut().intern_role("f");
        let c1 = o.interner_mut().intern_role("c1");
        let c2 = o.interner_mut().intern_role("c2");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(f)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(c1)),
            Role::Atomic(f),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(c2)),
            Role::Atomic(f),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x0),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(c1), Concept::named(k)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(c2), Concept::named(l)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(l), Concept::named(m)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(c1), Concept::named(m)),
            Concept::named(g),
        ));
        assert!(
            shif_entails(&classify(&o), x0, g),
            "X0 ⊑ G (super-role functional merge replayed)"
        );
    }

    /// Directionality probe: recipient x must inherit a label W that Z gains
    /// LATE via an S-growth functional merge (Q⊑M0⊑M, ∃g1.M⊑W). x⊑Z is always
    /// recordable (Z∈S(Z) copied), so the replay reconstructs W.
    #[test]
    fn replay_recovers_directional_late_growth() {
        let mut o = Ontology::new();
        let x = o.interner_mut().intern_concept("x");
        let bb = o.interner_mut().intern_concept("B");
        let z = o.interner_mut().intern_concept("Z");
        let p = o.interner_mut().intern_concept("P");
        let q = o.interner_mut().intern_concept("Q");
        let m0 = o.interner_mut().intern_concept("M0");
        let m = o.interner_mut().intern_concept("M");
        let w = o.interner_mut().intern_concept("W");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let f = o.interner_mut().intern_role("f");
        let g1 = o.interner_mut().intern_role("g1");
        let g2 = o.interner_mut().intern_role("g2");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(r), Concept::named(bb)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bb),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(f)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(g1)),
            Role::Atomic(f),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(g2)),
            Role::Atomic(f),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(g1), Concept::named(p)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(g2), Concept::named(q)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(q), Concept::named(m0)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(m0), Concept::named(m)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(g1), Concept::named(m)),
            Concept::named(w),
        ));
        assert!(
            shif_entails(&classify(&o), x, w),
            "x ⊑ W (directional late growth replayed)"
        );
    }

    /// Multi-hop inverse-functional cascade: X⊑Z (outer T2), Z⊑G (inner T2,
    /// Z→r C→s G). The inner merge grows S(Z) by the named concept G "late"; X
    /// recovers it by replaying Z's told r-existential over the global successor.
    #[test]
    fn replay_recovers_multihop_inverse_functional_cascade() {
        let mut o = Ontology::new();
        let x = o.interner_mut().intern_concept("X");
        let b = o.interner_mut().intern_concept("B");
        let z = o.interner_mut().intern_concept("Z");
        let c = o.interner_mut().intern_concept("C");
        let g = o.interner_mut().intern_concept("G");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(s)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(z)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(z),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(s), Concept::named(g)),
        ));
        assert!(
            shif_entails(&classify(&o), x, g),
            "X ⊑ G (multi-hop inverse-functional cascade replayed)"
        );
    }

    // -----------------------------------------------------------------
    // Stage 4 — residue coupling (`classify_coupled`).
    // -----------------------------------------------------------------

    fn assert_coupled_matches_matrix(o: &Ontology) {
        let coupled = classify_coupled(o);
        let matrix = crate::services::classify_with_algo(o, crate::services::ClassifyAlgo::Matrix)
            .expect("matrix classify");
        assert_eq!(
            coupled.direct_subsumptions, matrix.direct_subsumptions,
            "direct subsumptions diverge (coupled vs matrix)"
        );
        assert_eq!(
            coupled.unsatisfiable, matrix.unsatisfiable,
            "unsat set diverges"
        );
        assert_eq!(
            coupled.equivalence_classes, matrix.equivalence_classes,
            "equiv classes diverge"
        );
    }

    #[test]
    fn coupled_no_residue_equals_shif() {
        // Pure EL ⇒ no residue ⇒ classify_coupled early-returns shif, and both
        // equal the matrix.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let coupled = classify_coupled(&o);
        let shif = classify(&o);
        assert_eq!(coupled.direct_subsumptions, shif.direct_subsumptions);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn inert_residue_certificate_accepts_isolated_disjoint_nominals() {
        let mut o = Ontology::new();
        let enumeration = o.interner_mut().intern_concept("Enumeration");
        let superclass = o.interner_mut().intern_concept("Superclass");
        let first = o.interner_mut().intern_individual("first");
        let second = o.interner_mut().intern_individual("second");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(enumeration),
            Concept::or([Concept::Nominal(first), Concept::Nominal(second)]),
        ]));
        o.add_axiom(Axiom::DifferentIndividuals(vec![first, second]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(enumeration),
            Concept::named(superclass),
        ));

        let report = taxonomy_inert_residue_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.nominal_enumerations, 1);
        assert_eq!(report.different_individual_axioms, 1);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn inert_nominal_residue_requires_full_source_consistency() {
        let mut o = Ontology::new();
        let enumeration = o.interner_mut().intern_concept("Enumeration");
        let individual = o.interner_mut().intern_individual("individual");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(enumeration),
            Concept::Nominal(individual),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(enumeration),
            Concept::Bottom,
        ));

        let report = taxonomy_inert_residue_report(&o);
        assert!(
            report.certified,
            "the syntactic certificate is conditional on consistency"
        );
        assert!(
            classify_coupled_opt(&o).is_none(),
            "the full-source inconsistency check must prevent projection dispatch"
        );
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn inert_residue_certificate_rejects_shared_or_externally_used_nominals() {
        let mut shared = Ontology::new();
        let a = shared.interner_mut().intern_concept("A");
        let b = shared.interner_mut().intern_concept("B");
        let individual = shared.interner_mut().intern_individual("shared");
        shared.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::Nominal(individual),
        ]));
        shared.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(b),
            Concept::Nominal(individual),
        ]));
        let report = taxonomy_inert_residue_report(&shared);
        assert!(!report.certified);
        assert!(!report.nominal_enumerations_disjoint);

        let mut asserted = Ontology::new();
        let enumeration = asserted.interner_mut().intern_concept("Enumeration");
        let asserted_type = asserted.interner_mut().intern_concept("AssertedType");
        let individual = asserted.interner_mut().intern_individual("individual");
        asserted.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(enumeration),
            Concept::Nominal(individual),
        ]));
        asserted.add_axiom(Axiom::ClassAssertion(
            Concept::named(asserted_type),
            individual,
        ));
        let report = taxonomy_inert_residue_report(&asserted);
        assert!(!report.certified);
        assert!(!report.nominal_individuals_isolated);
        assert!(!report.abox_closed);

        let mut dependent = Ontology::new();
        let first_class = dependent.interner_mut().intern_concept("First");
        let second_class = dependent.interner_mut().intern_concept("Second");
        let first = dependent.interner_mut().intern_individual("first");
        let second = dependent.interner_mut().intern_individual("second");
        dependent.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(first_class),
            Concept::Nominal(first),
        ]));
        dependent.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(second_class),
            Concept::Nominal(second),
        ]));
        dependent.add_axiom(Axiom::SubClassOf(
            Concept::named(first_class),
            Concept::named(second_class),
        ));
        let report = taxonomy_inert_residue_report(&dependent);
        assert!(!report.certified);
        assert!(!report.nominal_enumerations_independent);
    }

    #[test]
    fn inert_residue_certificate_accepts_edge_inactive_union_domain() {
        let mut o = Ontology::new();
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let role = o.interner_mut().intern_role("inactive");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(role),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));

        let report = taxonomy_inert_residue_report(&o);
        assert!(report.certified, "{report:#?}");
        assert!(report.union_roles_edge_inactive);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn inert_residue_certificate_accepts_only_edge_inactive_named_universal() {
        let mut inactive = Ontology::new();
        let a = inactive.interner_mut().intern_concept("A");
        let b = inactive.interner_mut().intern_concept("B");
        let role = inactive.interner_mut().intern_role("r");
        inactive.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(role), Concept::named(b)),
        ));
        let report = taxonomy_inert_residue_report(&inactive);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.named_universal_axioms, 1);
        assert!(report.universal_roles_edge_inactive);

        inactive.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(role), Concept::Top),
        ));
        let report = taxonomy_inert_residue_report(&inactive);
        assert!(!report.certified, "{report:#?}");
        assert!(!report.universal_roles_edge_inactive);
        assert!(!report.universal_sources_edge_inactive);

        // A stronger range axiom makes the active universal logically
        // redundant; the exact projection query may certify it safely.
        inactive.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(role),
            Concept::named(b),
        ));
        let report = taxonomy_inert_residue_report(&inactive);
        assert!(report.certified, "{report:#?}");
        assert!(report.named_universals_redundant);

        // Certification is per axiom: an unrelated inactive universal need
        // not itself be redundant when every active universal is redundant.
        let inactive_lhs = inactive.interner_mut().intern_concept("InactiveLhs");
        let inactive_filler = inactive.interner_mut().intern_concept("InactiveFiller");
        let inactive_role = inactive.interner_mut().intern_role("inactiveRole");
        inactive.add_axiom(Axiom::SubClassOf(
            Concept::named(inactive_lhs),
            Concept::forall(Role::Atomic(inactive_role), Concept::named(inactive_filler)),
        ));
        let report = taxonomy_inert_residue_report(&inactive);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.named_universal_source_inactive_axioms, 1);
        assert_eq!(report.named_universal_source_active_axioms, 1);
        assert_eq!(report.named_universal_active_redundant_axioms, 1);
        assert!(report.named_universals_redundant);
    }

    #[test]
    fn inert_universal_certificate_tracks_subclass_and_superrole_edge_flow() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let x = o.interner_mut().intern_concept("X");
        let universal_role = o.interner_mut().intern_role("universal");
        let generating_role = o.interner_mut().intern_role("generating");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(universal_role), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::named(a)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(generating_role), Concept::Top),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(generating_role)),
            Role::Atomic(universal_role),
        ));

        let report = taxonomy_inert_residue_report(&o);
        assert!(!report.certified, "{report:#?}");
        assert!(!report.universal_sources_edge_inactive);
        assert!(!report.named_universals_redundant);
    }

    #[test]
    fn sound_projection_certificate_closes_union_role_with_required_edges() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let common = o.interner_mut().intern_concept("Common");
        let role = o.interner_mut().intern_role("active");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::Top),
        ));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(role),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(left),
            Concept::named(common),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(right),
            Concept::named(common),
        ));

        let report = taxonomy_inert_residue_report(&o);
        assert!(!report.certified);
        assert!(!report.union_roles_edge_inactive);
        let projection_report = sound_projection_certificate_report(&o);
        assert!(projection_report.certified, "{projection_report:#?}");
        assert!(!projection_report.union_roles_edge_inactive);
        assert!(
            projection_report.union_projection.certified_case_closed,
            "{projection_report:#?}"
        );
        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(
            shif_entails(&projection, source, common),
            "the diagnostic union proxy preserves the branches' common consequence"
        );
        assert!(
            shif_entails(&matrix, source, common),
            "the active union domain really changes the named taxonomy"
        );
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn inert_residue_certificate_tracks_subproperty_and_inverse_edge_flow() {
        for inverse in [false, true] {
            let mut o = Ontology::new();
            let source = o.interner_mut().intern_concept("Source");
            let left = o.interner_mut().intern_concept("Left");
            let right = o.interner_mut().intern_concept("Right");
            let residue_role = o.interner_mut().intern_role("residue");
            let generating_role = o.interner_mut().intern_role("generating");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(source),
                Concept::exists(Role::Atomic(generating_role), Concept::Top),
            ));
            o.add_axiom(Axiom::ObjectPropertyDomain(
                Role::Atomic(residue_role),
                Concept::or([Concept::named(left), Concept::named(right)]),
            ));
            if inverse {
                o.add_axiom(Axiom::InverseObjectProperties(
                    Role::Atomic(generating_role),
                    Role::Atomic(residue_role),
                ));
            } else {
                o.add_axiom(Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(Role::Atomic(generating_role)),
                    Role::Atomic(residue_role),
                ));
            }
            let report = taxonomy_inert_residue_report(&o);
            assert!(!report.certified, "inverse={inverse}: {report:#?}");
            assert!(!report.union_roles_edge_inactive);
        }
    }

    #[test]
    fn horn_projection_soundly_lowers_object_has_value_to_private_filler() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let domain = o.interner_mut().intern_concept("Domain");
        let role = o.interner_mut().intern_role("hasValue");
        let value = o.interner_mut().intern_individual("value");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::Nominal(value)),
        ));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(role),
            Concept::named(domain),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, domain));
        assert!(shif_entails(&matrix, source, domain));
    }

    #[test]
    fn horn_projection_accepts_singleton_object_one_of_has_value() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let domain = o.interner_mut().intern_concept("Domain");
        let role = o.interner_mut().intern_role("hasValue");
        let value = o.interner_mut().intern_individual("value");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(
                Role::Atomic(role),
                Concept::Or(vec![Concept::Nominal(value)]),
            ),
        ));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(role),
            Concept::named(domain),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.positive_nominals.has_value_axioms, 1);
        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        assert!(shif_entails(&projection, source, domain));
    }

    #[test]
    fn horn_projection_connects_has_value_to_same_individual_types() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let value_type = o.interner_mut().intern_concept("ValueType");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("hasValue");
        let value = o.interner_mut().intern_individual("value");
        let alias = o.interner_mut().intern_individual("alias");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::Nominal(value)),
        ));
        o.add_axiom(Axiom::SameIndividual(vec![value, alias]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(value_type), alias));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(value_type)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
        let report = positive_nominal_projection_report(&o);
        assert!(report.certified_identity_safe, "{report:#?}");
        assert_eq!(report.seed_individuals, 1);
        assert_eq!(report.connected_individuals, 2);
    }

    #[test]
    fn horn_projection_connects_has_value_through_abox_role_chains() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target_type = o.interner_mut().intern_concept("TargetType");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let first = o.interner_mut().intern_role("first");
        let second = o.interner_mut().intern_role("second");
        let composed = o.interner_mut().intern_role("composed");
        let middle = o.interner_mut().intern_individual("middle");
        let target = o.interner_mut().intern_individual("target");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(first), Concept::Nominal(middle)),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(second),
            middle,
            target,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(target_type), target));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(first), Role::Atomic(second)]),
            Role::Atomic(composed),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(composed), Concept::named(target_type)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
        let report = sound_projection_certificate_report(&o);
        assert_eq!(report.unsupported_residue_axioms, 0, "{report:#?}");
        assert!(report.union_projection.certified_case_closed, "{report:#?}");
        assert!(report.certified, "{report:#?}");
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn nominal_projection_identity_gate_tracks_only_connected_roles() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let unrelated = o.interner_mut().intern_concept("Unrelated");
        let overlap = o.interner_mut().intern_concept("Overlap");
        let connected = o.interner_mut().intern_role("connected");
        let other = o.interner_mut().intern_role("other");
        let value = o.interner_mut().intern_individual("value");
        let other_value = o.interner_mut().intern_individual("otherValue");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(connected), Concept::Nominal(value)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(unrelated),
            Concept::at_most(1, Role::Atomic(other), Concept::Top),
        ));
        let report = positive_nominal_projection_report(&o);
        assert!(report.certified_identity_safe, "{report:#?}");
        assert_eq!(report.connected_identity_role_overlaps, 0);

        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(connected)));
        let report = positive_nominal_projection_report(&o);
        assert!(report.certified_identity_safe, "{report:#?}");
        assert_eq!(report.connected_identity_role_overlaps, 1);
        assert_eq!(report.connected_functional_role_overlaps, 1);
        assert_eq!(report.missing_relevant_distinct_pairs, 0);

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(unrelated),
            Concept::exists(Role::Atomic(connected), Concept::Nominal(other_value)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overlap),
            Concept::named(source),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overlap),
            Concept::named(unrelated),
        ));
        let report = positive_nominal_projection_report(&o);
        assert!(!report.certified_identity_safe, "{report:#?}");
        assert_eq!(report.missing_relevant_distinct_pairs, 1);

        o.add_axiom(Axiom::DifferentIndividuals(vec![value, other_value]));
        let report = positive_nominal_projection_report(&o);
        assert!(report.certified_identity_safe, "{report:#?}");
        assert_eq!(report.relevant_distinct_pairs, 1);
        assert_eq!(report.missing_relevant_distinct_pairs, 0);
        assert_eq!(report.projected_different_individual_axioms, 1);
        assert!(sound_projection_certificate_report(&o).certified);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn cardinality_projection_gate_detects_overlapping_incompatible_bounds() {
        let mut o = Ontology::new();
        let upper = o.interner_mut().intern_concept("Upper");
        let lower = o.interner_mut().intern_concept("Lower");
        let overlap = o.interner_mut().intern_concept("Overlap");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(upper),
            Concept::at_most(1, Role::Atomic(role), Concept::Top),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(lower),
            Concept::at_least(2, Role::Atomic(role), Concept::Top),
        ));
        let report = cardinality_projection_report(&o);
        assert!(report.certified_multiplicity_safe, "{report:#?}");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overlap),
            Concept::named(upper),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overlap),
            Concept::named(lower),
        ));
        let report = cardinality_projection_report(&o);
        assert!(!report.certified_multiplicity_safe, "{report:#?}");
        assert_eq!(report.overlapping_object_generators, 1);

        let filler = o.interner_mut().intern_concept("Filler");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(upper),
            Concept::exists(Role::Atomic(role), Concept::named(filler)),
        ));
        let report = cardinality_projection_report(&o);
        assert!(!report.certified_multiplicity_safe, "{report:#?}");
        assert!(report.overlapping_object_generators >= 2);
    }

    #[test]
    fn cardinality_projection_capacity_admits_bounded_forced_successors() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let filler = o.interner_mut().intern_concept("Filler");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::and([
                Concept::at_least(2, Role::Atomic(role), Concept::named(filler)),
                Concept::at_most(2, Role::Atomic(role), Concept::named(filler)),
            ]),
        ));
        for forced in [left, right] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(bounded),
                Concept::exists(Role::Atomic(role), Concept::named(forced)),
            ));
        }
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(left),
            Concept::named(right),
        ]));

        let report = cardinality_projection_report(&o);
        assert_eq!(report.capacity_safe_object_upper_axioms, 1, "{report:#?}");
        assert_eq!(report.capacity_unsafe_object_upper_axioms, 0, "{report:#?}");
        assert!(report.certified_multiplicity_safe, "{report:#?}");
        assert!(sound_projection_certificate_report(&o).certified);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn cardinality_capacity_saturation_merges_witness_types_row_locally() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let cover = o.interner_mut().intern_concept("Cover");
        let row = o.interner_mut().intern_concept("Row");
        let upper_filler = o.interner_mut().intern_concept("UpperFiller");
        let cover_filler = o.interner_mut().intern_concept("CoverFiller");
        let extra_filler = o.interner_mut().intern_concept("ExtraFiller");
        let goal = o.interner_mut().intern_concept("Goal");
        let role = o.interner_mut().intern_role("r");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cover_filler),
            Concept::named(upper_filler),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(extra_filler),
            Concept::named(upper_filler),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::and([
                Concept::at_least(2, Role::Atomic(role), Concept::named(upper_filler)),
                Concept::at_most(2, Role::Atomic(role), Concept::named(upper_filler)),
            ]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cover),
            Concept::at_least(2, Role::Atomic(role), Concept::named(cover_filler)),
        ));
        for parent in [bounded, cover] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(row),
                Concept::named(parent),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::exists(Role::Atomic(role), Concept::named(extra_filler)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(goal),
            Concept::exists(
                Role::Atomic(role),
                Concept::and([Concept::named(cover_filler), Concept::named(extra_filler)]),
            ),
        ]));

        let mut projection = in_fragment_projection(&o);
        let before = crate::el::classify_validated(&projection);
        assert!(
            !shif_entails(&before, row, goal),
            "plain Horn projection must expose the equality gap"
        );
        let report = refine_projected_cardinality_equalities(&mut projection, &o, None)
            .expect("uncancellable row-local equality refinement");
        assert_eq!(report.object_upper_axioms, 1, "{report:#?}");
        assert!(report.capacity_saturating_rows > 0, "{report:#?}");
        assert!(report.derived_existential_axioms > 0, "{report:#?}");
        let refined = crate::el::classify_validated(&projection);
        assert!(shif_entails(&refined, row, goal));
        let semantic = classify_horn_projection_probe_contextual_diagnostic(&o)
            .expect("semantic in-place equality replay");
        assert!(shif_entails(&semantic, row, goal));

        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix cardinality classification");
        assert!(shif_entails(&matrix, row, goal));
    }

    #[test]
    fn cardinality_equality_refinement_requires_counted_same_direction_witnesses() {
        // A filler that is not known below the qualified upper filler can be
        // realized outside the bounded set, so no merge is forced.
        let mut uncounted = Ontology::new();
        let row = uncounted.interner_mut().intern_concept("Row");
        let upper = uncounted.interner_mut().intern_concept("Upper");
        let extra = uncounted.interner_mut().intern_concept("Extra");
        let role = uncounted.interner_mut().intern_role("r");
        uncounted.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::and([
                Concept::at_least(2, Role::Atomic(role), Concept::named(upper)),
                Concept::at_most(2, Role::Atomic(role), Concept::named(upper)),
                Concept::exists(Role::Atomic(role), Concept::named(extra)),
            ]),
        ));
        let mut projection = in_fragment_projection(&uncounted);
        let report =
            refine_projected_cardinality_equalities(&mut projection, &uncounted, None).unwrap();
        assert_eq!(report.derived_existential_axioms, 0, "{report:#?}");

        // An inverse partner is not a same-direction sub-role. Treating it as
        // one would merge outgoing s-witnesses into an outgoing r-bound.
        let mut inverse = Ontology::new();
        let row = inverse.interner_mut().intern_concept("Row");
        let upper = inverse.interner_mut().intern_concept("Upper");
        let cover = inverse.interner_mut().intern_concept("Cover");
        let extra = inverse.interner_mut().intern_concept("Extra");
        let r = inverse.interner_mut().intern_role("r");
        let s = inverse.interner_mut().intern_role("s");
        for filler in [cover, extra] {
            inverse.add_axiom(Axiom::SubClassOf(
                Concept::named(filler),
                Concept::named(upper),
            ));
        }
        inverse.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        inverse.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::at_most(2, Role::Atomic(r), Concept::named(upper)),
        ));
        inverse.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::at_least(2, Role::Atomic(s), Concept::named(cover)),
        ));
        inverse.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::exists(Role::Atomic(r), Concept::named(extra)),
        ));
        let mut projection = in_fragment_projection(&inverse);
        let report =
            refine_projected_cardinality_equalities(&mut projection, &inverse, None).unwrap();
        assert_eq!(report.capacity_saturating_rows, 0, "{report:#?}");
        assert_eq!(report.derived_existential_axioms, 0, "{report:#?}");
    }

    #[test]
    fn semantic_cardinality_replay_covers_horn_derived_bounded_rows() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let cover = o.interner_mut().intern_concept("Cover");
        let row = o.interner_mut().intern_concept("Row");
        let trigger = o.interner_mut().intern_concept("Trigger");
        let upper_filler = o.interner_mut().intern_concept("UpperFiller");
        let cover_filler = o.interner_mut().intern_concept("CoverFiller");
        let extra_filler = o.interner_mut().intern_concept("ExtraFiller");
        let goal = o.interner_mut().intern_concept("Goal");
        let role = o.interner_mut().intern_role("r");
        let bridge = o.interner_mut().intern_role("bridge");
        for filler in [cover_filler, extra_filler] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(filler),
                Concept::named(upper_filler),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::and([
                Concept::at_least(2, Role::Atomic(role), Concept::named(upper_filler)),
                Concept::at_most(2, Role::Atomic(role), Concept::named(upper_filler)),
            ]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cover),
            Concept::at_least(2, Role::Atomic(role), Concept::named(cover_filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::named(cover),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::exists(Role::Atomic(bridge), Concept::named(trigger)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(bridge), Concept::named(trigger)),
            Concept::named(bounded),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(row),
            Concept::exists(Role::Atomic(role), Concept::named(extra_filler)),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(goal),
            Concept::exists(
                Role::Atomic(role),
                Concept::and([Concept::named(cover_filler), Concept::named(extra_filler)]),
            ),
        ]));

        let mut told_projection = in_fragment_projection(&o);
        let told_report =
            refine_projected_cardinality_equalities(&mut told_projection, &o, None).unwrap();
        let told = crate::el::classify_validated(&told_projection);
        assert!(
            !shif_entails(&told, row, goal),
            "pre-saturation told refinement must expose this coverage gap: {told_report:#?}"
        );

        let semantic = classify_horn_projection_probe_contextual_diagnostic(&o)
            .expect("semantic in-place equality replay");
        assert!(shif_entails(&semantic, row, goal));
        assert!(
            equality_contextual_projection_certified(&o),
            "the empty-model and deterministic equality certificates must admit this TBox"
        );
        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix cardinality classification");
        assert!(shif_entails(&matrix, row, goal));
        let production = classify_coupled_opt_capped(&o, 1)
            .expect("the certified production path must avoid exact modules");
        assert_eq!(production.concepts, matrix.concepts);
        assert_eq!(production.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(production.unsatisfiable, matrix.unsatisfiable);
        assert_eq!(production.equivalence_classes, matrix.equivalence_classes);

        let cancelled = crate::cancel::CancellationToken::new();
        cancelled.cancel();
        assert!(
            classify_coupled_opt_capped_with_cancel(&o, 1, Some(&cancelled)).is_err(),
            "the production equality/contextual path must preserve cancellation"
        );

        o.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::named(row)));
        assert!(
            !empty_named_model_consistency_safe(&o),
            "a non-vacuous top GCI must fail the empty-model certificate"
        );
        assert!(!equality_contextual_projection_certified(&o));
    }

    #[test]
    fn indexed_row_certificate_separates_safe_and_unsafe_cardinality_modules() {
        let mut safe = Ontology::new();
        let bounded = safe.interner_mut().intern_concept("Bounded");
        let filler = safe.interner_mut().intern_concept("Filler");
        let role = safe.interner_mut().intern_role("r");
        safe.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::and([
                Concept::at_least(2, Role::Atomic(role), Concept::named(filler)),
                Concept::at_most(2, Role::Atomic(role), Concept::named(filler)),
            ]),
        ));
        let report = indexed_residue_row_certificate_report(&safe);
        assert!(report.tainted_rows > 0, "{report:#?}");
        assert_eq!(
            report.fully_certified_rows, report.tainted_rows,
            "{report:#?}"
        );
        assert_eq!(report.uncertified_rows, 0, "{report:#?}");

        let left = safe.interner_mut().intern_concept("Left");
        let right = safe.interner_mut().intern_concept("Right");
        for forced in [left, right] {
            safe.add_axiom(Axiom::SubClassOf(
                Concept::named(bounded),
                Concept::exists(Role::Atomic(role), Concept::named(forced)),
            ));
        }
        safe.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::at_most(1, Role::Atomic(role), Concept::Top),
        ));
        let report = indexed_residue_row_certificate_report(&safe);
        assert!(report.uncertified_rows > 0, "{report:#?}");
        assert!(
            report.fully_certified_rows < report.tainted_rows,
            "{report:#?}"
        );
    }

    #[test]
    fn cardinality_projection_capacity_rejects_too_many_distinct_successors() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::at_most(1, Role::Atomic(role), Concept::Top),
        ));
        for forced in [left, right] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(bounded),
                Concept::exists(Role::Atomic(role), Concept::named(forced)),
            ));
        }
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(left),
            Concept::named(right),
        ]));

        let report = cardinality_projection_report(&o);
        assert_eq!(report.capacity_safe_object_upper_axioms, 0, "{report:#?}");
        assert_eq!(report.capacity_unsafe_object_upper_axioms, 1, "{report:#?}");
        assert!(!report.certified_multiplicity_safe, "{report:#?}");
        assert!(!sound_projection_certificate_report(&o).certified);
    }

    #[test]
    fn cardinality_projection_ignores_generators_disjoint_from_qualified_filler() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let counted = o.interner_mut().intern_concept("Counted");
        let outside = o.interner_mut().intern_concept("Outside");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::at_most(0, Role::Atomic(role), Concept::named(counted)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::exists(Role::Atomic(role), Concept::named(outside)),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(counted),
            Concept::named(outside),
        ]));

        let report = cardinality_projection_report(&o);
        assert_eq!(report.max_object_generator_demand, 0, "{report:#?}");
        assert_eq!(report.capacity_safe_object_upper_axioms, 1, "{report:#?}");
        assert!(report.certified_multiplicity_safe, "{report:#?}");
        assert!(sound_projection_certificate_report(&o).certified);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn unrelated_complex_lhs_generator_does_not_block_cardinality_projection() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let guard = o.interner_mut().intern_concept("Guard");
        let filler = o.interner_mut().intern_concept("Filler");
        let bounded_role = o.interner_mut().intern_role("bounded-role");
        let other_role = o.interner_mut().intern_role("other-role");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::at_most(1, Role::Atomic(bounded_role), Concept::Top),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(guard), Concept::named(bounded)]),
            Concept::exists(Role::Atomic(other_role), Concept::named(filler)),
        ));

        let report = cardinality_projection_report(&o);
        assert_eq!(report.unsupported_generator_axioms, 1, "{report:#?}");
        assert_eq!(
            report.relevant_unsupported_generator_axioms, 0,
            "{report:#?}"
        );
        assert!(report.certified_multiplicity_safe, "{report:#?}");

        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(other_role)),
            Role::Atomic(bounded_role),
        ));
        let report = cardinality_projection_report(&o);
        assert_eq!(
            report.relevant_unsupported_generator_axioms, 1,
            "{report:#?}"
        );
        assert!(report.unsupported_generator_lhs_fully_evaluable);
        assert_eq!(
            report.active_relevant_unsupported_generator_rows, 0,
            "{report:#?}"
        );
        assert!(report.equality_refinement_candidate_safe, "{report:#?}");
        assert!(!report.certified_multiplicity_safe, "{report:#?}");

        let active = o.interner_mut().intern_concept("Active");
        for parent in [guard, bounded] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(active),
                Concept::named(parent),
            ));
        }
        let report = cardinality_projection_report(&o);
        assert_eq!(
            report.active_relevant_unsupported_generator_rows, 1,
            "{report:#?}"
        );
        assert!(!report.equality_refinement_candidate_safe, "{report:#?}");
    }

    #[test]
    fn unindexed_complex_lhs_generator_role_fails_closed() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let guard = o.interner_mut().intern_concept("Guard");
        let filler = o.interner_mut().intern_concept("Filler");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::at_most(1, Role::Atomic(role), Concept::Top),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(guard), Concept::named(bounded)]),
            Concept::exists(Role::Inverse(role), Concept::named(filler)),
        ));

        let report = cardinality_projection_report(&o);
        assert_eq!(report.unsupported_generator_axioms, 1, "{report:#?}");
        assert_eq!(
            report.relevant_unsupported_generator_axioms, 1,
            "{report:#?}"
        );
        assert!(!report.certified_multiplicity_safe, "{report:#?}");
    }

    #[test]
    fn nominal_projection_ignores_inactive_abox_upper_bound_role() {
        let mut o = Ontology::new();
        let anchor = o.interner_mut().intern_concept("Anchor");
        let bounded = o.interner_mut().intern_concept("Bounded");
        let link = o.interner_mut().intern_role("link");
        let operand = o.interner_mut().intern_role("operand");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(anchor),
            Concept::exists(Role::Atomic(link), Concept::Nominal(a)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::at_most(2, Role::Atomic(operand), Concept::Top),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(operand), a, b));

        let report = positive_nominal_projection_report(&o);
        assert_eq!(report.connected_nonfunctional_identity_role_overlaps, 1);
        assert_eq!(report.inactive_nonfunctional_identity_role_overlaps, 1);
        assert!(report.certified_identity_safe, "{report:#?}");
        assert!(sound_projection_certificate_report(&o).certified);

        o.add_axiom(Axiom::ClassAssertion(Concept::named(bounded), a));
        let report = positive_nominal_projection_report(&o);
        assert_eq!(report.connected_nonfunctional_identity_role_overlaps, 1);
        assert_eq!(report.inactive_nonfunctional_identity_role_overlaps, 0);
        assert!(!report.certified_identity_safe, "{report:#?}");
    }

    #[test]
    fn data_projection_gate_checks_inherited_literal_ranges() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let sub = o.interner_mut().intern_data_property("sub");
        let sup = o.interner_mut().intern_data_property("sup");
        o.add_axiom(Axiom::SubDataPropertyOf(sub, sup));
        o.add_axiom(Axiom::DataPropertyRange(
            sup,
            sroiq_syntax::datatype::DataRange::Datatype(sroiq_syntax::datatype::Datatype::Integer),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::DataHasValue(sub, sroiq_syntax::datatype::Literal::int_literal("1")),
        ));
        let report = data_projection_report(&o);
        assert!(report.certified_taxonomy_safe, "{report:#?}");
        assert_eq!(report.checked_literal_range_memberships, 2);

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::DataHasValue(
                sub,
                sroiq_syntax::datatype::Literal::string_literal("not-an-integer"),
            ),
        ));
        let report = data_projection_report(&o);
        assert!(!report.certified_taxonomy_safe, "{report:#?}");
        assert_eq!(report.invalid_literal_range_memberships, 1);
    }

    #[test]
    fn data_union_domain_cases_close_named_taxonomy() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let sub_source = o.interner_mut().intern_concept("SubSource");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let common = o.interner_mut().intern_concept("Common");
        let right_only = o.interner_mut().intern_concept("RightOnly");
        let property = o.interner_mut().intern_data_property("p");
        o.add_axiom(Axiom::DataPropertyDomain(
            property,
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::DataHasValue(
                property,
                sroiq_syntax::datatype::Literal::string_literal("value"),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(sub_source),
            Concept::named(source),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(sub_source),
            Concept::named(left),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(right),
            Concept::named(right_only),
        ));
        for branch in [left, right] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(branch),
                Concept::named(common),
            ));
        }

        let report = sound_projection_certificate_report(&o);
        assert_eq!(report.unsupported_residue_axioms, 0, "{report:#?}");
        assert_eq!(report.data_union_domain_axioms, 1);
        assert_eq!(report.union_projection.data_union_domain_axioms, 1);
        assert!(
            report.union_projection.active_candidates >= 2,
            "{report:#?}"
        );
        assert!(report.union_projection.certified_case_closed, "{report:#?}");
        assert!(report.certified, "{report:#?}");
        let coupled = classify_coupled_opt(&o).expect("data union certificate must dispatch");
        assert!(shif_entails(&coupled, source, common));
        assert!(shif_entails(&coupled, sub_source, right));
        assert!(shif_entails(&coupled, sub_source, right_only));
        assert_coupled_matches_matrix(&o);

        let individual = o.interner_mut().intern_individual("individual");
        o.add_axiom(Axiom::DataPropertyAssertion(
            property,
            individual,
            sroiq_syntax::datatype::Literal::string_literal("asserted"),
        ));
        let report = sound_projection_certificate_report(&o);
        assert_eq!(report.union_projection.data_union_domain_assertions, 1);
        assert!(!report.union_projection.certified_case_closed);
        assert!(!report.certified);
    }

    #[test]
    fn union_proxy_closes_all_live_common_consequences_and_dead_branch_singletons() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let common = o.interner_mut().intern_concept("Common");
        let filler = o.interner_mut().intern_concept("Filler");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(r), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(source), Concept::named(left)]),
            Concept::named(common),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(source), Concept::named(right)]),
            Concept::named(common),
        ));
        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        let coupled = classify_coupled_opt(&o).expect("union domain must dispatch");
        assert!(shif_entails(&coupled, source, common));
        assert_coupled_matches_matrix(&o);

        // Now make Left unsatisfiable so only Right is live (live_branch_count == 1).
        o.add_axiom(Axiom::SubClassOf(Concept::named(left), Concept::Bottom));
        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        let coupled = classify_coupled_opt(&o).expect("dead-branch union domain must dispatch");
        assert!(shif_entails(&coupled, source, right));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn union_universal_projects_contravariantly_and_checks_universal_sensitivity() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let filler = o.interner_mut().intern_concept("Filler");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let goal = o.interner_mut().intern_concept("Goal");
        let super_r = o.interner_mut().intern_role("super_r");
        let sub_r = o.interner_mut().intern_role("sub_r");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(sub_r)),
            Role::Atomic(super_r),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(
                Role::Atomic(super_r),
                Concept::or([Concept::named(left), Concept::named(right)]),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(sub_r), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(filler),
            Concept::named(left),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(sub_r), Concept::named(right)),
            Concept::named(goal),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.universals.named_universal_axioms, 1);
        let coupled =
            classify_coupled_opt(&o).expect("contravariant union universal must dispatch");
        assert!(shif_entails(&coupled, source, goal));
        assert_coupled_matches_matrix(&o);

        // Adding transitivity on sub_r makes the unsatisfied union-universal witness
        // composition-sensitive, so the certificate must fail closed.
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(sub_r)));
        let report = sound_projection_certificate_report(&o);
        assert_eq!(report.universals.composition_sensitive_axioms, 1);
        assert!(!report.universals.certified_edge_local_completion);
        assert!(!report.certified);
    }

    #[test]
    fn universal_witness_gate_requires_existing_filler_types() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let filler = o.interner_mut().intern_concept("Filler");
        let target = o.interner_mut().intern_concept("Target");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        let report = universal_witness_projection_report(&o);
        assert!(!report.certified_required_witnesses, "{report:#?}");
        assert_eq!(report.unsatisfied_witness_edges, 1);

        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(role)));
        let report = universal_witness_projection_report(&o);
        assert!(!report.certified_edge_local_completion, "{report:#?}");
        assert_eq!(report.functional_sensitive_axioms, 1);

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(target),
            Concept::named(filler),
        ));
        let report = universal_witness_projection_report(&o);
        assert!(report.certified_required_witnesses, "{report:#?}");
        assert!(report.certified_edge_local_completion, "{report:#?}");
        assert_eq!(report.already_satisfied_witness_edges, 1);
        assert_eq!(report.functional_sensitive_axioms, 0);
    }

    #[test]
    fn universal_witness_gate_certifies_inverse_return_closure() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let filler = o.interner_mut().intern_concept("Filler");
        let returned = o.interner_mut().intern_concept("Returned");
        let role = o.interner_mut().intern_role("r");
        let inverse = o.interner_mut().intern_role("inverse");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(filler),
            Concept::forall(Role::Atomic(inverse), Concept::named(returned)),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(role),
            Role::Atomic(inverse),
        ));

        let report = universal_witness_projection_report(&o);
        assert_eq!(report.inverse_sensitive_axioms, 1, "{report:#?}");
        assert_eq!(report.inverse_sensitive_witnesses, 1, "{report:#?}");
        assert_eq!(report.inverse_return_obligations, 1, "{report:#?}");
        assert_eq!(report.unsatisfied_inverse_return_obligations, 0);
        assert!(report.certified_inverse_return_closure, "{report:#?}");
        assert!(report.certified_edge_local_completion, "{report:#?}");
        assert_coupled_matches_matrix(&o);

        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(inverse)));
        let report = universal_witness_projection_report(&o);
        assert_eq!(report.composition_sensitive_axioms, 1, "{report:#?}");
        assert!(!report.certified_edge_local_completion, "{report:#?}");
    }

    #[test]
    fn universal_witness_gate_closes_semantic_dense_inverse_return() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let filler = o.interner_mut().intern_concept("Filler");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let guard = o.interner_mut().intern_concept("Guard");
        let returned = o.interner_mut().intern_concept("Returned");
        let role = o.interner_mut().intern_role("r");
        let inverse = o.interner_mut().intern_role("inverse");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(filler),
            Concept::named(left),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(filler),
            Concept::named(right),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(left), Concept::named(right)]),
            Concept::named(guard),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(guard),
            Concept::forall(Role::Atomic(inverse), Concept::named(returned)),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(role),
            Role::Atomic(inverse),
        ));
        for index in 0..4 {
            let forward = o.interner_mut().intern_role(&format!("noise{index}"));
            let backward = o
                .interner_mut()
                .intern_role(&format!("noiseInverse{index}"));
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(forward),
                Role::Atomic(backward),
            ));
        }

        let report = universal_witness_projection_report(&o);
        assert_eq!(report.inverse_sensitive_axioms, 1, "{report:#?}");
        assert_eq!(report.inverse_sensitive_witnesses, 1, "{report:#?}");
        assert_eq!(report.inverse_return_obligations, 1, "{report:#?}");
        assert_eq!(report.unsatisfied_inverse_return_obligations, 0);
        assert!(report.certified_inverse_return_closure, "{report:#?}");
        assert!(report.certified_edge_local_completion, "{report:#?}");
        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, returned));
        assert!(shif_entails(&matrix, source, returned));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn universal_witness_gate_rejects_unprojected_inverse_return() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let filler = o.interner_mut().intern_concept("Filler");
        let inner = o.interner_mut().intern_concept("Inner");
        let guard = o.interner_mut().intern_concept("Guard");
        let returned = o.interner_mut().intern_concept("Returned");
        let role = o.interner_mut().intern_role("r");
        let inverse = o.interner_mut().intern_role("inverse");
        let nested = o.interner_mut().intern_role("nested");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(filler),
            Concept::exists(Role::Atomic(nested), Concept::named(inner)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(nested), Concept::named(inner)),
            Concept::named(guard),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(guard),
            Concept::forall(Role::Atomic(inverse), Concept::named(returned)),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(role),
            Role::Atomic(inverse),
        ));
        for index in 0..4 {
            let forward = o.interner_mut().intern_role(&format!("noise{index}"));
            let backward = o
                .interner_mut()
                .intern_role(&format!("noiseInverse{index}"));
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(forward),
                Role::Atomic(backward),
            ));
        }

        let report = universal_witness_projection_report(&o);
        assert_eq!(report.inverse_sensitive_axioms, 1, "{report:#?}");
        assert_eq!(report.inverse_sensitive_witnesses, 1, "{report:#?}");
        assert_eq!(report.inverse_return_obligations, 1, "{report:#?}");
        assert_eq!(report.unsatisfied_inverse_return_obligations, 1);
        assert!(!report.certified_inverse_return_closure, "{report:#?}");
        assert!(!report.certified_edge_local_completion, "{report:#?}");
    }

    #[test]
    fn collective_sound_projection_certificate_dispatches_supported_families() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target_type = o.interner_mut().intern_concept("TargetType");
        let data_domain = o.interner_mut().intern_concept("DataDomain");
        let counted = o.interner_mut().intern_concept("Counted");
        let union = o.interner_mut().intern_concept("Union");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let role = o.interner_mut().intern_role("hasValue");
        let counted_role = o.interner_mut().intern_role("countedRole");
        let inactive_role = o.interner_mut().intern_role("inactiveRole");
        let property = o.interner_mut().intern_data_property("p");
        let value = o.interner_mut().intern_individual("value");
        let other = o.interner_mut().intern_individual("other");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::Nominal(value)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(target_type), value));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(target_type)),
        ));
        o.add_axiom(Axiom::DifferentIndividuals(vec![value, other]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(counted),
            Concept::and([
                Concept::at_least(1, Role::Atomic(counted_role), Concept::Top),
                Concept::at_most(1, Role::Atomic(counted_role), Concept::Top),
            ]),
        ));
        o.add_axiom(Axiom::DataPropertyDomain(
            property,
            Concept::named(data_domain),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::DataHasValue(property, sroiq_syntax::datatype::Literal::int_literal("1")),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(union),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ]));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(inactive_role),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(inactive_role),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.unsupported_residue_axioms, 0);
        assert_eq!(report.union_domain_range_axioms, 2);
        assert!(report.union_roles_edge_inactive);
        assert_coupled_matches_matrix(&o);

        o.add_axiom(Axiom::DataPropertyDomain(
            property,
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));
        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.unsupported_residue_axioms, 0);
        assert_eq!(report.union_projection.data_union_domain_axioms, 1);
    }

    #[test]
    fn collective_projection_closes_enumerated_nominal_common_types() {
        let mut o = Ontology::new();
        let enumeration = o.interner_mut().intern_concept("Enumeration");
        let common = o.interner_mut().intern_concept("Common");
        let source = o.interner_mut().intern_concept("InactiveSource");
        let filler = o.interner_mut().intern_concept("Filler");
        let left = o.interner_mut().intern_individual("left");
        let right = o.interner_mut().intern_individual("right");
        let inactive_role = o.interner_mut().intern_role("inactiveRole");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(enumeration),
            Concept::or([Concept::Nominal(left), Concept::Nominal(right)]),
        ]));
        for individual in [left, right] {
            o.add_axiom(Axiom::ClassAssertion(
                Concept::named(enumeration),
                individual,
            ));
            o.add_axiom(Axiom::ClassAssertion(Concept::named(common), individual));
        }
        o.add_axiom(Axiom::DifferentIndividuals(vec![left, right]));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(inactive_role),
            Concept::or([Concept::named(common), Concept::named(filler)]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(inactive_role), Concept::named(filler)),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.unsupported_residue_axioms, 0);
        assert!(horn_nominal_consistency_projection(&o).is_some());
        let coupled = classify_coupled_opt(&o).expect("collective certificate must dispatch");
        assert!(shif_entails(&coupled, enumeration, common));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn functional_data_has_values_project_distinct_source_tags() {
        let mut o = Ontology::new();
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let overlap = o.interner_mut().intern_concept("Overlap");
        let property = o.interner_mut().intern_data_property("p");
        o.add_axiom(Axiom::FunctionalDataProperty(property));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(left),
            Concept::DataHasValue(
                property,
                sroiq_syntax::datatype::Literal::typed(
                    "true",
                    sroiq_syntax::datatype::Datatype::Boolean,
                ),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(right),
            Concept::DataHasValue(
                property,
                sroiq_syntax::datatype::Literal::typed(
                    "false",
                    sroiq_syntax::datatype::Datatype::Boolean,
                ),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overlap),
            Concept::named(left),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(overlap),
            Concept::named(right),
        ));

        let report = data_projection_report(&o);
        assert!(report.certified_taxonomy_safe, "{report:#?}");
        assert_eq!(report.functional_properties, 1);
        assert_eq!(report.functional_has_value_restrictions, 2);
        assert_eq!(report.functional_distinct_values, 2);
        assert_eq!(report.unsupported_functional_interactions, 0);
        assert!(sound_projection_certificate_report(&o).certified);
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn data_value_equivalence_tags_follow_subproperties() {
        let mut o = Ontology::new();
        let defined = o.interner_mut().intern_concept("DefinedValue");
        let inherited = o.interner_mut().intern_concept("InheritedValue");
        let other = o.interner_mut().intern_concept("OtherValue");
        let upper = o.interner_mut().intern_data_property("upper");
        let lower = o.interner_mut().intern_data_property("lower");
        let value = sroiq_syntax::datatype::Literal::string_literal("value");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(defined),
            Concept::DataHasValue(upper, value.clone()),
        ]));
        o.add_axiom(Axiom::SubDataPropertyOf(lower, upper));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(inherited),
            Concept::DataHasValue(lower, value),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(other),
            Concept::DataHasValue(
                upper,
                sroiq_syntax::datatype::Literal::string_literal("other"),
            ),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        assert_eq!(report.unsupported_residue_axioms, 0);
        let coupled = classify_coupled_opt(&o).expect("data-value certificate must dispatch");
        assert!(shif_entails(&coupled, inherited, defined));
        assert!(!shif_entails(&coupled, other, defined));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn scoped_data_max_one_tags_preserve_distinct_value_clashes() {
        let mut o = Ontology::new();
        let bounded = o.interner_mut().intern_concept("Bounded");
        let left = o.interner_mut().intern_concept("LeftValue");
        let right = o.interner_mut().intern_concept("RightValue");
        let clash = o.interner_mut().intern_concept("Clash");
        let property = o.interner_mut().intern_data_property("p");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bounded),
            Concept::and([
                Concept::DataMinCardinality(
                    1,
                    property,
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    ),
                ),
                Concept::DataMaxCardinality(
                    1,
                    property,
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    ),
                ),
            ]),
        ));
        for (name, value) in [(left, "left"), (right, "right")] {
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(name),
                Concept::DataHasValue(
                    property,
                    sroiq_syntax::datatype::Literal::string_literal(value),
                ),
            ]));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(clash),
                Concept::named(name),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(clash),
            Concept::named(bounded),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.cardinalities.scoped_data_max_one_safe, "{report:#?}");
        assert!(report.certified, "{report:#?}");
        let coupled = classify_coupled_opt(&o).expect("scoped max-one certificate must dispatch");
        assert!(coupled.unsatisfiable.contains(&clash));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn diagnostic_union_proxies_keep_common_role_consequences() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let common = o.interner_mut().intern_concept("Common");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(
                Role::Atomic(role),
                Concept::or([Concept::named(left), Concept::named(right)]),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(left),
            Concept::named(common),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(right),
            Concept::named(common),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(common)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
    }

    #[test]
    fn diagnostic_named_union_uses_semantic_branch_commonality() {
        let mut o = Ontology::new();
        let union = o.interner_mut().intern_concept("Union");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let first = o.interner_mut().intern_concept("First");
        let second = o.interner_mut().intern_concept("Second");
        let consequence = o.interner_mut().intern_concept("Consequence");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(union),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ]));
        for branch in [left, right] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(branch),
                Concept::named(first),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(branch),
                Concept::named(second),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(first), Concept::named(second)]),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        assert!(shif_entails(&projection, union, consequence));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn diagnostic_union_refinement_closes_empty_and_disjoint_witness_branches() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let empty = o.interner_mut().intern_concept("Empty");
        let incompatible = o.interner_mut().intern_concept("Incompatible");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(
                Role::Atomic(role),
                Concept::or([Concept::named(empty), Concept::named(incompatible)]),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(empty), Concept::Bottom));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(target),
            Concept::named(incompatible),
        ]));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        assert!(projection.unsatisfiable.contains(&source));
        assert!(!projection.unsatisfiable.contains(&target));
        let report = union_projection_refinement_report(&o);
        assert!(report.certified_case_closed, "{report:#?}");
        assert_eq!(report.no_compatible_branches, 1);
    }

    #[test]
    fn diagnostic_union_refinement_keeps_the_only_inverse_range_branch() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let source_type = o.interner_mut().intern_concept("SourceType");
        let target = o.interner_mut().intern_concept("Target");
        let empty = o.interner_mut().intern_concept("Empty");
        let incompatible = o.interner_mut().intern_concept("Incompatible");
        let survivor = o.interner_mut().intern_concept("Survivor");
        let role = o.interner_mut().intern_role("part");
        let inverse = o.interner_mut().intern_role("part_of");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::named(source_type),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(role),
            Role::Atomic(inverse),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(inverse),
            Concept::or([
                Concept::named(empty),
                Concept::named(incompatible),
                Concept::named(survivor),
            ]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(empty), Concept::Bottom));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(source_type),
            Concept::named(incompatible),
        ]));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        assert!(shif_entails(&projection, source, survivor));
        let report = union_projection_refinement_report(&o);
        assert!(report.certified_case_closed, "{report:#?}");
        assert_eq!(report.singleton_compatible_branches, 1);
    }

    #[test]
    fn union_projection_report_exactly_closes_multi_survivor_subset() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let first = o.interner_mut().intern_concept("First");
        let second = o.interner_mut().intern_concept("Second");
        let excluded = o.interner_mut().intern_concept("Excluded");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(
                Role::Atomic(role),
                Concept::or([
                    Concept::named(first),
                    Concept::named(second),
                    Concept::named(excluded),
                ]),
            ),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(target),
            Concept::named(excluded),
        ]));

        let report = union_projection_refinement_report(&o);
        assert!(report.certified_case_closed, "{report:#?}");
        assert_eq!(report.active_candidates, 1);
        assert_eq!(report.ambiguous_multiple_branches, 1);
        assert_eq!(report.exact_compatibility_pairs, 2);
        assert_eq!(report.exact_incompatible_pairs, 0);
    }

    #[test]
    fn union_projection_keeps_common_consequence_of_surviving_subset() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let first = o.interner_mut().intern_concept("First");
        let second = o.interner_mut().intern_concept("Second");
        let excluded = o.interner_mut().intern_concept("Excluded");
        let common = o.interner_mut().intern_concept("Common");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(
                Role::Atomic(role),
                Concept::or([
                    Concept::named(first),
                    Concept::named(second),
                    Concept::named(excluded),
                ]),
            ),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(target),
            Concept::named(excluded),
        ]));
        for branch in [first, second] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(branch),
                Concept::named(common),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(common)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&matrix, source, consequence));
        assert!(shif_entails(&projection, source, consequence));
        let report = union_projection_refinement_report(&o);
        assert_eq!(report.exact_compatibility_pairs, 2);
        assert!(report.multiple_branch_common_consequences > 0);
    }

    #[test]
    fn union_projection_report_closes_empty_and_identity_singletons() {
        for identity_singleton in [false, true] {
            let mut o = Ontology::new();
            let source = o.interner_mut().intern_concept("Source");
            let target = o.interner_mut().intern_concept("Target");
            let first = o.interner_mut().intern_concept("First");
            let other = o.interner_mut().intern_concept("Other");
            let role = o.interner_mut().intern_role("r");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(source),
                Concept::exists(Role::Atomic(role), Concept::named(target)),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(source),
                Concept::forall(
                    Role::Atomic(role),
                    Concept::or([
                        Concept::named(if identity_singleton { target } else { first }),
                        Concept::named(other),
                    ]),
                ),
            ));
            if identity_singleton {
                o.add_axiom(Axiom::DisjointClasses(vec![
                    Concept::named(target),
                    Concept::named(other),
                ]));
            } else {
                o.add_axiom(Axiom::SubClassOf(Concept::named(first), Concept::Bottom));
                o.add_axiom(Axiom::SubClassOf(Concept::named(other), Concept::Bottom));
            }

            let report = union_projection_refinement_report(&o);
            assert!(report.certified_case_closed, "{report:#?}");
            assert_eq!(report.ambiguous_multiple_branches, 0);
            if identity_singleton {
                assert_eq!(report.singleton_compatible_branches, 1);
            } else {
                assert_eq!(report.no_compatible_branches, 1);
            }
        }
    }

    #[test]
    fn diagnostic_nominal_range_proxy_keeps_common_individual_types() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let common = o.interner_mut().intern_concept("Common");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("r");
        let left = o.interner_mut().intern_individual("left");
        let right = o.interner_mut().intern_individual("right");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::Top),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(role),
            Concept::or([Concept::Nominal(left), Concept::Nominal(right)]),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(common), left));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(common), right));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(common)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
    }

    #[test]
    fn horn_projection_soundly_weakens_positive_object_cardinality() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let filler = o.interner_mut().intern_concept("Filler");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::at_least(2, Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(filler)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
        assert_eq!(shif_horn_fraction(&o), (1, 2));
    }

    #[test]
    fn horn_projection_keeps_exact_cardinality_lower_bound_but_not_zero_minimum() {
        let mut o = Ontology::new();
        let exact = o.interner_mut().intern_concept("Exact");
        let zero = o.interner_mut().intern_concept("Zero");
        let filler = o.interner_mut().intern_concept("Filler");
        let domain = o.interner_mut().intern_concept("Domain");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(exact),
            Concept::and([
                Concept::at_least(1, Role::Atomic(role), Concept::named(filler)),
                Concept::at_most(1, Role::Atomic(role), Concept::named(filler)),
            ]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(zero),
            Concept::at_least(0, Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(role),
            Concept::named(domain),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        assert!(shif_entails(&projection, exact, domain));
        assert!(!shif_entails(&projection, zero, domain));
    }

    #[test]
    fn horn_projection_materializes_inherited_data_property_domains() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let unrelated = o.interner_mut().intern_concept("Unrelated");
        let domain = o.interner_mut().intern_concept("Domain");
        let property = o.interner_mut().intern_data_property("p");
        let equivalent = o.interner_mut().intern_data_property("q");
        let other = o.interner_mut().intern_data_property("other");
        o.add_axiom(Axiom::EquivalentDataProperties(vec![property, equivalent]));
        o.add_axiom(Axiom::DataPropertyDomain(
            equivalent,
            Concept::named(domain),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::DataHasValue(property, sroiq_syntax::datatype::Literal::int_literal("1")),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(unrelated),
            Concept::DataHasValue(other, sroiq_syntax::datatype::Literal::int_literal("1")),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, domain));
        assert!(shif_entails(&matrix, source, domain));
        assert!(!shif_entails(&projection, unrelated, domain));
    }

    #[test]
    fn horn_projection_keeps_universal_filler_effect_edge_local() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let filler = o.interner_mut().intern_concept("Filler");
        let filler_super = o.interner_mut().intern_concept("FillerSuper");
        let canonical_target = o.interner_mut().intern_concept("CanonicalTarget");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(canonical_target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(filler),
            Concept::named(filler_super),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(filler_super)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
        assert!(!shif_entails(&projection, canonical_target, filler));
        assert!(!shif_entails(&projection, canonical_target, filler_super));
        assert!(!shif_entails(&matrix, canonical_target, filler));
        assert_eq!(shif_horn_fraction(&o), (3, 4));
    }

    #[test]
    fn horn_projection_inherits_universals_to_subroles() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let filler = o.interner_mut().intern_concept("Filler");
        let target = o.interner_mut().intern_concept("Target");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let lower = o.interner_mut().intern_role("lower");
        let upper = o.interner_mut().intern_role("upper");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(lower)),
            Role::Atomic(upper),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(upper), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(lower), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(
                Role::Atomic(lower),
                Concept::and([Concept::named(target), Concept::named(filler)]),
            ),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
        assert!(!shif_entails(&projection, target, filler));
    }

    #[test]
    fn horn_projection_closes_edge_local_universal_conjunctions() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let source_two = o.interner_mut().intern_concept("SourceTwo");
        let filler = o.interner_mut().intern_concept("Filler");
        let target = o.interner_mut().intern_concept("Target");
        let combined = o.interner_mut().intern_concept("Combined");
        let consequence = o.interner_mut().intern_concept("Consequence");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source_two),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source_two),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(filler), Concept::named(target)]),
            Concept::named(combined),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(combined)),
            Concept::named(consequence),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, source, consequence));
        assert!(shif_entails(&matrix, source, consequence));
        assert!(shif_entails(&projection, source_two, consequence));
        assert!(shif_entails(&matrix, source_two, consequence));
        assert!(!shif_entails(&projection, target, filler));
    }

    #[test]
    fn horn_projection_propagates_functional_nominal_clash_through_existentials() {
        // FMA rank-30 core: the particular circumference witness reached from
        // Proximal is both a line and, through the inverse-part domain, a
        // surface. Their functional dimension values are explicitly distinct,
        // so that witness is impossible and emptiness propagates through
        // Proximal and then Facet. Other Circumference instances need not be
        // part witnesses, so the edge-local Surface type must not be published
        // as global taxonomy or make Circumference itself empty.
        let mut o = Ontology::new();
        let line = o.interner_mut().intern_concept("Line");
        let surface = o.interner_mut().intern_concept("Surface");
        let circumference = o.interner_mut().intern_concept("Circumference");
        let proximal = o.interner_mut().intern_concept("Proximal");
        let facet = o.interner_mut().intern_concept("Facet");
        let part = o.interner_mut().intern_role("part");
        let part_of = o.interner_mut().intern_role("part_of");
        let dimension = o.interner_mut().intern_role("dimension");
        let d1 = o.interner_mut().intern_individual("d1");
        let d2 = o.interner_mut().intern_individual("d2");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(dimension)));
        o.add_axiom(Axiom::DifferentIndividuals(vec![d1, d2]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(line),
            Concept::exists(Role::Atomic(dimension), Concept::nominal(d1)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(surface),
            Concept::exists(Role::Atomic(dimension), Concept::nominal(d2)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(circumference),
            Concept::named(line),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(part),
            Role::Atomic(part_of),
        ));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(part_of),
            Concept::named(surface),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(proximal),
            Concept::exists(Role::Atomic(part), Concept::named(circumference)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(facet),
            Concept::exists(Role::Atomic(part_of), Concept::named(proximal)),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        assert!(shif_entails(&projection, circumference, line));
        assert!(!shif_entails(&projection, circumference, surface));
        assert!(!projection.unsatisfiable.contains(&circumference));
        assert!(projection.unsatisfiable.contains(&proximal));
        assert!(projection.unsatisfiable.contains(&facet));
    }

    #[test]
    fn horn_projection_propagates_edge_local_universal_clashes() {
        let mut o = Ontology::new();
        let source = o.interner_mut().intern_concept("Source");
        let filler = o.interner_mut().intern_concept("Filler");
        let target = o.interner_mut().intern_concept("Target");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::forall(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(target)),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(filler),
            Concept::named(target),
        ]));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(projection.unsatisfiable.contains(&source));
        assert!(matrix.unsatisfiable.contains(&source));
        assert!(!projection.unsatisfiable.contains(&target));
    }

    #[test]
    fn horn_projection_soundly_lowers_named_union_branches() {
        let mut o = Ontology::new();
        let union = o.interner_mut().intern_concept("Union");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let superclass = o.interner_mut().intern_concept("Superclass");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(union),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(union),
            Concept::named(superclass),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        for branch in [left, right] {
            assert!(shif_entails(&projection, branch, union));
            assert!(shif_entails(&projection, branch, superclass));
            assert!(shif_entails(&matrix, branch, superclass));
        }
        assert!(!shif_entails(&projection, union, left));
        assert!(!shif_entails(&projection, union, right));
    }

    #[test]
    fn horn_projection_materializes_only_common_named_union_supers() {
        let mut o = Ontology::new();
        let union = o.interner_mut().intern_concept("Union");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let common = o.interner_mut().intern_concept("Common");
        let left_only = o.interner_mut().intern_concept("LeftOnly");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(union),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(left),
            Concept::named(common),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(right),
            Concept::named(common),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(left),
            Concept::named(left_only),
        ));

        let projection = classify_horn_projection_diagnostic(&o).expect("projection");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(shif_entails(&projection, union, common));
        assert!(shif_entails(&matrix, union, common));
        assert!(!shif_entails(&projection, union, left_only));
        assert!(!shif_entails(&matrix, union, left_only));
    }

    #[test]
    fn coupled_disjunction_partial_matches_matrix() {
        // Partial SHIF: an EL bulk (untainted → shif) + a disjunction residue
        // (tainted → matrix-on-module). X ⊑ (Y ⊔ Z), Y ⊑ W, Z ⊑ W ⟹ X ⊑ W —
        // genuinely needs the tableau's case split. The EL bulk A⊑B⊑C is
        // residue-free and served from shif. Coupled must equal the matrix.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let x = o.interner_mut().intern_concept("X");
        let y = o.interner_mut().intern_concept("Y");
        let z = o.interner_mut().intern_concept("Z");
        let w = o.interner_mut().intern_concept("W");
        // EL bulk (residue-free).
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        // Disjunction residue.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::or([Concept::named(y), Concept::named(z)]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(w)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(z), Concept::named(w)));
        assert_coupled_matches_matrix(&o);
        let coupled = classify_coupled(&o);
        assert!(
            shif_entails(&coupled, x, w),
            "X ⊑ W via disjunction (tainted → tableau)"
        );
        assert!(
            shif_entails(&coupled, a, c),
            "A ⊑ C via EL bulk (untainted → shif)"
        );
    }

    /// Cancellation after the directed-taint scan must abort parallel module
    /// extraction without publishing a partial hierarchy. The stateless
    /// coupling remains retryable and produces the uncancelled result exactly.
    #[test]
    fn coupled_cancellation_during_module_extraction_is_retryable() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let x = o.interner_mut().intern_concept("X");
        let y = o.interner_mut().intern_concept("Y");
        let z = o.interner_mut().intern_concept("Z");
        let w = o.interner_mut().intern_concept("W");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::or([Concept::named(y), Concept::named(z)]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(w)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(z), Concept::named(w)));

        // Check 1: entry; check 2: after the residue/global scan; check 3:
        // first parallel per-concept module task, which trips this token.
        let cancel = crate::cancel::CancellationToken::after_checks(2);
        let cancelled = classify_coupled_validated_opt_with_cancel(&o, Some(&cancel));
        assert!(matches!(cancelled, Err(crate::cancel::Cancelled)));

        let expected = classify_coupled_validated_opt(&o).expect("coupling accepted");
        let actual = classify_coupled_validated_opt_with_cancel(
            &o,
            Some(&crate::cancel::CancellationToken::new()),
        )
        .expect("fresh token")
        .expect("coupling accepted after retry");
        assert_eq!(actual.concepts, expected.concepts);
        assert_eq!(actual.direct_subsumptions, expected.direct_subsumptions);
        assert_eq!(actual.unsatisfiable, expected.unsatisfiable);
        assert_eq!(actual.equivalence_classes, expected.equivalence_classes);
    }

    #[test]
    fn coupled_cardinality_clash_unsat_matches_matrix() {
        // A qualified-cardinality clash makes a concept unsatisfiable; that is
        // residue, so the concept is tainted and routed to the matrix. The EL
        // bulk stays on shif. Coupled must match the matrix on the unsat set.
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_concept("P");
        let q = o.interner_mut().intern_concept("Q");
        let bad = o.interner_mut().intern_concept("Bad");
        let r = o.interner_mut().intern_role("r");
        // EL bulk.
        o.add_axiom(Axiom::SubClassOf(Concept::named(p), Concept::named(q)));
        // Residue: Bad ⊑ (≥1 r.⊤) ⊓ (≤0 r.⊤) ⟹ Bad ⊑ ⊥.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bad),
            Concept::at_least(1, Role::Atomic(r), Concept::Top),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bad),
            Concept::at_most(0, Role::Atomic(r), Concept::Top),
        ));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn coupled_residue_unsat_propagates_to_in_fragment_subclass() {
        // Global-inconsistency corner case: an IN-FRAGMENT subclass edge A ⊑ B
        // where B is made unsatisfiable ONLY by a residue cardinality clash
        // (B ⊑ ≥2 r.⊤ ⊓ ≤1 r.⊤ ⟹ B ⊑ ⊥). A is in-fragment but TAINTED — its
        // ⊥-module must pull B's residue axioms — so the coupling marks BOTH A
        // and B unsat. Verifies the taint scan + ⊥-module reach the
        // inconsistency-causing residue from a transitively-affected concept.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::at_least(2, Role::Atomic(r), Concept::Top),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::at_most(1, Role::Atomic(r), Concept::Top),
        ));
        assert_coupled_matches_matrix(&o);
        let h = classify_coupled(&o);
        assert!(
            h.unsatisfiable.contains(&b),
            "B ⊑ ⊥ (residue cardinality clash)"
        );
        assert!(
            h.unsatisfiable.contains(&a),
            "A ⊑ B ⊑ ⊥ — residue unsat propagates to tainted in-fragment subclass"
        );
    }

    #[test]
    fn coupled_declines_when_module_exceeds_cap() {
        // The module-size cap protects against residue wired to a hub concept
        // (large ⊥-module → matrix-on-module can OOM). With a tiny cap the
        // coupling DECLINES (returns None) so the caller falls through to the
        // standard classifier; the eager `classify_coupled` still returns the
        // correct (matrix-equal) result via its fallback. With a generous cap it
        // couples (Some).
        let mut o = Ontology::new();
        let x = o.interner_mut().intern_concept("X");
        let y = o.interner_mut().intern_concept("Y");
        let z = o.interner_mut().intern_concept("Z");
        let w = o.interner_mut().intern_concept("W");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::or([Concept::named(y), Concept::named(z)]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(w)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(z), Concept::named(w)));
        assert!(
            super::classify_coupled_opt_capped(&o, 1).is_none(),
            "module exceeds cap=1 ⇒ coupling declines (fall through)"
        );
        assert!(
            super::classify_coupled_opt_capped(&o, 1000).is_some(),
            "small module under cap ⇒ coupling proceeds"
        );
        // The eager wrapper is correct regardless of the cap (here it couples).
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn coupling_admission_uses_directional_candidates_and_retains_union_cap() {
        let mut o = Ontology::new();
        let concepts: Vec<_> = (0..=super::candidate_concept_cap())
            .map(|i| o.interner_mut().intern_concept(&format!("C{i}")))
            .collect();
        for pair in concepts.windows(2) {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(pair[0]),
                Concept::named(pair[1]),
            ));
        }
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        // Use a genuinely unsupported disjunctive cover. Named union
        // equivalences now have their own collective projection certificate
        // and would intentionally bypass locality altogether.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(concepts[concepts.len() / 2]),
            Concept::or([Concept::named(left), Concept::named(right)]),
        ));

        let report = super::coupling_admission_report(&o).expect("admission report");
        assert!(report.candidate_concepts > report.candidate_concept_cap);
        assert!(report.candidate_cap_exceeded);
        assert!(
            report.directed_candidate_concepts <= report.candidate_concept_cap,
            "the directional prefilter should avoid the undirected component: {report:#?}"
        );
        assert!(!report.directed_candidate_cap_exceeded);
        assert!(!report.admitted);
        assert!(report.tainted_concepts > 0);
        assert!(
            report.union_axioms > report.module_axiom_cap,
            "the independent union cap must still make this dense cone decline: {report:#?}"
        );
    }

    #[test]
    fn indexed_locality_matches_scan_and_directed_taint_is_conservative() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let d = o.interner_mut().intern_concept("D");
        let e = o.interner_mut().intern_concept("E");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(b),
            Concept::and([
                Concept::named(c),
                Concept::exists(Role::Atomic(r), Concept::named(d)),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_least(2, Role::Atomic(r), Concept::named(e)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_most(1, Role::Atomic(r), Concept::named(e)),
        ));
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r)));

        let index = super::IndexedLocalityExtractor::new(&o);
        let no_inverse_ifp = super::ifp_roles_without_declared_inverse(&o);
        let residue: BTreeSet<AxiomId> = o
            .axioms()
            .filter(|(_, axiom)| !super::axiom_in_fragment(axiom, &no_inverse_ifp))
            .map(|(id, _)| id)
            .collect();
        let directed: FxSet<ConceptName> =
            super::directed_residue_taint_candidates(&o, &residue, o.interner().concept_count())
                .into_iter()
                .collect();
        for concept in [a, b, c, d, e] {
            let scanned = extract_module(&o, Signature::new().with_concept(concept));
            let indexed = index.extract(&o, concept);
            assert_eq!(
                indexed.axioms, scanned.axioms,
                "module mismatch for {concept:?}"
            );
            if !scanned.axioms.is_disjoint(&residue) {
                assert!(
                    directed.contains(&concept),
                    "directed prefilter omitted a truly tainted concept"
                );
            }
        }
    }

    #[test]
    fn matrix_derives_reflexive_domain_disjoint_unsat() {
        // Regression for the probe-node reflexive fix. reflexive(r) ⟹ every node
        // (incl. a fresh SAT-probe node) has r(x,x) ⟹ ⊤ ⊑ domain(r) = Person;
        // Person ⊓ Building disjoint ⟹ Building ⊑ ⊥. Before the fix the matrix's
        // Building-SAT probe got no self-loop and reported Building satisfiable.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let building = o.interner_mut().intern_concept("Building");
        let r = o.interner_mut().intern_role("knows");
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(person),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(person),
            Concept::named(building),
        ]));
        let h = crate::services::classify_with_algo(&o, crate::services::ClassifyAlgo::Matrix)
            .expect("matrix classify");
        assert!(
            h.unsatisfiable.contains(&building),
            "matrix must derive Building ⊑ ⊥ via reflexive→domain→disjoint (probe self-loop)"
        );
    }

    #[test]
    fn coupled_projects_active_forall_residue_after_reflexive_retention() {
        // Reflexivity makes the edge-local witness identical to its source.
        // The universal completion must therefore publish the filler on that
        // source row, and the collective certificate can avoid the tableau.
        let mut o = Ontology::new();
        let lover = o.interner_mut().intern_concept("Lover");
        let reflective = o.interner_mut().intern_concept("Reflective");
        let loves = o.interner_mut().intern_role("loves");
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(loves)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(lover),
            Concept::forall(Role::Atomic(loves), Concept::named(reflective)),
        ));
        let report = coupling_admission_report(&o).expect("admission report");
        assert!(!report.taxonomy_inert_residue.certified, "{report:#?}");
        let matrix =
            crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix).expect("matrix classify");
        assert!(
            shif_entails(&matrix, lover, reflective),
            "exact matrix must derive Lover ⊑ Reflective"
        );
        assert!(report.sound_projection_certified, "{report:#?}");
        assert!(classify_coupled_opt(&o).is_some());
        let h = classify_coupled(&o);
        assert!(
            shif_entails(&h, lover, reflective),
            "Lover ⊑ Reflective (∀ + reflexive)"
        );
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn named_negative_subclass_lowers_exactly_to_disjointness() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let d = o.interner_mut().intern_concept("D");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::Not(Box::new(Concept::named(b))),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(a)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(a)));

        let report = sound_projection_certificate_report(&o);
        assert_eq!(report.residue_axioms, 1);
        assert_eq!(report.supported_residue_axioms, 1);
        assert!(report.certified, "{report:#?}");

        let projection = in_fragment_projection(&o);
        assert!(projection.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::DisjointClasses(parts)
                if parts == &vec![Concept::named(a), Concept::named(b)]
        )));
        let corrected =
            classify_coupled_opt(&o).expect("lossless negative-class lowering must dispatch");
        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix classification");
        assert!(corrected.unsatisfiable.contains(&c));
        assert!(!corrected.unsatisfiable.contains(&d));
        assert_eq!(corrected.concepts, matrix.concepts);
        assert_eq!(corrected.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(corrected.unsatisfiable, matrix.unsatisfiable);
        assert_eq!(corrected.equivalence_classes, matrix.equivalence_classes);

        let mut complex = Ontology::new();
        let a = complex.interner_mut().intern_concept("A");
        let b = complex.interner_mut().intern_concept("B");
        let c = complex.interner_mut().intern_concept("C");
        complex.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(c)]),
            Concept::Not(Box::new(Concept::named(b))),
        ));
        assert!(
            !sound_projection_certificate_report(&complex).certified,
            "non-atomic negative GCIs must remain fail-closed"
        );
    }

    #[test]
    fn small_complex_sources_classify_from_exact_local_rows() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let d = o.interner_mut().intern_concept("D");
        let x = o.interner_mut().intern_concept("X");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(role), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(role), Concept::named(c)),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b),
            Concept::named(c),
        ]));
        o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(b)));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(x),
            Concept::and([Concept::named(b), Concept::Not(Box::new(Concept::named(c)))]),
        ]));

        assert!(
            !sound_projection_certificate_report(&o).certified,
            "the unsatisfied active universal must require exact rows"
        );
        assert!(
            classify_exact_local_rows_opt_with_cancel(&o, 0, None)
                .expect("uncancellable")
                .is_none(),
            "the per-module axiom cap must remain fail-closed"
        );
        let corrected = classify_exact_local_rows_opt_with_cancel(&o, 256, None)
            .expect("uncancellable")
            .expect("small exact modules should be admitted");
        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix classification");
        assert!(corrected.unsatisfiable.contains(&a));
        assert!(!corrected.unsatisfiable.contains(&d));
        assert_eq!(corrected.concepts, matrix.concepts);
        assert_eq!(corrected.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(corrected.unsatisfiable, matrix.unsatisfiable);
        assert_eq!(corrected.equivalence_classes, matrix.equivalence_classes);

        let dispatched = classify_coupled_opt(&o).expect("exact local rows should dispatch");
        assert_eq!(dispatched.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(dispatched.unsatisfiable, matrix.unsatisfiable);
    }

    #[test]
    fn named_complex_equivalence_keeps_only_sound_forward_conjuncts() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::Not(Box::new(Concept::named(c)))]),
        ]));

        let projection = in_fragment_projection(&o);
        assert!(projection.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::SubClassOf(Concept::Named(left), Concept::Named(right))
                if *left == a && *right == b
        )));
        assert!(projection.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::DisjointClasses(parts)
                if parts == &vec![Concept::named(a), Concept::named(c)]
        )));
        assert!(!projection.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::SubClassOf(Concept::Named(left), Concept::Named(right))
                if *left == b && *right == a
        )));
    }

    #[test]
    fn named_definition_dominance_and_existential_union_reverse_are_projected() {
        let mut o = Ontology::new();
        let narrow = o.interner_mut().intern_concept("Narrow");
        let broad = o.interner_mut().intern_concept("Broad");
        let source = o.interner_mut().intern_concept("Source");
        let target = o.interner_mut().intern_concept("Target");
        let filler = o.interner_mut().intern_concept("Filler");
        let left = o.interner_mut().intern_concept("Left");
        let right = o.interner_mut().intern_concept("Right");
        let union_name = o.interner_mut().intern_concept("UnionName");
        let role = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(narrow),
            Concept::named(broad),
        ));
        let shared = Concept::forall(Role::Atomic(role), Concept::named(filler));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(source),
            Concept::and([Concept::named(narrow), shared.clone()]),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(target),
            Concept::and([Concept::named(broad), shared]),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(union_name),
            Concept::exists(
                Role::Atomic(role),
                Concept::or([Concept::named(left), Concept::named(right)]),
            ),
        ]));

        let projection = in_fragment_projection(&o);
        assert!(projection.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup))
                if *sub == source && *sup == target
        )));
        assert!(!projection.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup))
                if *sub == target && *sup == source
        )));
        for branch in [left, right] {
            assert!(projection.axioms().any(|(_, axiom)| matches!(
                axiom,
                Axiom::SubClassOf(Concept::Exists(projected_role, projected_filler), Concept::Named(name))
                    if *projected_role == Role::Atomic(role)
                        && projected_filler.as_ref() == &Concept::named(branch)
                        && *name == union_name
            )));
        }
    }

    #[test]
    fn inverse_universal_return_projects_source_type() {
        fn ontology(
            with_return: bool,
            with_preservation: bool,
        ) -> (Ontology, ConceptName, ConceptName) {
            let mut o = Ontology::new();
            let a = o.interner_mut().intern_concept("A");
            let d = o.interner_mut().intern_concept("D");
            let parent = o.interner_mut().intern_concept("Parent");
            let filler = o.interner_mut().intern_concept("Filler");
            let r = o.interner_mut().intern_role("r");
            let back = o.interner_mut().intern_role("back");
            let preserving = o.interner_mut().intern_role("preserving");
            let q = o.interner_mut().intern_role("q");

            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(a),
                Concept::exists(
                    Role::Atomic(r),
                    Concept::exists(Role::Atomic(q), Concept::named(filler)),
                ),
            ]));
            o.add_axiom(Axiom::ObjectPropertyDomain(
                Role::Atomic(q),
                Concept::named(d),
            ));
            o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(parent)));
            if with_return {
                o.add_axiom(Axiom::InverseObjectProperties(
                    Role::Atomic(r),
                    Role::Atomic(back),
                ));
                o.add_axiom(Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(Role::Atomic(back)),
                    Role::Atomic(preserving),
                ));
            }
            if with_preservation {
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(d),
                    Concept::forall(Role::Atomic(preserving), Concept::named(d)),
                ));
            }
            (o, a, parent)
        }

        let (positive, a, parent) = ontology(true, true);
        let hierarchy = classify_horn_projection_diagnostic(&positive).expect("projection");
        assert!(shif_entails(&hierarchy, a, parent));

        for (with_return, with_preservation) in [(false, true), (true, false)] {
            let (negative, a, parent) = ontology(with_return, with_preservation);
            let hierarchy = classify_horn_projection_diagnostic(&negative).expect("projection");
            assert!(!shif_entails(&hierarchy, a, parent));
        }
    }

    #[test]
    fn large_positive_source_uses_contextual_taxonomy_certificate() {
        let mut o = Ontology::with_capacity(100_010);
        let a = o.interner_mut().intern_concept("A");
        let d = o.interner_mut().intern_concept("D");
        let parent = o.interner_mut().intern_concept("Parent");
        let filler = o.interner_mut().intern_concept("Filler");
        let assertion_type = o.interner_mut().intern_concept("AssertionType");
        let r = o.interner_mut().intern_role("r");
        let back = o.interner_mut().intern_role("back");
        let preserving = o.interner_mut().intern_role("preserving");
        let q = o.interner_mut().intern_role("q");
        let individual = o.interner_mut().intern_individual("individual");

        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::exists(
                Role::Atomic(r),
                Concept::exists(Role::Atomic(q), Concept::named(filler)),
            ),
        ]));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(q),
            Concept::named(d),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(parent)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(back),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(back)),
            Role::Atomic(preserving),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(d),
            Concept::forall(Role::Atomic(preserving), Concept::named(d)),
        ));
        // This non-Horn assertion is deliberately absent from the taxonomy
        // projection. The positive-source model proves it cannot constrain a
        // fresh named-class counterexample.
        o.add_axiom(Axiom::ClassAssertion(
            Concept::forall(Role::Atomic(preserving), Concept::named(assertion_type)),
            individual,
        ));
        while o.len() < 100_000 {
            o.add_axiom(Axiom::ClassAssertion(Concept::Top, individual));
        }

        assert!(
            positive_contextual_projection_certified_with_cancel(&o, None).expect("uncancellable")
        );
        let hierarchy =
            classify_coupled_opt(&o).expect("positive contextual certificate should classify");
        assert!(shif_entails(&hierarchy, a, parent));

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(
                Role::Atomic(preserving),
                Concept::and([Concept::named(d), Concept::named(parent)]),
            ),
        ));
        assert!(
            !positive_contextual_projection_certified_with_cancel(&o, None).expect("uncancellable"),
            "an unrepresented positive TBox universal must fail closed"
        );
    }

    #[test]
    fn checked_models_certify_every_missing_projection_edge() {
        let mut o = Ontology::with_capacity(CHECKED_PROJECTION_MIN_AXIOMS);
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        while o.interner().concept_count() < CHECKED_PROJECTION_MIN_CONCEPTS {
            let raw = o.interner().concept_count();
            o.interner_mut().intern_concept(&format!("Padding{raw}"));
        }
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ]));
        while o.len() < CHECKED_PROJECTION_MIN_AXIOMS {
            o.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        }

        let hierarchy = classify_checked_projection_opt_with_cancel(&o, None)
            .expect("uncancellable")
            .expect("checked models should cover the small source");
        assert!(shif_entails(&hierarchy, b, a));
        assert!(shif_entails(&hierarchy, c, a));
        assert!(!shif_entails(&hierarchy, a, b));
        assert!(!shif_entails(&hierarchy, a, c));
    }

    #[test]
    fn collective_projection_uses_exact_rows_for_dense_inverse_horn() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let base = o.interner_mut().intern_concept("Base");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));

        // Five active inverse pairs exceed the contextual-provenance bound.
        // Their exact bottom modules are tiny, so the existing row correction
        // is the appropriate complete path.
        for index in 0..5 {
            let noise = o.interner_mut().intern_concept(&format!("Noise{index}"));
            let left = o.interner_mut().intern_role(&format!("left{index}"));
            let right = o.interner_mut().intern_role(&format!("right{index}"));
            o.add_axiom(Axiom::InverseObjectProperties(
                Role::Atomic(left),
                Role::Atomic(right),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(left), Concept::named(base)),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(noise),
                Concept::exists(Role::Atomic(right), Concept::named(base)),
            ));
            o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(left)));
        }

        // This consistency-only ABox residue is covered by the collective
        // projection certificate, but deliberately prevents the empty-model
        // cardinality/contextual certificate from intercepting the test.
        let first = o.interner_mut().intern_individual("first");
        let second = o.interner_mut().intern_individual("second");
        o.add_axiom(Axiom::DifferentIndividuals(vec![first, second]));

        assert!(!horn_completion_safe(&o));
        assert!(sound_projection_certificate_report(&o).certified);
        assert!(!equality_contextual_projection_certified(&o));

        let corrected = classify_coupled_opt_capped(&o, usize::MAX)
            .expect("collective projection should use cap-guarded exact rows");
        let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
            .expect("matrix classification");
        assert_eq!(corrected.concepts, matrix.concepts);
        assert_eq!(corrected.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(corrected.unsatisfiable, matrix.unsatisfiable);
        assert_eq!(corrected.equivalence_classes, matrix.equivalence_classes);
    }

    #[test]
    fn horn_abox_consistency_extension_admits_edge_local_universals_and_data_facts() {
        let mut o = Ontology::new();
        let target = o.interner_mut().intern_concept("Target");
        let role = o.interner_mut().intern_role("r");
        let property = o.interner_mut().intern_data_property("p");
        let source = o.interner_mut().intern_individual("source");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::forall(Role::Atomic(role), Concept::named(target)),
            source,
        ));
        o.add_axiom(Axiom::DataPropertyAssertion(
            property,
            source,
            sroiq_syntax::datatype::Literal::int_literal("1"),
        ));

        assert!(horn_abox_consistency_extension_admissible(&o));
    }

    #[test]
    fn consistent_pure_horn_abox_is_removed_from_named_taxonomy() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let part = o.interner_mut().intern_role("part");
        let part_of = o.interner_mut().intern_role("part_of");
        let source = o.interner_mut().intern_individual("source");
        let target = o.interner_mut().intern_individual("target");
        let alias = o.interner_mut().intern_individual("alias");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(part), Concept::named(c)),
        ));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(part),
            Role::Atomic(part_of),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), source));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(part),
            source,
            target,
        ));
        o.add_axiom(Axiom::SameIndividual(vec![target, alias]));

        let projection = positive_horn_abox_free_projection_with_cancel(&o, None)
            .expect("uncancellable")
            .expect("positive ABox projection");
        assert_eq!(projection.axioms().count(), 3);
        assert!(projection.axioms().all(|(_, axiom)| !matches!(
            axiom,
            Axiom::ClassAssertion(..)
                | Axiom::ObjectPropertyAssertion(..)
                | Axiom::SameIndividual(..)
        )));

        let projected =
            classify_consistent_horn_abox_projection_opt_with_cancel(&o, usize::MAX, None)
                .expect("uncancellable")
                .expect("consistent positive ABox certificate");
        let expected = classify(&projection);
        assert_eq!(projected.direct_subsumptions, expected.direct_subsumptions);
        assert_eq!(projected.unsatisfiable, expected.unsatisfiable);
        assert_eq!(projected.equivalence_classes, expected.equivalence_classes);
        assert!(shif_entails(&projected, a, b));
    }

    #[test]
    fn inconsistent_pure_horn_abox_is_not_removed_from_taxonomy() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let individual = o.interner_mut().intern_individual("individual");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), individual));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), individual));

        assert!(
            classify_consistent_horn_abox_projection_opt_with_cancel(&o, usize::MAX, None)
                .expect("uncancellable")
                .is_none()
        );
    }

    #[test]
    fn horn_abox_taxonomy_extension_keeps_universal_assertions_edge_local() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let target = o.interner_mut().intern_concept("Target");
        let role = o.interner_mut().intern_role("r");
        let source = o.interner_mut().intern_individual("source");
        let object = o.interner_mut().intern_individual("object");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::forall(Role::Atomic(role), Concept::named(target)),
            source,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(role),
            source,
            object,
        ));

        assert!(horn_abox_taxonomy_extension_admissible(&o));
        let coupled = classify_coupled_opt(&o)
            .expect("ABox-only residue must dispatch to the Horn projection");
        assert!(shif_entails(&coupled, a, b));
        assert!(!shif_entails(&coupled, a, target));
        assert_coupled_matches_matrix(&o);
    }

    #[test]
    fn horn_abox_consistency_extension_rejects_unrepresented_residue() {
        let mut inverse = Ontology::new();
        let target = inverse.interner_mut().intern_concept("Target");
        let role = inverse.interner_mut().intern_role("r");
        let source = inverse.interner_mut().intern_individual("source");
        inverse.add_axiom(Axiom::ClassAssertion(
            Concept::forall(Role::Inverse(role), Concept::named(target)),
            source,
        ));
        assert!(!horn_abox_consistency_extension_admissible(&inverse));

        let mut constrained_data = Ontology::new();
        let property = constrained_data.interner_mut().intern_data_property("p");
        let source = constrained_data.interner_mut().intern_individual("source");
        constrained_data.add_axiom(Axiom::DataPropertyAssertion(
            property,
            source,
            sroiq_syntax::datatype::Literal::int_literal("1"),
        ));
        constrained_data.add_axiom(Axiom::FunctionalDataProperty(property));
        assert!(horn_abox_consistency_extension_admissible(
            &constrained_data
        ));

        // Adding a conflicting distinct literal on the same functional data
        // property must fail closed to the full tableau.
        let mut conflicting_data = constrained_data.clone();
        conflicting_data.add_axiom(Axiom::DataPropertyAssertion(
            property,
            source,
            sroiq_syntax::datatype::Literal::int_literal("2"),
        ));
        assert!(!horn_abox_consistency_extension_admissible(
            &conflicting_data
        ));

        // Adding an equality merge that could identify individuals carrying
        // functional data property values must also fail closed.
        let mut merged_data = constrained_data;
        let other = merged_data.interner_mut().intern_individual("other");
        merged_data.add_axiom(Axiom::SameIndividual(vec![source, other]));
        assert!(!horn_abox_consistency_extension_admissible(&merged_data));
    }

    #[test]
    fn closed_nominal_consistency_projection_preserves_horn_clashes() {
        let mut o = Ontology::new();
        let enumeration = o.interner_mut().intern_concept("Enumeration");
        let superclass = o.interner_mut().intern_concept("Superclass");
        let left = o.interner_mut().intern_individual("left");
        let right = o.interner_mut().intern_individual("right");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(enumeration),
            Concept::or([Concept::Nominal(left), Concept::Nominal(right)]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(enumeration), left));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(enumeration), right));
        o.add_axiom(Axiom::DifferentIndividuals(vec![left, right]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(enumeration),
            Concept::named(superclass),
        ));

        let projection = horn_nominal_consistency_projection(&o)
            .expect("closed enumeration must have a Horn consistency projection");
        assert_eq!(
            crate::el::check_horn_abox_consistency_with_cancel(&projection, None)
                .expect("uncancellable"),
            Some(true)
        );

        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(enumeration),
            Concept::named(superclass),
        ]));
        let projection = horn_nominal_consistency_projection(&o)
            .expect("a retained Horn clash must not invalidate projection admission");
        assert_eq!(
            crate::el::check_horn_abox_consistency_with_cancel(&projection, None)
                .expect("uncancellable"),
            Some(false)
        );
    }

    #[test]
    fn closed_nominal_consistency_projection_rejects_extra_members() {
        let mut o = Ontology::new();
        let enumeration = o.interner_mut().intern_concept("Enumeration");
        let listed = o.interner_mut().intern_individual("listed");
        let extra = o.interner_mut().intern_individual("extra");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(enumeration),
            Concept::Nominal(listed),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(enumeration), listed));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(enumeration), extra));

        assert!(horn_nominal_consistency_projection(&o).is_none());
    }

    #[test]
    fn universal_projection_matches_matrix_across_sensitive_role_combinations() {
        for mask in 0_u16..512 {
            let mut o = Ontology::new();
            let source = o.interner_mut().intern_concept("Source");
            let filler = o.interner_mut().intern_concept("Filler");
            let target = o.interner_mut().intern_concept("Target");
            let other = o.interner_mut().intern_concept("Other");
            let returned = o.interner_mut().intern_concept("Returned");
            let consequence = o.interner_mut().intern_concept("Consequence");
            let source_type = o.interner_mut().intern_concept("SourceType");
            let witness_type = o.interner_mut().intern_concept("WitnessType");
            let returned_consequence = o.interner_mut().intern_concept("ReturnedConsequence");
            let r = o.interner_mut().intern_role("r");
            let inverse = o.interner_mut().intern_role("inverse");
            let lower = o.interner_mut().intern_role("lower");

            o.add_axiom(Axiom::SubClassOf(
                Concept::named(source),
                Concept::forall(Role::Atomic(r), Concept::named(filler)),
            ));
            let edge_role = if mask & (1 << 0) != 0 { lower } else { r };
            if edge_role == lower {
                o.add_axiom(Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(Role::Atomic(lower)),
                    Role::Atomic(r),
                ));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(source),
                Concept::exists(Role::Atomic(edge_role), Concept::named(target)),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::exists(
                    Role::Atomic(edge_role),
                    Concept::and([Concept::named(target), Concept::named(filler)]),
                ),
                Concept::named(consequence),
            ));
            if mask & (1 << 1) != 0 {
                o.add_axiom(Axiom::InverseObjectProperties(
                    Role::Atomic(r),
                    Role::Atomic(inverse),
                ));
            }
            if mask & (1 << 2) != 0 {
                o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
            }
            if mask & (1 << 3) != 0 {
                o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)));
            }
            if mask & (1 << 4) != 0 {
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(source),
                    Concept::exists(Role::Atomic(r), Concept::named(other)),
                ));
            }
            if mask & (1 << 5) != 0 {
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(other),
                    Concept::named(filler),
                ));
            }
            if mask & (1 << 6) != 0 {
                o.add_axiom(Axiom::DisjointClasses(vec![
                    Concept::named(target),
                    Concept::named(filler),
                ]));
            }
            if mask & (1 << 7) != 0 {
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(filler),
                    Concept::forall(Role::Atomic(inverse), Concept::named(returned)),
                ));
            }
            if mask & (1 << 8) != 0 {
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(source),
                    Concept::named(source_type),
                ));
                o.add_axiom(Axiom::SubClassOf(
                    Concept::and([
                        Concept::named(filler),
                        Concept::exists(Role::Atomic(inverse), Concept::named(source_type)),
                    ]),
                    Concept::named(witness_type),
                ));
                o.add_axiom(Axiom::SubClassOf(
                    Concept::exists(Role::Atomic(edge_role), Concept::named(witness_type)),
                    Concept::named(returned_consequence),
                ));
            }

            let projection = classify_horn_projection_diagnostic(&o).expect("projection");
            let matrix = crate::services::classify_with_algo(&o, ClassifyAlgo::Matrix)
                .expect("matrix classify");
            let names = [
                source,
                filler,
                target,
                other,
                returned,
                consequence,
                source_type,
                witness_type,
                returned_consequence,
            ];
            for sub in names {
                for sup in names {
                    assert_eq!(
                        shif_entails(&projection, sub, sup),
                        shif_entails(&matrix, sub, sup),
                        "named entailment diverged for mask {mask:#010b}: {sub:?} ⊑ {sup:?}"
                    );
                }
                assert_eq!(
                    projection.unsatisfiable.contains(&sub),
                    matrix.unsatisfiable.contains(&sub),
                    "unsatisfiability diverged for mask {mask:#010b}: {sub:?}"
                );
            }
        }
    }

    #[test]
    fn synthetic_range_filler_union_refinement_never_emits_dangling_ids() {
        let mut o = Ontology::new();
        let bad_owner = o.interner_mut().intern_concept("BadOwner");
        let good_owner = o.interner_mut().intern_concept("GoodOwner");
        let bad_filler = o.interner_mut().intern_concept("BadFiller");
        let good_filler = o.interner_mut().intern_concept("GoodFiller");
        let range_class = o.interner_mut().intern_concept("RangeClass");
        let u1 = o.interner_mut().intern_concept("U1");
        let u2 = o.interner_mut().intern_concept("U2");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(r),
            Concept::named(range_class),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(s),
            Concept::named(range_class),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(bad_filler),
            Concept::named(u1),
        ]));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(bad_filler),
            Concept::named(u2),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(good_owner),
            Concept::exists(Role::Atomic(s), Concept::named(good_filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bad_owner),
            Concept::exists(Role::Atomic(r), Concept::named(bad_filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(bad_owner),
            Concept::forall(
                Role::Atomic(r),
                Concept::or([Concept::named(u1), Concept::named(u2)]),
            ),
        ));

        let report = sound_projection_certificate_report(&o);
        assert!(report.certified, "{report:#?}");
        let mut proj = in_fragment_projection(&o);
        let ref_report = refine_projected_union_cases(&mut proj, &o, None).unwrap();
        assert!(ref_report.certified_case_closed, "{ref_report:#?}");
        assert!(
            crate::input_validation::validate_ontology_references(&proj).is_ok(),
            "refined projection must never contain dangling un-interned ConceptName IDs"
        );
        let session = crate::services::ReasonerSession::from_ontology(o.clone()).unwrap();
        let h = session.classify().unwrap();
        assert!(h.unsatisfiable.contains(&bad_owner));
        assert!(!h.unsatisfiable.contains(&good_owner));
        assert_coupled_matches_matrix(&o);
    }
}
