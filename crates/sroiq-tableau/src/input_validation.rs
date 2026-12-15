//! Signature-ownership checks for source ontologies and public query values.
//!
//! Syntax names are compact raw IDs by design. Before any of those IDs reach
//! dense normalization, profile, model, or tableau storage, this module
//! verifies that the referenced symbol is present in the owning interner.

use crate::reasoner::ReasonerError;
use rayon::prelude::*;
use sroiq_syntax::{
    Axiom, Concept, DataPropertyName, FxMap, IndividualName, Interner, Ontology, Role,
    SubRoleExpression,
};
use std::collections::BTreeSet;

const PARALLEL_VALIDATION_THRESHOLD: usize = 1_024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ReferenceViolation {
    kind: &'static str,
    raw: u32,
}

impl ReferenceViolation {
    const fn new(kind: &'static str, raw: u32) -> Self {
        Self { kind, raw }
    }
}

fn invalid_query_reference(argument: &str, violation: ReferenceViolation) -> ReasonerError {
    ReasonerError::InvalidArgument(format!(
        "{argument} contains {} id {}, which is not present in this session's source ontology",
        violation.kind, violation.raw
    ))
}

fn validate_individual_reference(
    interner: &Interner,
    individual: IndividualName,
) -> Result<(), ReferenceViolation> {
    if interner.resolve_individual(individual).is_none() {
        return Err(ReferenceViolation::new("individual", individual.as_u32()));
    }
    Ok(())
}

fn validate_role_reference(
    interner: &Interner,
    role: Role,
    public_only: bool,
) -> Result<(), ReferenceViolation> {
    if let Some(name) = role.name()
        && if public_only {
            !interner.is_public_role(name)
        } else {
            interner.resolve_role(name).is_none()
        }
    {
        return Err(ReferenceViolation::new("role", name.as_u32()));
    }
    Ok(())
}

fn validate_data_property_reference(
    interner: &Interner,
    property: DataPropertyName,
) -> Result<(), ReferenceViolation> {
    if interner.resolve_data_property(property).is_none() {
        return Err(ReferenceViolation::new("data-property", property.as_u32()));
    }
    Ok(())
}

fn validate_concept_reference(
    interner: &Interner,
    concept: &Concept,
    public_only: bool,
) -> Result<(), ReferenceViolation> {
    // Most source and service expressions are atomic. Keep that path
    // allocation-free; capacity is acquired only for branching And/Or nodes.
    let mut pending = Vec::new();
    let mut next = Some(concept);
    while let Some(current) = next.take().or_else(|| pending.pop()) {
        match current {
            Concept::Top | Concept::Bottom => {}
            Concept::Named(name) => {
                let missing = if public_only {
                    !interner.is_public_concept(*name)
                } else {
                    interner.resolve_concept(*name).is_none()
                };
                if missing {
                    return Err(ReferenceViolation::new("concept", name.as_u32()));
                }
            }
            Concept::Nominal(individual) => {
                validate_individual_reference(interner, *individual)?;
            }
            Concept::Not(inner) => next = Some(inner),
            Concept::And(parts) | Concept::Or(parts) => {
                pending.extend(parts.iter().rev());
            }
            Concept::Exists(role, filler)
            | Concept::Forall(role, filler)
            | Concept::AtLeast(_, role, filler)
            | Concept::AtMost(_, role, filler) => {
                validate_role_reference(interner, *role, public_only)?;
                next = Some(filler);
            }
            Concept::HasSelf(role) => {
                validate_role_reference(interner, *role, public_only)?;
            }
            Concept::DataSomeValuesFrom(property, _)
            | Concept::DataAllValuesFrom(property, _)
            | Concept::DataHasValue(property, _)
            | Concept::DataMinCardinality(_, property, _)
            | Concept::DataMaxCardinality(_, property, _) => {
                validate_data_property_reference(interner, *property)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_query_individual(
    interner: &Interner,
    individual: IndividualName,
    argument: &str,
) -> Result<(), ReasonerError> {
    validate_individual_reference(interner, individual)
        .map_err(|violation| invalid_query_reference(argument, violation))
}

pub(crate) fn validate_query_role(
    interner: &Interner,
    role: Role,
    argument: &str,
) -> Result<(), ReasonerError> {
    validate_role_reference(interner, role, true)
        .map_err(|violation| invalid_query_reference(argument, violation))
}

pub(crate) fn validate_query_concept(
    interner: &Interner,
    concept: &Concept,
    argument: &str,
) -> Result<(), ReasonerError> {
    validate_concept_reference(interner, concept, true)
        .map_err(|violation| invalid_query_reference(argument, violation))
}

fn validate_query_data_property(
    interner: &Interner,
    property: DataPropertyName,
    argument: &str,
) -> Result<(), ReasonerError> {
    validate_data_property_reference(interner, property)
        .map_err(|violation| invalid_query_reference(argument, violation))
}

pub(crate) fn validate_delta_axiom_references(
    interner: &Interner,
    axiom: &Axiom,
    argument: &str,
) -> Result<(), ReasonerError> {
    match axiom {
        Axiom::ClassAssertion(concept, individual) => {
            validate_query_concept(interner, concept, argument)?;
            validate_query_individual(interner, *individual, argument)
        }
        Axiom::ObjectPropertyAssertion(role, subject, object)
        | Axiom::NegativeObjectPropertyAssertion(role, subject, object) => {
            validate_query_role(interner, *role, argument)?;
            validate_query_individual(interner, *subject, argument)?;
            validate_query_individual(interner, *object, argument)
        }
        Axiom::DataPropertyAssertion(property, individual, _)
        | Axiom::NegativeDataPropertyAssertion(property, individual, _) => {
            validate_query_data_property(interner, *property, argument)?;
            validate_query_individual(interner, *individual, argument)
        }
        Axiom::SameIndividual(individuals) | Axiom::DifferentIndividuals(individuals) => {
            for individual in individuals {
                validate_query_individual(interner, *individual, argument)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn validate_roles(interner: &Interner, roles: &[Role]) -> Result<(), ReferenceViolation> {
    for role in roles {
        validate_role_reference(interner, *role, false)?;
    }
    Ok(())
}

fn validate_data_properties(
    interner: &Interner,
    properties: &[DataPropertyName],
) -> Result<(), ReferenceViolation> {
    for property in properties {
        validate_data_property_reference(interner, *property)?;
    }
    Ok(())
}

fn validate_individuals(
    interner: &Interner,
    individuals: &[IndividualName],
) -> Result<(), ReferenceViolation> {
    for individual in individuals {
        validate_individual_reference(interner, *individual)?;
    }
    Ok(())
}

fn validate_axiom_references(interner: &Interner, axiom: &Axiom) -> Result<(), ReferenceViolation> {
    match axiom {
        Axiom::SubClassOf(sub, sup) => {
            validate_concept_reference(interner, sub, false)?;
            validate_concept_reference(interner, sup, false)
        }
        Axiom::EquivalentClasses(classes) | Axiom::DisjointClasses(classes) => {
            for class in classes {
                validate_concept_reference(interner, class, false)?;
            }
            Ok(())
        }
        Axiom::SubObjectPropertyOf(sub, sup) => {
            match sub {
                SubRoleExpression::Role(role) => {
                    validate_role_reference(interner, *role, false)?;
                }
                SubRoleExpression::Chain(roles) => validate_roles(interner, roles)?,
            }
            validate_role_reference(interner, *sup, false)
        }
        Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
            validate_roles(interner, roles)
        }
        Axiom::InverseObjectProperties(left, right) => {
            validate_role_reference(interner, *left, false)?;
            validate_role_reference(interner, *right, false)
        }
        Axiom::ObjectPropertyDomain(role, domain) | Axiom::ObjectPropertyRange(role, domain) => {
            validate_role_reference(interner, *role, false)?;
            validate_concept_reference(interner, domain, false)
        }
        Axiom::FunctionalObjectProperty(role)
        | Axiom::InverseFunctionalObjectProperty(role)
        | Axiom::ReflexiveObjectProperty(role)
        | Axiom::IrreflexiveObjectProperty(role)
        | Axiom::SymmetricObjectProperty(role)
        | Axiom::AsymmetricObjectProperty(role)
        | Axiom::TransitiveObjectProperty(role) => validate_role_reference(interner, *role, false),
        Axiom::ClassAssertion(concept, individual) => {
            validate_concept_reference(interner, concept, false)?;
            validate_individual_reference(interner, *individual)
        }
        Axiom::ObjectPropertyAssertion(role, subject, object)
        | Axiom::NegativeObjectPropertyAssertion(role, subject, object) => {
            validate_role_reference(interner, *role, false)?;
            validate_individual_reference(interner, *subject)?;
            validate_individual_reference(interner, *object)
        }
        Axiom::SameIndividual(individuals) | Axiom::DifferentIndividuals(individuals) => {
            validate_individuals(interner, individuals)
        }
        Axiom::DataPropertyAssertion(property, individual, _)
        | Axiom::NegativeDataPropertyAssertion(property, individual, _) => {
            validate_data_property_reference(interner, *property)?;
            validate_individual_reference(interner, *individual)
        }
        Axiom::DataPropertyDomain(property, domain) => {
            validate_data_property_reference(interner, *property)?;
            validate_concept_reference(interner, domain, false)
        }
        Axiom::DataPropertyRange(property, _) | Axiom::FunctionalDataProperty(property) => {
            validate_data_property_reference(interner, *property)
        }
        Axiom::SubDataPropertyOf(sub, sup) => {
            validate_data_property_reference(interner, *sub)?;
            validate_data_property_reference(interner, *sup)
        }
        Axiom::EquivalentDataProperties(properties) | Axiom::DisjointDataProperties(properties) => {
            validate_data_properties(interner, properties)
        }
        Axiom::DatatypeDefinition(_, _) => Ok(()),
        Axiom::HasKey(class, roles, properties) => {
            validate_concept_reference(interner, class, false)?;
            validate_roles(interner, roles)?;
            validate_data_properties(interner, properties)
        }
        Axiom::DlSafeRule(rule) => {
            for atom in rule.body.iter().chain(&rule.head) {
                match atom {
                    sroiq_syntax::Atom::Concept { c, x, .. } => {
                        validate_concept_reference(
                            interner,
                            &sroiq_syntax::Concept::Named(*c),
                            false,
                        )?;
                        if let sroiq_syntax::Term::Ind(individual) = x {
                            validate_individual_reference(interner, *individual)?;
                        }
                    }
                    sroiq_syntax::Atom::Role { r, x, y } => {
                        validate_role_reference(interner, *r, false)?;
                        for term in [x, y] {
                            if let sroiq_syntax::Term::Ind(individual) = term {
                                validate_individual_reference(interner, *individual)?;
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
    }
}

pub(crate) fn validate_source_axiom_references(
    interner: &Interner,
    axiom: &Axiom,
    argument: &str,
) -> Result<(), ReasonerError> {
    validate_axiom_references(interner, axiom).map_err(|violation| {
        ReasonerError::InvalidArgument(format!(
            "{argument} contains {} id {}, which is not present in the ontology interner",
            violation.kind, violation.raw
        ))
    })
}

/// Validate all source references before any compiler phase indexes by raw ID.
/// At scale, `find_first` retains deterministic earliest-axiom diagnostics
/// while distributing the linear scan across Rayon's existing compile pool.
pub(crate) fn validate_ontology_references(ontology: &Ontology) -> Result<(), ReasonerError> {
    validate_datatype_definitions(ontology)?;
    let axioms = ontology.axioms_slice();
    for (index, axiom) in axioms.iter().enumerate() {
        if let Axiom::DlSafeRule(rule) = axiom {
            validate_dl_safe_rule_shape(rule, ontology.interner()).map_err(|message| {
                ReasonerError::InvalidArgument(format!(
                    "ontology axiom {index} (DLSafeRule) {message}"
                ))
            })?;
        }
    }
    let violation = if axioms.len() < PARALLEL_VALIDATION_THRESHOLD {
        axioms.iter().enumerate().find_map(|(index, axiom)| {
            validate_axiom_references(ontology.interner(), axiom)
                .err()
                .map(|violation| (index, axiom.kind(), violation))
        })
    } else {
        axioms
            .par_iter()
            .enumerate()
            .filter_map(|(index, axiom)| {
                validate_axiom_references(ontology.interner(), axiom)
                    .err()
                    .map(|violation| (index, axiom.kind(), violation))
            })
            .find_first(|_| true)
    };
    let Some((index, axiom_kind, violation)) = violation else {
        return Ok(());
    };
    Err(ReasonerError::InvalidArgument(format!(
        "ontology axiom {index} ({axiom_kind}) contains {} id {}, which is not present in the ontology interner",
        violation.kind, violation.raw
    )))
}

/// Enforce the OWL 2 DL structural contract for datatype definitions before
/// any compiler phase builds a last-write-wins lookup table. A defined
/// datatype has one custom IRI, definitions are acyclic, and defined
/// datatypes cannot be used as facet bases.
fn validate_datatype_definitions(ontology: &Ontology) -> Result<(), ReasonerError> {
    use sroiq_syntax::datatype::{
        DataRange, Datatype, DatatypeDefinitionError, resolve_user_datatypes_checked,
    };

    let mut definitions: FxMap<String, DataRange> = FxMap::default();
    for (id, axiom) in ontology.axioms() {
        let Axiom::DatatypeDefinition(datatype, range) = axiom else {
            continue;
        };
        if datatype.is_language_string() {
            return Err(ReasonerError::InvalidArgument(format!(
                "ontology axiom {} (DatatypeDefinition) defines a built-in datatype",
                id.as_u32()
            )));
        }
        let Datatype::Custom(iri) = datatype else {
            return Err(ReasonerError::InvalidArgument(format!(
                "ontology axiom {} (DatatypeDefinition) defines a built-in datatype",
                id.as_u32()
            )));
        };
        if definitions.insert(iri.clone(), range.clone()).is_some() {
            return Err(ReasonerError::InvalidArgument(format!(
                "ontology axiom {} (DatatypeDefinition) defines {iri:?} more than once",
                id.as_u32()
            )));
        }
    }

    if definitions.is_empty() {
        return Ok(());
    }
    let node_limit = ontology.len().saturating_mul(64).max(4_096);
    // Each alias edge visits both a range and a datatype node before the
    // active-stack check. Leave enough headroom for the longest legal chain
    // and for a closing cycle edge to reach that check.
    let depth_limit = definitions.len().saturating_mul(4).saturating_add(8);
    for iri in definitions.keys() {
        let range = DataRange::Datatype(Datatype::Custom(iri.clone()));
        if let Err(error) =
            resolve_user_datatypes_checked(&range, &definitions, depth_limit, node_limit)
        {
            return match error {
                DatatypeDefinitionError::Depth | DatatypeDefinitionError::Nodes => {
                    Err(ReasonerError::ResourceExhausted {
                        resource: "datatype-definition-validation",
                        message: format!("bounded validation could not resolve datatype {iri:?}"),
                    })
                }
                DatatypeDefinitionError::Unknown(name) => {
                    Err(ReasonerError::InvalidArgument(format!(
                        "DatatypeDefinition for {iri:?} references undefined datatype {name:?}"
                    )))
                }
                DatatypeDefinitionError::Cycle(name) => Err(ReasonerError::InvalidArgument(
                    format!("DatatypeDefinition cycle reaches {name:?}"),
                )),
                DatatypeDefinitionError::UnsupportedRestrictionBase(name) => {
                    Err(ReasonerError::InvalidArgument(format!(
                        "DatatypeDefinition uses defined datatype {name:?} as a facet base"
                    )))
                }
            };
        }
    }
    Ok(())
}

fn validate_dl_safe_rule_shape(
    rule: &sroiq_syntax::DlSafeRule,
    interner: &Interner,
) -> Result<(), &'static str> {
    if rule.body.is_empty() || rule.head.is_empty() {
        return Err("requires nonempty body and head");
    }
    if rule.num_vars as usize > sroiq_syntax::MAX_DL_SAFE_RULE_VARS {
        return Err("exceeds the supported variable limit");
    }
    let mut body_vars = BTreeSet::new();
    let mut head_vars = BTreeSet::new();
    for (atoms, variables) in [
        (rule.body.as_slice(), &mut body_vars),
        (rule.head.as_slice(), &mut head_vars),
    ] {
        for atom in atoms {
            match atom {
                sroiq_syntax::Atom::Concept {
                    polarity: sroiq_syntax::Polarity::Pos,
                    ..
                }
                | sroiq_syntax::Atom::Role {
                    r: Role::Atomic(_) | Role::Inverse(_),
                    ..
                } => {}
                _ => return Err("contains an atom outside the positive class/object fragment"),
            }
            for term in atom.terms() {
                match term {
                    sroiq_syntax::Term::Var(var) if var < rule.num_vars => {
                        variables.insert(var);
                    }
                    sroiq_syntax::Term::Var(_) => {
                        return Err("contains a variable outside num_vars");
                    }
                    sroiq_syntax::Term::Ind(individual)
                        if interner.is_named_individual(individual) => {}
                    sroiq_syntax::Term::Ind(_) => {
                        return Err("contains an anonymous individual constant");
                    }
                    sroiq_syntax::Term::Literal(_) => {
                        return Err("contains a literal term outside the supported fragment");
                    }
                }
            }
        }
    }
    if !head_vars.is_subset(&body_vars) {
        return Err("has a head variable absent from the body");
    }
    if body_vars.len() != rule.num_vars as usize {
        return Err("num_vars is not the dense body-variable count");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reasoner::CompiledOntology;
    use crate::services::{
        CancellationToken, ReasonerSession, classify, classify_with_cancel,
        classify_with_profile_hint, realize, realize_with_cancel,
    };
    use crate::{el, ql, rl, shif};
    use sroiq_syntax::{ConceptName, RoleName};

    fn compile_invalid(axiom: Axiom) -> String {
        let mut ontology = Ontology::new();
        ontology.add_axiom(axiom);
        match CompiledOntology::compile(ontology) {
            Err(ReasonerError::InvalidArgument(message)) => message,
            Err(other) => panic!("expected InvalidArgument, got {other:?}"),
            Ok(_) => panic!("out-of-signature source reference must be rejected"),
        }
    }

    #[test]
    fn compiler_rejects_every_out_of_signature_entity_kind() {
        let invalid_concept = ConceptName::from_raw(u32::MAX);
        let invalid_role = RoleName::from_raw(u32::MAX);
        let invalid_individual = IndividualName::from_raw(u32::MAX);
        let invalid_property = DataPropertyName::from_raw(u32::MAX);

        let message = compile_invalid(Axiom::SubClassOf(
            Concept::Named(invalid_concept),
            Concept::Top,
        ));
        assert!(message.contains("axiom 0 (SubClassOf)"));
        assert!(message.contains("concept id 4294967295"));

        let message = compile_invalid(Axiom::FunctionalObjectProperty(Role::Atomic(invalid_role)));
        assert!(message.contains("role id 4294967295"));

        let message = compile_invalid(Axiom::SameIndividual(vec![invalid_individual]));
        assert!(message.contains("individual id 4294967295"));

        let message = compile_invalid(Axiom::FunctionalDataProperty(invalid_property));
        assert!(message.contains("data-property id 4294967295"));
    }

    #[test]
    fn compiler_rejects_malformed_programmatic_dl_safe_rules() {
        use sroiq_syntax::{Atom, DlSafeRule, Polarity, Term};

        let mut ontology = Ontology::new();
        let class = ontology.interner_mut().intern_concept("urn:ex:A");
        ontology.add_axiom(Axiom::DlSafeRule(DlSafeRule {
            body: vec![Atom::Concept {
                c: class,
                polarity: Polarity::Pos,
                x: Term::Var(1),
            }],
            head: vec![Atom::Concept {
                c: class,
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            num_vars: 1,
        }));
        let error = CompiledOntology::compile(ontology).unwrap_err();
        let ReasonerError::InvalidArgument(message) = error else {
            panic!("expected InvalidArgument, got {error:?}")
        };
        assert!(message.contains("axiom 0 (DLSafeRule)"), "{message}");
        assert!(message.contains("variable outside num_vars"), "{message}");
    }

    #[test]
    fn compiler_rejects_invalid_datatype_definition_graphs() {
        use sroiq_syntax::datatype::{DataRange, Datatype};

        let mut built_in = Ontology::new();
        built_in.add_axiom(Axiom::DatatypeDefinition(
            Datatype::Integer,
            DataRange::Datatype(Datatype::Integer),
        ));
        assert_invalid_source(
            CompiledOntology::compile(built_in).unwrap_err(),
            "defines a built-in datatype",
        );

        let mut lang_string = Ontology::new();
        lang_string.add_axiom(Axiom::DatatypeDefinition(
            Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
            DataRange::Datatype(Datatype::String),
        ));
        assert_invalid_source(
            CompiledOntology::compile(lang_string).unwrap_err(),
            "defines a built-in datatype",
        );

        let custom = |iri: &str| Datatype::Custom(iri.to_owned());
        let mut duplicate = Ontology::new();
        duplicate.add_axiom(Axiom::DatatypeDefinition(
            custom("urn:test:a"),
            DataRange::Datatype(Datatype::Integer),
        ));
        duplicate.add_axiom(Axiom::DatatypeDefinition(
            custom("urn:test:a"),
            DataRange::Datatype(Datatype::String),
        ));
        assert_invalid_source(
            CompiledOntology::compile(duplicate).unwrap_err(),
            "more than once",
        );

        let mut cycle = Ontology::new();
        cycle.add_axiom(Axiom::DatatypeDefinition(
            custom("urn:test:a"),
            DataRange::Datatype(custom("urn:test:b")),
        ));
        cycle.add_axiom(Axiom::DatatypeDefinition(
            custom("urn:test:b"),
            DataRange::Datatype(custom("urn:test:a")),
        ));
        assert_invalid_source(
            CompiledOntology::compile(cycle).unwrap_err(),
            "cycle reaches",
        );

        let mut facet_base = Ontology::new();
        facet_base.add_axiom(Axiom::DatatypeDefinition(
            custom("urn:test:a"),
            DataRange::Datatype(Datatype::Integer),
        ));
        facet_base.add_axiom(Axiom::DatatypeDefinition(
            custom("urn:test:b"),
            DataRange::Restriction {
                base: custom("urn:test:a"),
                facets: Vec::new(),
            },
        ));
        assert_invalid_source(
            CompiledOntology::compile(facet_base).unwrap_err(),
            "as a facet base",
        );
    }

    #[test]
    fn compiler_accepts_present_private_source_symbols() {
        let mut ontology = Ontology::new();
        let private_concept = ontology
            .interner_mut()
            .intern_private_concept("internal class");
        let private_role = ontology.interner_mut().intern_anonymous_role();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(private_concept),
            Concept::Top,
        ));
        ontology.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(private_role),
            Concept::Named(private_concept),
        ));

        CompiledOntology::compile(ontology).expect("present private source symbols are valid");
    }

    #[test]
    fn parallel_validation_reports_the_earliest_invalid_axiom() {
        let mut ontology = Ontology::new();
        let valid = ontology.interner_mut().intern_concept("Valid");
        let valid_axiom = Axiom::SubClassOf(Concept::Named(valid), Concept::Named(valid));
        for _ in 0..17 {
            ontology.add_axiom(valid_axiom.clone());
        }
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            Concept::Top,
        ));
        for _ in 18..PARALLEL_VALIDATION_THRESHOLD + 8 {
            ontology.add_axiom(valid_axiom.clone());
        }
        ontology.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(
            RoleName::from_raw(u32::MAX),
        )));

        for _ in 0..20 {
            let error = validate_ontology_references(&ontology).unwrap_err();
            let ReasonerError::InvalidArgument(message) = error else {
                panic!("expected InvalidArgument, got {error:?}");
            };
            assert!(message.contains("axiom 17 (SubClassOf)"));
            assert!(message.contains("concept id 4294967295"));
        }
    }

    fn assert_invalid_source(error: ReasonerError, expected: &str) {
        let ReasonerError::InvalidArgument(message) = error else {
            panic!("expected InvalidArgument, got {error:?}");
        };
        assert!(
            message.contains(expected),
            "expected {expected:?} in {message:?}"
        );
    }

    #[test]
    fn session_rejects_out_of_signature_source_reference() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            Concept::Top,
        ));

        let error = ReasonerSession::from_ontology(ontology).unwrap_err();
        assert_invalid_source(error, "ontology axiom 0 (SubClassOf)");
    }

    #[test]
    fn classification_fast_paths_reject_out_of_signature_source_reference() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            Concept::Top,
        ));

        assert_invalid_source(classify(&ontology).unwrap_err(), "concept id 4294967295");
        assert_invalid_source(
            classify_with_profile_hint(&ontology).unwrap_err(),
            "concept id 4294967295",
        );
    }

    #[test]
    fn realization_fast_paths_reject_out_of_signature_source_reference() {
        let mut ontology = Ontology::new();
        let individual = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            individual,
        ));

        assert_invalid_source(realize(&ontology).unwrap_err(), "concept id 4294967295");
    }

    #[test]
    fn cancellation_precedes_source_reference_validation() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            Concept::Top,
        ));
        let token = CancellationToken::new();
        token.cancel();

        assert!(matches!(
            classify_with_cancel(&ontology, &token),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            realize_with_cancel(&ontology, &token),
            Err(ReasonerError::Cancelled)
        ));
    }

    #[test]
    fn public_profile_engines_reject_out_of_signature_sources() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            Concept::Top,
        ));

        assert!(!el::classify_supported(&ontology));
        assert!(!el::realize_supported(&ontology));
        assert!(!rl::classify_supported(&ontology));
        assert!(!rl::realize_supported(&ontology));
        assert!(!ql::classify_supported(&ontology));
        assert!(!ql::realize_supported(&ontology));
        for error in [
            el::classify(&ontology).unwrap_err(),
            el::realize(&ontology).unwrap_err(),
            rl::classify(&ontology).unwrap_err(),
            rl::realize(&ontology).unwrap_err(),
            ql::classify(&ontology).unwrap_err(),
            ql::realize(&ontology).unwrap_err(),
            shif::classify(&ontology).unwrap_err(),
            shif::classify_coupled(&ontology).unwrap_err(),
            shif::classify_coupled_opt(&ontology).unwrap_err(),
            el::ElProgram::from_ontology(&ontology).unwrap_err(),
            rl::RlProgram::from_ontology(&ontology).unwrap_err(),
            ql::QlProgram::from_ontology(&ontology).unwrap_err(),
            el::ElSaturation::freeze(&ontology).unwrap_err(),
        ] {
            assert_invalid_source(error, "concept id 4294967295");
        }
    }

    #[test]
    fn public_profile_engines_reject_unsupported_valid_sources() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("value");
        ontology.add_axiom(Axiom::FunctionalDataProperty(property));

        assert!(!el::classify_supported(&ontology));
        assert!(!el::realize_supported(&ontology));
        assert!(!rl::classify_supported(&ontology));
        assert!(!rl::realize_supported(&ontology));
        assert!(!ql::classify_supported(&ontology));
        assert!(!ql::realize_supported(&ontology));
        for error in [
            el::classify(&ontology).unwrap_err(),
            el::realize(&ontology).unwrap_err(),
            rl::classify(&ontology).unwrap_err(),
            rl::realize(&ontology).unwrap_err(),
            ql::classify(&ontology).unwrap_err(),
            ql::realize(&ontology).unwrap_err(),
            shif::classify(&ontology).unwrap_err(),
            el::ElProgram::from_ontology(&ontology).unwrap_err(),
            rl::RlProgram::from_ontology(&ontology).unwrap_err(),
            ql::QlProgram::from_ontology(&ontology).unwrap_err(),
            el::ElSaturation::freeze(&ontology).unwrap_err(),
        ] {
            let ReasonerError::InvalidArgument(message) = error else {
                panic!("expected InvalidArgument, got {error:?}");
            };
            assert!(message.contains("outside the supported"), "{message}");
        }
    }

    #[test]
    fn public_profile_programs_accept_supported_sources() {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_concept("A");
        let b = ontology.interner_mut().intern_concept("B");
        ontology.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)));

        assert!(el::ElProgram::from_ontology(&ontology).is_ok());
        assert!(rl::RlProgram::from_ontology(&ontology).is_ok());
        assert!(ql::QlProgram::from_ontology(&ontology).is_ok());
        assert!(el::ElSaturation::freeze(&ontology).is_ok());
    }

    #[test]
    fn public_profile_cancellation_precedes_source_validation() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(ConceptName::from_raw(u32::MAX)),
            Concept::Top,
        ));
        let token = CancellationToken::new();
        token.cancel();

        assert!(matches!(
            el::classify_with_cancel(&ontology, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            el::realize_with_cancel(&ontology, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            rl::classify_with_cancel(&ontology, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            rl::realize_with_cancel(&ontology, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            ql::classify_with_cancel(&ontology, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            ql::realize_with_cancel(&ontology, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
    }
}
