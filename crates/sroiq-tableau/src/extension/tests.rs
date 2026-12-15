use super::*;
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, IndividualName, Role, SubRoleExpression};

struct Fixture {
    source: Arc<Ontology>,
    request: ConceptName,
    options_a: Vec<ConceptName>,
    options_b: Vec<ConceptName>,
    ready: Vec<ConceptName>,
}

fn integer_fixture(axes: usize) -> Fixture {
    let mut source = Ontology::new();
    let request = source.interner_mut().intern_concept("Request");
    let individual = source.interner_mut().intern_individual("request");
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(request), individual));
    let mut options_a = Vec::new();
    let mut options_b = Vec::new();
    let mut ready = Vec::new();
    for axis in 0..axes {
        let a = source
            .interner_mut()
            .intern_concept(&format!("OptionA{axis}"));
        let b = source
            .interner_mut()
            .intern_concept(&format!("OptionB{axis}"));
        let r = source
            .interner_mut()
            .intern_concept(&format!("Ready{axis}"));
        let sensor = source
            .interner_mut()
            .intern_data_property(&format!("sensor{axis}"));
        let bounded = DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![
                (Facet::MinInclusive, Literal::int_literal("1")),
                (Facet::MaxInclusive, Literal::int_literal("3")),
            ],
        };
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(a),
            Concept::Named(b),
        ]));
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(sensor, bounded),
        ));
        source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(Datatype::Integer)),
            Concept::Named(r),
        ));
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        ));
        options_a.push(a);
        options_b.push(b);
        ready.push(r);
    }
    Fixture {
        source: Arc::new(source),
        request,
        options_a,
        options_b,
        ready,
    }
}

fn checked(
    source: &Arc<Ontology>,
    positive: ConceptName,
    negative: Option<ConceptName>,
) -> Option<CheckedTypeExtension> {
    let registry = CheckerRegistry::new();
    let limits = ExtensionLimits::default();
    propose(
        Arc::clone(source),
        &registry,
        positive,
        negative,
        limits,
        None,
    )
    .unwrap()
    .into_iter()
    .find_map(|proposal| verify_for_test(source, &registry, proposal, limits, None).ok())
}

fn verify_for_test(
    source: &Arc<Ontology>,
    registry: &CheckerRegistry,
    proposal: TypeExtensionProposal,
    limits: ExtensionLimits,
    token: Option<&CancellationToken>,
) -> Result<CheckedTypeExtension, ExtensionMiss> {
    let consistency = crate::services::CheckedConsistency::for_extension_test(Arc::clone(source));
    verify(source, &consistency, registry, proposal, limits, token)
}

#[test]
fn integer_request_point_is_checked_without_materializing_a_source_model() {
    let fixture = integer_fixture(16);
    let certificate = checked(&fixture.source, fixture.request, None).unwrap();
    assert!(certificate.witnesses_satisfiable(&fixture.source, fixture.request));
    assert_eq!(certificate.data().len(), 16);
    assert!(
        fixture
            .ready
            .iter()
            .all(|name| certificate.classes().contains(name))
    );
    assert!(
        fixture
            .options_a
            .iter()
            .all(|name| certificate.classes().contains(name))
    );
    assert!(
        fixture
            .options_b
            .iter()
            .all(|name| !certificate.classes().contains(name))
    );
}

#[test]
fn certificate_retention_charge_includes_owned_type_and_literal_storage() {
    let fixture = integer_fixture(16);
    let certificate = checked(&fixture.source, fixture.request, None).unwrap();
    assert!(certificate.retained_bytes() >= size_of::<CheckedTypeExtension>());
    assert!(
        certificate.retained_bytes()
            > size_of_val(certificate.classes()) + size_of_val(certificate.data())
    );
}

#[test]
fn request_can_deny_either_disjoint_option_but_not_a_ready_consequence() {
    let fixture = integer_fixture(3);
    for axis in 0..3 {
        let deny_a = checked(
            &fixture.source,
            fixture.request,
            Some(fixture.options_a[axis]),
        )
        .unwrap();
        assert!(deny_a.classes().contains(&fixture.options_b[axis]));
        let deny_b = checked(
            &fixture.source,
            fixture.request,
            Some(fixture.options_b[axis]),
        )
        .unwrap();
        assert!(deny_b.classes().contains(&fixture.options_a[axis]));
        assert!(checked(&fixture.source, fixture.request, Some(fixture.ready[axis])).is_none());
    }
}

#[test]
fn sparse_option_and_ready_points_cover_unrelated_negative_pairs() {
    let fixture = integer_fixture(2);
    let option = checked(
        &fixture.source,
        fixture.options_a[0],
        Some(fixture.ready[1]),
    )
    .unwrap();
    assert!(option.data().is_empty());
    assert_eq!(option.classes(), &[fixture.options_a[0]]);
    let ready = checked(&fixture.source, fixture.ready[0], Some(fixture.request)).unwrap();
    assert!(ready.data().is_empty());
    assert_eq!(ready.classes(), &[fixture.ready[0]]);
}

#[test]
fn data_property_closure_domain_range_and_functionality_are_replayed() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let domain = source.interner_mut().intern_concept("Domain");
    let p = source.interner_mut().intern_data_property("p");
    let q = source.interner_mut().intern_data_property("q");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::DataHasValue(p, Literal::int_literal("1")),
    ));
    source.add_axiom(Axiom::SubDataPropertyOf(p, q));
    source.add_axiom(Axiom::DataPropertyDomain(q, Concept::Named(domain)));
    source.add_axiom(Axiom::DataPropertyRange(
        q,
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MinInclusive, Literal::int_literal("1"))],
        },
    ));
    source.add_axiom(Axiom::FunctionalDataProperty(q));
    let source = Arc::new(source);
    let certificate = checked(&source, a, None).unwrap();
    assert!(certificate.classes().contains(&domain));
    assert_eq!(certificate.data().len(), 2);
}

#[test]
fn violated_data_range_rejects_the_proposal() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let p = source.interner_mut().intern_data_property("p");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::DataHasValue(p, Literal::int_literal("1")),
    ));
    source.add_axiom(Axiom::DataPropertyRange(
        p,
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MinInclusive, Literal::int_literal("2"))],
        },
    ));
    assert!(checked(&Arc::new(source), a, None).is_none());
}

#[test]
fn exact_integer_minimum_maximum_and_universal_are_jointly_checked() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let p = source.interner_mut().intern_data_property("p");
    let bounded = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (Facet::MinInclusive, Literal::int_literal("1001")),
            (Facet::MaxInclusive, Literal::int_literal("1003")),
        ],
    };
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::DataMinCardinality(3, p, bounded.clone()),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::DataAllValuesFrom(p, bounded.clone()),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::DataMaxCardinality(3, p, bounded),
    ));
    let source = Arc::new(source);
    let certificate = checked(&source, a, None).unwrap();
    assert_eq!(certificate.data().len(), 3);
    assert_eq!(
        certificate
            .data()
            .iter()
            .map(|atom| atom.value.lexical.as_str())
            .collect::<Vec<_>>(),
        ["1001", "1002", "1003"]
    );
}

#[test]
fn empty_object_neighborhood_honors_boolean_restrictions_and_rbox_shape() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let b = source.interner_mut().intern_concept("B");
    let c = source.interner_mut().intern_concept("C");
    let r = Role::Atomic(source.interner_mut().intern_role("r"));
    let s = Role::Atomic(source.interner_mut().intern_role("s"));
    let t = Role::Atomic(source.interner_mut().intern_role("t"));
    source.extend_axioms([
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::Forall(r, Box::new(Concept::Named(b))),
        ),
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::Not(Box::new(Concept::Exists(
                s.invert(),
                Box::new(Concept::Named(c)),
            ))),
        ),
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::AtMost(0, t, Box::new(Concept::Top)),
        ),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![r, s]), t),
        Axiom::EquivalentObjectProperties(vec![r, s]),
        Axiom::DisjointObjectProperties(vec![r, t]),
        Axiom::InverseObjectProperties(s, t),
        Axiom::ObjectPropertyDomain(r, Concept::Named(b)),
        Axiom::ObjectPropertyRange(r, Concept::Named(c)),
        Axiom::FunctionalObjectProperty(r),
        Axiom::InverseFunctionalObjectProperty(s),
        Axiom::IrreflexiveObjectProperty(t),
        Axiom::SymmetricObjectProperty(r),
        Axiom::AsymmetricObjectProperty(s),
        Axiom::TransitiveObjectProperty(t),
    ]);
    let source = Arc::new(source);
    let certificate = checked(&source, a, None).unwrap();
    assert_eq!(certificate.classes(), &[a]);
    assert!(certificate.data().is_empty());
}

#[test]
fn nominal_closure_is_checked_at_the_fresh_point() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let individual = source.interner_mut().intern_individual("old");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Top,
        Concept::Nominal(individual),
    ));
    assert!(checked(&Arc::new(source), a, None).is_none());
}

#[test]
fn forbidden_nonlocal_constructors_decline_the_whole_source() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let role = source.interner_mut().intern_role("r");
    source.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(role)));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let individual = source.interner_mut().intern_individual("old");
    source.add_axiom(Axiom::HasKey(Concept::Named(a), Vec::new(), Vec::new()));
    source.add_axiom(Axiom::ClassAssertion(Concept::Named(a), individual));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::Forall(Role::Top, Box::new(Concept::Top)),
    ));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    source.add_axiom(Axiom::DatatypeDefinition(
        Datatype::Custom("urn:test:custom".into()),
        DataRange::Datatype(Datatype::Integer),
    ));
    assert!(checked(&Arc::new(source), a, None).is_some());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let p = source.interner_mut().intern_data_property("p");
    source.add_axiom(Axiom::DataPropertyRange(
        p,
        DataRange::Datatype(Datatype::Custom("urn:test:custom".into())),
    ));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    source
        .interner_mut()
        .intern_data_property("http://www.w3.org/2002/07/owl#topDataProperty");
    assert!(checked(&Arc::new(source), a, None).is_none());
}

#[test]
fn custom_datatype_definitions_drive_checked_fresh_point_witnesses() {
    let mut source = Ontology::new();
    let request = source.interner_mut().intern_concept("Request");
    let ready = source.interner_mut().intern_concept("Ready");
    let sensor = source.interner_mut().intern_data_property("sensor");
    let narrow = Datatype::Custom("urn:test:narrow".into());
    let alias = Datatype::Custom("urn:test:alias".into());
    source.add_axiom(Axiom::DatatypeDefinition(
        narrow.clone(),
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![
                (Facet::MinInclusive, Literal::int_literal("1")),
                (Facet::MaxInclusive, Literal::int_literal("2")),
            ],
        },
    ));
    source.add_axiom(Axiom::DatatypeDefinition(
        alias.clone(),
        DataRange::Datatype(narrow),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(request),
        Concept::DataMinCardinality(2, sensor, DataRange::Datatype(alias)),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(Datatype::Integer)),
        Concept::Named(ready),
    ));
    let source = Arc::new(source);
    let certificate = checked(&source, request, None).unwrap();
    assert_eq!(certificate.data().len(), 2);
    assert!(certificate.classes().contains(&ready));
    assert!(
        certificate
            .data()
            .iter()
            .all(|atom| atom.value.datatype.is_integer_family())
    );
}

#[test]
fn custom_datatype_cycles_duplicates_and_unknown_names_fail_closed() {
    for case in 0..3 {
        let mut source = Ontology::new();
        let request = source.interner_mut().intern_concept("Request");
        let sensor = source.interner_mut().intern_data_property("sensor");
        let a = Datatype::Custom("urn:test:a".into());
        if case != 2 {
            source.add_axiom(Axiom::DatatypeDefinition(
                a.clone(),
                if case == 0 {
                    DataRange::Datatype(a.clone())
                } else {
                    DataRange::Datatype(Datatype::Integer)
                },
            ));
        }
        if case == 1 {
            source.add_axiom(Axiom::DatatypeDefinition(
                a.clone(),
                DataRange::Datatype(Datatype::String),
            ));
        }
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(a)),
        ));
        let source = Arc::new(source);
        let result = propose(
            Arc::clone(&source),
            &CheckerRegistry::new(),
            request,
            None,
            ExtensionLimits::default(),
            None,
        );
        if case < 2 {
            assert!(
                matches!(result, Err(ExtensionMiss::Unsupported)),
                "case {case}"
            );
        } else {
            assert!(result.unwrap().is_empty(), "case {case}");
        }
    }
}

#[test]
fn foreign_owner_malformed_assignment_limits_and_cancellation_fail_closed() {
    let fixture = integer_fixture(1);
    let registry = CheckerRegistry::new();
    let limits = ExtensionLimits::default();
    let proposal = propose(
        Arc::clone(&fixture.source),
        &registry,
        fixture.request,
        None,
        limits,
        None,
    )
    .unwrap()
    .remove(0);
    let foreign = Arc::new((*fixture.source).clone());
    let stale_authority =
        crate::services::CheckedConsistency::for_extension_test(Arc::clone(&fixture.source));
    let foreign_proposal = TypeExtensionProposal::untrusted(
        Arc::clone(&foreign),
        vec![fixture.request],
        Vec::new(),
        fixture.request,
        None,
    );
    assert!(matches!(
        verify(
            &foreign,
            &stale_authority,
            &registry,
            foreign_proposal,
            limits,
            None,
        ),
        Err(ExtensionMiss::SourceMismatch)
    ));
    assert!(matches!(
        verify_for_test(&foreign, &registry, proposal, limits, None),
        Err(ExtensionMiss::SourceMismatch)
    ));

    let malformed = TypeExtensionProposal::untrusted(
        Arc::clone(&fixture.source),
        vec![ConceptName::from_raw(u32::MAX)],
        Vec::new(),
        fixture.request,
        None,
    );
    assert!(matches!(
        verify_for_test(&fixture.source, &registry, malformed, limits, None),
        Err(ExtensionMiss::Malformed)
    ));

    let tiny = ExtensionLimits { work: 0, ..limits };
    assert!(matches!(
        propose(
            Arc::clone(&fixture.source),
            &registry,
            fixture.request,
            None,
            tiny,
            None,
        ),
        Err(ExtensionMiss::Budget)
    ));

    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        propose(
            Arc::clone(&fixture.source),
            &registry,
            fixture.request,
            None,
            limits,
            Some(&token),
        ),
        Err(ExtensionMiss::Cancelled)
    ));

    let proposal = TypeExtensionProposal::untrusted(
        Arc::clone(&fixture.source),
        vec![fixture.request],
        Vec::new(),
        fixture.request,
        None,
    );
    assert!(matches!(
        verify_for_test(&fixture.source, &registry, proposal, limits, Some(&token),),
        Err(ExtensionMiss::Cancelled)
    ));
}

#[test]
fn proposal_and_replay_share_one_aggregate_budget() {
    let mut source = Ontology::new();
    let class = source.interner_mut().intern_concept("A");
    let source = Arc::new(source);
    let registry = CheckerRegistry::new();
    let limits = ExtensionLimits {
        alternatives: 1,
        work: 1,
        ..ExtensionLimits::default()
    };
    let mut budget = Budget::new(limits, None);
    let proposal = propose_with_budget(Arc::clone(&source), &registry, class, None, &mut budget)
        .unwrap()
        .remove(0);
    assert_eq!(budget.work(), 1);
    let consistency = crate::services::CheckedConsistency::for_extension_test(Arc::clone(&source));
    assert!(matches!(
        verify_with_budget(&source, &consistency, &registry, proposal, &mut budget),
        Err(ExtensionMiss::Budget)
    ));
    assert!(budget.exhausted());

    let limits = ExtensionLimits {
        alternatives: 2,
        work: 1,
        ..ExtensionLimits::default()
    };
    let mut budget = Budget::new(limits, None);
    assert!(matches!(
        propose_with_budget(source, &registry, class, None, &mut budget),
        Err(ExtensionMiss::Budget)
    ));
    assert!(budget.exhausted());
}

#[test]
fn malformed_local_data_and_endpoints_are_rejected_before_replay() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let b = source.interner_mut().intern_concept("B");
    let p = source.interner_mut().intern_data_property("p");
    let source = Arc::new(source);
    let registry = CheckerRegistry::new();
    let limits = ExtensionLimits::default();

    for proposal in [
        TypeExtensionProposal::untrusted(Arc::clone(&source), vec![a, a], Vec::new(), a, None),
        TypeExtensionProposal::untrusted(Arc::clone(&source), vec![a, b], Vec::new(), a, Some(b)),
        TypeExtensionProposal::untrusted(
            Arc::clone(&source),
            vec![a],
            vec![LocalDataAtom {
                property: p,
                value: Literal::int_literal("+01"),
            }],
            a,
            None,
        ),
        TypeExtensionProposal::untrusted(
            Arc::clone(&source),
            vec![a],
            vec![
                LocalDataAtom {
                    property: p,
                    value: Literal::int_literal("2"),
                },
                LocalDataAtom {
                    property: p,
                    value: Literal::int_literal("1"),
                },
            ],
            a,
            None,
        ),
    ] {
        assert!(matches!(
            verify_for_test(&source, &registry, proposal, limits, None),
            Err(ExtensionMiss::Malformed)
        ));
    }
}

#[test]
fn independent_limits_cover_depth_bytes_classes_and_data_atoms() {
    let registry = CheckerRegistry::new();
    let limits = ExtensionLimits::default();

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let b = source.interner_mut().intern_concept("B");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::Not(Box::new(Concept::Not(Box::new(Concept::Named(b))))),
    ));
    let source = Arc::new(source);
    let proposal =
        TypeExtensionProposal::untrusted(Arc::clone(&source), vec![a, b], Vec::new(), a, None);
    assert!(matches!(
        verify_for_test(
            &source,
            &registry,
            proposal,
            ExtensionLimits { depth: 1, ..limits },
            None,
        ),
        Err(ExtensionMiss::Budget)
    ));
    let proposal =
        TypeExtensionProposal::untrusted(Arc::clone(&source), vec![a, b], Vec::new(), a, None);
    assert!(matches!(
        verify_for_test(
            &source,
            &registry,
            proposal,
            ExtensionLimits {
                classes: 1,
                ..limits
            },
            None,
        ),
        Err(ExtensionMiss::Unsupported)
    ));

    let mut data_source = Ontology::new();
    let c = data_source.interner_mut().intern_concept("C");
    let p = data_source.interner_mut().intern_data_property("p");
    data_source.add_axiom(Axiom::SubClassOf(
        Concept::Named(c),
        Concept::DataMinCardinality(2, p, DataRange::Datatype(Datatype::Integer)),
    ));
    let data_source = Arc::new(data_source);
    assert!(matches!(
        propose(
            Arc::clone(&data_source),
            &registry,
            c,
            None,
            ExtensionLimits {
                data_atoms: 1,
                ..limits
            },
            None,
        ),
        Err(ExtensionMiss::Budget)
    ));
    let proposal = TypeExtensionProposal::untrusted(
        Arc::clone(&data_source),
        vec![c],
        vec![LocalDataAtom {
            property: p,
            value: Literal::int_literal("1"),
        }],
        c,
        None,
    );
    assert!(matches!(
        verify_for_test(
            &data_source,
            &registry,
            proposal,
            ExtensionLimits { bytes: 0, ..limits },
            None,
        ),
        Err(ExtensionMiss::Budget)
    ));
}

#[test]
fn anonymous_source_terms_are_never_reused_as_the_fresh_point() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let anonymous = source
        .interner_mut()
        .intern_individual("_:document-scoped-anonymous");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::Not(Box::new(Concept::Nominal(anonymous))),
    ));
    let source = Arc::new(source);
    assert!(checked(&source, a, None).is_some());
}

#[test]
fn malformed_empty_and_singleton_axiom_lists_are_not_trusted() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    source.add_axiom(Axiom::EquivalentClasses(vec![Concept::Named(a)]));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    source.add_axiom(Axiom::SameIndividual(vec![IndividualName::from_raw(0)]));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let role = Role::Atomic(source.interner_mut().intern_role("r"));
    source.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![role]),
        role,
    ));
    assert!(checked(&Arc::new(source), a, None).is_none());

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let property = source.interner_mut().intern_data_property("p");
    source.add_axiom(Axiom::EquivalentDataProperties(vec![property]));
    assert!(checked(&Arc::new(source), a, None).is_none());
}

#[test]
fn exhaustive_boolean_sources_agree_with_an_independent_fresh_point_oracle() {
    fn concept_holds(concept: &Concept, a: ConceptName, b: ConceptName, bits: u8) -> bool {
        match concept {
            Concept::Top => true,
            Concept::Bottom | Concept::Nominal(_) => false,
            Concept::Named(name) if *name == a => bits & 1 != 0,
            Concept::Named(name) if *name == b => bits & 2 != 0,
            Concept::Named(_) => false,
            Concept::Not(inner) => !concept_holds(inner, a, b, bits),
            Concept::And(parts) => parts.iter().all(|part| concept_holds(part, a, b, bits)),
            Concept::Or(parts) => parts.iter().any(|part| concept_holds(part, a, b, bits)),
            other => panic!("object/data constructor outside the Boolean oracle: {other:?}"),
        }
    }
    fn axiom_holds(axiom: &Axiom, a: ConceptName, b: ConceptName, bits: u8) -> bool {
        match axiom {
            Axiom::SubClassOf(left, right) => {
                !concept_holds(left, a, b, bits) || concept_holds(right, a, b, bits)
            }
            Axiom::EquivalentClasses(parts) => parts.windows(2).all(|pair| {
                concept_holds(&pair[0], a, b, bits) == concept_holds(&pair[1], a, b, bits)
            }),
            Axiom::DisjointClasses(parts) => {
                parts
                    .iter()
                    .filter(|part| concept_holds(part, a, b, bits))
                    .count()
                    <= 1
            }
            other => panic!("axiom outside the Boolean oracle: {other:?}"),
        }
    }

    let mut accepted = 0usize;
    for mask in 0u8..64 {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        let b = source.interner_mut().intern_concept("B");
        let candidates = [
            Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)),
            Axiom::SubClassOf(Concept::Named(b), Concept::Named(a)),
            Axiom::SubClassOf(Concept::Named(a), Concept::Not(Box::new(Concept::Named(b)))),
            Axiom::SubClassOf(
                Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
                Concept::And(vec![
                    Concept::Not(Box::new(Concept::Named(a))),
                    Concept::Not(Box::new(Concept::Named(b))),
                ]),
            ),
            Axiom::EquivalentClasses(vec![
                Concept::Named(a),
                Concept::Not(Box::new(Concept::Named(b))),
            ]),
            Axiom::DisjointClasses(vec![Concept::Named(a), Concept::Named(b)]),
        ];
        for (index, axiom) in candidates.into_iter().enumerate() {
            if mask & (1 << index) != 0 {
                source.add_axiom(axiom);
            }
        }
        let has_base_model = (0u8..4).any(|bits| {
            source
                .axioms()
                .all(|(_, axiom)| axiom_holds(axiom, a, b, bits))
        });
        if !has_base_model {
            continue;
        }
        let source = Arc::new(source);
        for (positive, negative) in [(a, None), (b, None), (a, Some(b)), (b, Some(a))] {
            let Some(certificate) = checked(&source, positive, negative) else {
                continue;
            };
            accepted += 1;
            let bits = u8::from(certificate.classes().contains(&a))
                | (u8::from(certificate.classes().contains(&b)) << 1);
            assert!(
                source
                    .axioms()
                    .all(|(_, axiom)| axiom_holds(axiom, a, b, bits))
            );
            assert!(concept_holds(&Concept::Named(positive), a, b, bits));
            assert!(negative.is_none_or(|name| !concept_holds(&Concept::Named(name), a, b, bits)));
        }
    }
    assert!(
        accepted >= 32,
        "oracle exercised too few accepted points: {accepted}"
    );
}

#[test]
fn noninteger_request_points_and_cardinalities_are_checked_and_forgeries_rejected() {
    let lang_string = Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString");
    let families: Vec<(&str, DataRange, DataRange)> = vec![
        (
            "float",
            DataRange::Restriction {
                base: Datatype::Float,
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("0", Datatype::Float)),
                    (Facet::MaxInclusive, Literal::typed("-0", Datatype::Float)),
                ],
            },
            DataRange::Datatype(Datatype::Float),
        ),
        (
            "double",
            DataRange::Restriction {
                base: Datatype::Double,
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("0", Datatype::Double)),
                    (Facet::MaxInclusive, Literal::typed("-0", Datatype::Double)),
                ],
            },
            DataRange::Datatype(Datatype::Double),
        ),
        (
            "hex-empty",
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![(Facet::Length, Literal::int_literal("0"))],
            },
            DataRange::Datatype(Datatype::HexBinary),
        ),
        (
            "base64-empty",
            DataRange::Restriction {
                base: Datatype::Base64Binary,
                facets: vec![(Facet::Length, Literal::int_literal("0"))],
            },
            DataRange::Datatype(Datatype::Base64Binary),
        ),
        (
            "hex-binary",
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![(Facet::Length, Literal::int_literal("1"))],
            },
            DataRange::Datatype(Datatype::HexBinary),
        ),
        (
            "base64-binary",
            DataRange::Restriction {
                base: Datatype::Base64Binary,
                facets: vec![(Facet::Length, Literal::int_literal("1"))],
            },
            DataRange::Datatype(Datatype::Base64Binary),
        ),
        (
            "decimal",
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinExclusive,
                        Literal::typed("1.0", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxExclusive,
                        Literal::typed("2.0", Datatype::Decimal),
                    ),
                ],
            },
            DataRange::Datatype(Datatype::OwlRational),
        ),
        (
            "rational",
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("1/3", Datatype::OwlRational),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("1/3", Datatype::OwlRational),
                    ),
                ],
            },
            DataRange::Datatype(Datatype::OwlReal),
        ),
        (
            "string-pattern",
            DataRange::Restriction {
                base: Datatype::Token,
                facets: vec![
                    (Facet::Length, Literal::int_literal("4")),
                    (Facet::Pattern, Literal::string_literal("id[0-9]{2}")),
                ],
            },
            DataRange::Datatype(Datatype::PlainLiteral),
        ),
        (
            "anyuri-pattern",
            DataRange::Restriction {
                base: Datatype::AnyUri,
                facets: vec![
                    (Facet::Length, Literal::int_literal("6")),
                    (Facet::Pattern, Literal::string_literal("urn:[0-9]{2}")),
                ],
            },
            DataRange::Datatype(Datatype::AnyUri),
        ),
        (
            "anyuri-oneof",
            DataRange::OneOf(vec![
                Literal::typed("urn:a", Datatype::AnyUri),
                Literal::typed("relative", Datatype::AnyUri),
            ]),
            DataRange::Datatype(Datatype::AnyUri),
        ),
        (
            "xmlliteral-oneof",
            DataRange::OneOf(vec![
                Literal::typed("<reading id=\"1\"/>", Datatype::XmlLiteral),
                Literal::typed("<reading id=\"2\"/>", Datatype::XmlLiteral),
                Literal::typed("<reading id=\"3\"/>", Datatype::XmlLiteral),
            ]),
            DataRange::Datatype(Datatype::XmlLiteral),
        ),
        (
            "plainliteral-langrange",
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("2")),
                    (Facet::LangRange, Literal::string_literal("en-US")),
                ],
            },
            DataRange::Datatype(Datatype::PlainLiteral),
        ),
        (
            "temporal",
            DataRange::Restriction {
                base: Datatype::DateTimeStamp,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTimeStamp),
                    ),
                    (
                        Facet::MaxExclusive,
                        Literal::typed("2026-09-19T01:00:00Z", Datatype::DateTimeStamp),
                    ),
                ],
            },
            DataRange::Datatype(Datatype::DateTime),
        ),
    ];

    for (label, narrow, wide) in families {
        let mut source = Ontology::new();
        let request = source.interner_mut().intern_concept("Request");
        let mut options_a = Vec::new();
        let mut options_b = Vec::new();
        let mut ready = Vec::new();
        for axis in 0..16 {
            let a = source
                .interner_mut()
                .intern_concept(&format!("OptionA{axis}"));
            let b = source
                .interner_mut()
                .intern_concept(&format!("OptionB{axis}"));
            let r = source
                .interner_mut()
                .intern_concept(&format!("Ready{axis}"));
            let prop = source
                .interner_mut()
                .intern_data_property(&format!("sensor{axis}"));
            source.add_axiom(Axiom::DisjointClasses(vec![
                Concept::Named(a),
                Concept::Named(b),
            ]));
            source.add_axiom(Axiom::SubClassOf(
                Concept::Named(request),
                Concept::DataMinCardinality(2, prop, narrow.clone()),
            ));
            source.add_axiom(Axiom::SubClassOf(
                Concept::DataSomeValuesFrom(prop, wide.clone()),
                Concept::Named(r),
            ));
            source.add_axiom(Axiom::SubClassOf(
                Concept::Named(request),
                Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
            ));
            options_a.push(a);
            options_b.push(b);
            ready.push(r);
        }
        let source = Arc::new(source);
        // Singleton rational and zero-octet binary ranges cannot supply two values.
        if matches!(label, "rational" | "hex-empty" | "base64-empty") {
            assert!(
                checked(&source, request, None).is_none(),
                "{label} singleton must not witness 2 distinct values"
            );
            continue;
        }
        let cert = checked(&source, request, None)
            .unwrap_or_else(|| panic!("expected checked 16-axis extension for {label}"));
        assert_eq!(cert.data().len(), 32, "{label}");
        assert!(ready.iter().all(|c| cert.classes().contains(c)), "{label}");
        assert!(
            checked(&source, request, Some(options_a[0])).is_some(),
            "{label} deny OptionA0"
        );
        assert!(
            checked(&source, request, Some(options_b[0])).is_some(),
            "{label} deny OptionB0"
        );
        assert!(
            checked(&source, request, Some(ready[0])).is_none(),
            "{label} must not deny entailed Ready0"
        );
    }

    // Non-canonical and abstract-carrier witness literals must be rejected by `verify`.
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let p = source.interner_mut().intern_data_property("p");
    let source = Arc::new(source);
    let registry = CheckerRegistry::new();
    let limits = ExtensionLimits::default();
    for bad_literal in [
        Literal::typed("2/4", Datatype::OwlRational),
        Literal::typed("hello@", Datatype::PlainLiteral),
        Literal::typed("hello", lang_string).with_lang("EN"),
        Literal::typed("0.5", Datatype::OwlReal),
        Literal::typed("raw", Datatype::RdfsLiteral),
        Literal::typed("\0", Datatype::AnyUri),
        Literal::typed("<unclosed>", Datatype::XmlLiteral),
        Literal::typed("nan", Datatype::Float),
        Literal::typed("abc", Datatype::HexBinary),
        Literal::typed("AB==", Datatype::Base64Binary),
    ] {
        let proposal = TypeExtensionProposal::untrusted(
            Arc::clone(&source),
            vec![a],
            vec![LocalDataAtom {
                property: p,
                value: bad_literal.clone(),
            }],
            a,
            None,
        );
        assert!(
            matches!(
                verify_for_test(&source, &registry, proposal, limits, None),
                Err(ExtensionMiss::Malformed)
            ),
            "bad witness literal {bad_literal:?} was accepted"
        );
    }
}
