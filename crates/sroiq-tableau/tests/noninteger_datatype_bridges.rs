//! End-to-end classification, realization, incremental ABox delta, explanation,
//! and premise-deletion countermodel tests across 16-axis non-integer datatype
//! bridge workloads (`decimal`, `rational`, `string`, `temporal`, `hexBinary`,
//! `base64Binary`).

use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::services::{ReasonerSession, SubsumptionResult};
use sroiq_tableau::{Consistency, EntailmentQuery, ForallMode};
use std::collections::BTreeSet;

struct NonIntegerWorkload {
    label: &'static str,
    ontology: Ontology,
    request: ConceptName,
    individual: IndividualName,
    options_a: Vec<ConceptName>,
    options_b: Vec<ConceptName>,
    ready: Vec<ConceptName>,
    axis0_premises: (AxiomId, AxiomId),
}

fn build_axis_workload(
    label: &'static str,
    axes: usize,
    producer_range: DataRange,
    consumer_range: DataRange,
) -> NonIntegerWorkload {
    let mut ontology = Ontology::new();
    let prefix = format!("urn:noninteger-bridges:{label}:");
    let request = ontology
        .interner_mut()
        .intern_concept(&format!("{prefix}Request"));
    let individual = ontology
        .interner_mut()
        .intern_individual(&format!("{prefix}request"));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(request), individual));

    let mut options_a = Vec::with_capacity(axes);
    let mut options_b = Vec::with_capacity(axes);
    let mut ready = Vec::with_capacity(axes);
    let mut axis0_premises = None;

    for axis in 0..axes {
        let a = ontology
            .interner_mut()
            .intern_concept(&format!("{prefix}OptionA{axis}"));
        let b = ontology
            .interner_mut()
            .intern_concept(&format!("{prefix}OptionB{axis}"));
        let r = ontology
            .interner_mut()
            .intern_concept(&format!("{prefix}Ready{axis}"));
        let prop = ontology
            .interner_mut()
            .intern_data_property(&format!("{prefix}sensor{axis}"));

        ontology.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(a),
            Concept::Named(b),
        ]));
        let prod_id = ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::DataSomeValuesFrom(prop, producer_range.clone()),
        ));
        let cons_id = ontology.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(prop, consumer_range.clone()),
            Concept::Named(r),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        ));
        if axis == 0 {
            axis0_premises = Some((prod_id, cons_id));
        }
        options_a.push(a);
        options_b.push(b);
        ready.push(r);
    }

    NonIntegerWorkload {
        label,
        ontology,
        request,
        individual,
        options_a,
        options_b,
        ready,
        axis0_premises: axis0_premises.expect("axis 0 exists"),
    }
}

fn all_workloads(axes: usize) -> Vec<NonIntegerWorkload> {
    vec![
        build_axis_workload(
            "float",
            axes,
            DataRange::Restriction {
                base: Datatype::Float,
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("1.25", Datatype::Float)),
                    (Facet::MaxInclusive, Literal::typed("3.75", Datatype::Float)),
                ],
            },
            DataRange::Restriction {
                base: Datatype::Float,
                facets: vec![
                    (Facet::MinExclusive, Literal::typed("0", Datatype::Float)),
                    (Facet::MaxExclusive, Literal::typed("5", Datatype::Float)),
                ],
            },
        ),
        build_axis_workload(
            "double",
            axes,
            DataRange::Restriction {
                base: Datatype::Double,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("1.25", Datatype::Double),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("3.75", Datatype::Double),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::Double,
                facets: vec![
                    (Facet::MinExclusive, Literal::typed("0", Datatype::Double)),
                    (Facet::MaxExclusive, Literal::typed("5", Datatype::Double)),
                ],
            },
        ),
        build_axis_workload(
            "hex-binary",
            axes,
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![(Facet::Length, Literal::int_literal("3"))],
            },
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("1")),
                    (Facet::MaxLength, Literal::int_literal("5")),
                ],
            },
        ),
        build_axis_workload(
            "base64-binary",
            axes,
            DataRange::Restriction {
                base: Datatype::Base64Binary,
                facets: vec![(Facet::Length, Literal::int_literal("3"))],
            },
            DataRange::Restriction {
                base: Datatype::Base64Binary,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("1")),
                    (Facet::MaxLength, Literal::int_literal("5")),
                ],
            },
        ),
        build_axis_workload(
            "decimal",
            axes,
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("1.25", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("3.75", Datatype::Decimal),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("0.0", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("5.0", Datatype::Decimal),
                    ),
                ],
            },
        ),
        build_axis_workload(
            "rational",
            axes,
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("1/3", Datatype::OwlRational),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("2/3", Datatype::OwlRational),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![
                    (
                        Facet::MinExclusive,
                        Literal::typed("0/1", Datatype::OwlRational),
                    ),
                    (
                        Facet::MaxExclusive,
                        Literal::typed("1/1", Datatype::OwlRational),
                    ),
                ],
            },
        ),
        build_axis_workload(
            "string",
            axes,
            DataRange::Restriction {
                base: Datatype::Token,
                facets: vec![
                    (Facet::Length, Literal::int_literal("5")),
                    (Facet::Pattern, Literal::string_literal("sig[0-9]{2}")),
                ],
            },
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("3")),
                    (Facet::MaxLength, Literal::int_literal("8")),
                    (Facet::Pattern, Literal::string_literal("sig[0-9]{2}")),
                ],
            },
        ),
        build_axis_workload(
            "temporal",
            axes,
            DataRange::Restriction {
                base: Datatype::DateTimeStamp,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTimeStamp),
                    ),
                    (
                        Facet::MaxExclusive,
                        Literal::typed("2026-09-19T12:00:00Z", Datatype::DateTimeStamp),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTime),
                )],
            },
        ),
    ]
}

#[test]
fn sixteen_axis_noninteger_workloads_close_classification_realization_and_edits() {
    for (mode, axes) in [(ForallMode::FullBfs, 16usize), (ForallMode::Incremental, 4)] {
        for workload in all_workloads(axes) {
            let mut session = ReasonerSession::from_ontology(workload.ontology.clone())
                .unwrap()
                .with_finite_models(true)
                .with_countermodel_reuse(true)
                .with_conditioned_models(true)
                .with_forall_mode(mode);

            assert_eq!(
                session.check_consistency(),
                Consistency::Consistent,
                "{} ({mode:?})",
                workload.label
            );

            let hierarchy = session
                .classify_with_threads(2)
                .unwrap_or_else(|e| panic!("classify {} ({mode:?}): {e:?}", workload.label));
            assert!(hierarchy.unsatisfiable.is_empty(), "{}", workload.label);
            let direct: BTreeSet<(ConceptName, ConceptName)> =
                hierarchy.direct_subsumptions.iter().copied().collect();
            for &r in &workload.ready {
                assert!(
                    direct.contains(&(workload.request, r)),
                    "{} ({mode:?}) missing direct Request <= Ready",
                    workload.label
                );
            }
            for (&a, &b) in workload.options_a.iter().zip(&workload.options_b) {
                assert_eq!(
                    session.is_named_subsumed_by(workload.request, a).unwrap(),
                    SubsumptionResult::NotSubsumed,
                    "{} ({mode:?})",
                    workload.label
                );
                assert_eq!(
                    session.is_named_subsumed_by(workload.request, b).unwrap(),
                    SubsumptionResult::NotSubsumed,
                    "{} ({mode:?})",
                    workload.label
                );
            }

            let base_realization = session
                .realize_with_threads(2)
                .unwrap_or_else(|e| panic!("realize {} ({mode:?}): {e:?}", workload.label));
            let base_types: BTreeSet<ConceptName> = base_realization
                .assertions
                .iter()
                .filter_map(|&(c, i)| (i == workload.individual).then_some(c))
                .collect();
            assert_eq!(
                base_types,
                BTreeSet::from([workload.request]),
                "{} ({mode:?}) direct types before edit",
                workload.label
            );
            for &r in &workload.ready {
                assert!(
                    session
                        .is_instance_of(workload.individual, &Concept::Named(r))
                        .unwrap(),
                    "{} ({mode:?}) entailed Ready instance",
                    workload.label
                );
            }
            assert!(
                !session
                    .is_instance_of(workload.individual, &Concept::Named(workload.options_a[0]))
                    .unwrap()
            );

            // Assert OptionA0(request) -> breaks axis-0 symmetry, keeps Ready0..15.
            let assert_a0 =
                Axiom::ClassAssertion(Concept::Named(workload.options_a[0]), workload.individual);
            session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![assert_a0.clone()],
                    removes: vec![],
                })
                .unwrap();
            let added_realization = session.realize_with_threads(2).unwrap();
            let added_types: BTreeSet<ConceptName> = added_realization
                .assertions
                .iter()
                .filter_map(|&(c, i)| (i == workload.individual).then_some(c))
                .collect();
            assert_eq!(
                added_types,
                BTreeSet::from([workload.request, workload.options_a[0]]),
                "{} ({mode:?}) direct types after adding OptionA0",
                workload.label
            );
            assert!(
                !session
                    .is_instance_of(workload.individual, &Concept::Named(workload.options_b[0]))
                    .unwrap()
            );

            // Retract OptionA0(request) -> restores exact base direct types.
            session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![],
                    removes: vec![assert_a0],
                })
                .unwrap();
            let restored = session.realize_with_threads(2).unwrap();
            assert_eq!(
                restored.assertions, base_realization.assertions,
                "{} ({mode:?}) retraction must restore exact base realization",
                workload.label
            );

            // Explanations & minimal justification lift exact bridge source AxiomIds.
            let live = session.current_ontology();
            let explanation = session
                .explain_named_subsumption(workload.request, workload.ready[0])
                .unwrap()
                .expect("entailed subsumption has an explanation");
            let expected_support =
                BTreeSet::from([workload.axis0_premises.0, workload.axis0_premises.1]);
            let explanation_ids = explanation.source_axiom_ids(&live);
            assert!(
                explanation_ids.is_superset(&expected_support),
                "{} ({mode:?}) explanation support {explanation_ids:?} must contain {expected_support:?}",
                workload.label
            );
            assert!(
                explanation_ids.iter().all(|id| live.axiom(*id).is_some()),
                "{} ({mode:?}) explanation must cite only live source axioms",
                workload.label
            );
            let minimal = session
                .find_one_minimal_justification(&EntailmentQuery::NamedSubsumption {
                    sub: workload.request,
                    sup: workload.ready[0],
                })
                .unwrap()
                .expect("entailed subsumption has a minimal justification");
            assert_eq!(
                minimal, expected_support,
                "{} ({mode:?}) minimal justification",
                workload.label
            );
        }
    }
}

#[test]
fn premise_deletion_flips_noninteger_bridges_to_validated_countermodels() {
    use sroiq_syntax::datatype::CheckerRegistry;

    let registry = CheckerRegistry::new();
    for (label, producer_range, consumer_range, witness) in [
        (
            "hex-binary",
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![(Facet::Length, Literal::int_literal("3"))],
            },
            DataRange::Restriction {
                base: Datatype::HexBinary,
                facets: vec![(Facet::MinLength, Literal::int_literal("1"))],
            },
            Literal::typed("010203", Datatype::HexBinary),
        ),
        (
            "base64-binary",
            DataRange::Restriction {
                base: Datatype::Base64Binary,
                facets: vec![(Facet::Length, Literal::int_literal("3"))],
            },
            DataRange::Restriction {
                base: Datatype::Base64Binary,
                facets: vec![(Facet::MinLength, Literal::int_literal("1"))],
            },
            Literal::typed("AQID", Datatype::Base64Binary),
        ),
        (
            "decimal",
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2.5", Datatype::Decimal),
                )],
            },
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("1.0", Datatype::Decimal),
                )],
            },
            Literal::typed("2.5", Datatype::Decimal),
        ),
        (
            "rational",
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2/3", Datatype::OwlRational),
                )],
            },
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("1/3", Datatype::OwlRational),
                )],
            },
            Literal::typed("2/3", Datatype::OwlRational),
        ),
        (
            "string",
            DataRange::Datatype(Datatype::NcName),
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::MinLength, Literal::int_literal("1"))],
            },
            Literal::typed("sensorA", Datatype::NcName),
        ),
        (
            "temporal",
            DataRange::Datatype(Datatype::DateTimeStamp),
            DataRange::Datatype(Datatype::DateTime),
            Literal::typed("2026-09-19T08:00:00Z", Datatype::DateTimeStamp),
        ),
    ] {
        assert_eq!(producer_range.satisfies(&witness, &registry), Ok(true));
        assert_eq!(consumer_range.satisfies(&witness, &registry), Ok(true));

        let mut base = Ontology::new();
        let req = base.interner_mut().intern_concept("Request");
        let ready = base.interner_mut().intern_concept("Ready");
        let prop = base.interner_mut().intern_data_property("sensor");
        let prod_id = base.add_axiom(Axiom::SubClassOf(
            Concept::Named(req),
            Concept::DataSomeValuesFrom(prop, producer_range.clone()),
        ));
        let cons_id = base.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(prop, consumer_range.clone()),
            Concept::Named(ready),
        ));

        let session = ReasonerSession::from_ontology(base.clone()).unwrap();
        assert_eq!(
            session.is_named_subsumed_by(req, ready).unwrap(),
            SubsumptionResult::Subsumed,
            "{label} intact bridge"
        );
        let mut intact_probe = base.clone();
        let sample = intact_probe.interner_mut().intern_individual("sample");
        intact_probe.add_axiom(Axiom::ClassAssertion(
            Concept::And(vec![
                Concept::Named(req),
                Concept::Not(Box::new(Concept::Named(ready))),
            ]),
            sample,
        ));
        assert_eq!(
            ReasonerSession::from_ontology(intact_probe)
                .unwrap()
                .check_consistency(),
            Consistency::Inconsistent,
            "{label} intact counterexample assertion must clash"
        );

        let eval_concept = |concept: &Concept, classes: &[ConceptName], data: &[Literal]| -> bool {
            match concept {
                Concept::Named(c) => classes.contains(c),
                Concept::DataSomeValuesFrom(p, range) if *p == prop => data
                    .iter()
                    .any(|lit| range.satisfies(lit, &registry).unwrap()),
                other => panic!("unexpected test concept: {other:?}"),
            }
        };
        let eval_ontology = |ont: &Ontology, classes: &[ConceptName], data: &[Literal]| -> bool {
            ont.axioms().all(|(_, ax)| match ax {
                Axiom::SubClassOf(lhs, rhs) => {
                    !eval_concept(lhs, classes, data) || eval_concept(rhs, classes, data)
                }
                other => panic!("unexpected test axiom: {other:?}"),
            })
        };

        for (omit, model_data) in [
            (prod_id, Vec::<Literal>::new()),
            (cons_id, vec![witness.clone()]),
        ] {
            let mut weakened = Ontology::with_interner(base.interner().clone());
            for (id, axiom) in base.axioms() {
                if id != omit {
                    weakened.add_axiom(axiom.clone());
                }
            }
            // Independent concrete 1-object countermodel satisfies `weakened` and violates `base`.
            let classes = [req];
            assert!(
                eval_ontology(&weakened, &classes, &model_data),
                "{label} countermodel must satisfy weakened ontology omitting {omit:?}"
            );
            assert!(
                !eval_ontology(&base, &classes, &model_data),
                "{label} countermodel must violate intact ontology"
            );

            // Full tableau reasoner (with checked extensions disabled) agrees.
            let weakened_session = ReasonerSession::from_ontology(weakened.clone())
                .unwrap()
                .with_checked_type_extensions(false);
            assert_eq!(
                weakened_session.is_named_subsumed_by(req, ready).unwrap(),
                SubsumptionResult::NotSubsumed,
                "{label} omitting premise {omit:?}"
            );
            let sample = weakened.interner_mut().intern_individual("sample");
            weakened.add_axiom(Axiom::ClassAssertion(
                Concept::And(vec![
                    Concept::Named(req),
                    Concept::Not(Box::new(Concept::Named(ready))),
                ]),
                sample,
            ));
            assert_eq!(
                ReasonerSession::from_ontology(weakened)
                    .unwrap()
                    .with_checked_type_extensions(false)
                    .check_consistency(),
                Consistency::Consistent,
                "{label} omitting premise {omit:?} must admit counterexample individual"
            );
        }
    }
}
