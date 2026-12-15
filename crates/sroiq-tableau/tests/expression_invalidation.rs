//! Support-indexed retention and edit invalidation tests for certified
//! expression discoveries, conservative definitions, and named closures.

use std::collections::BTreeSet;

use sroiq_syntax::datatype::{DataRange, Datatype};
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role, SubRoleExpression,
};
use sroiq_tableau::closure_discovery::{
    DiscoveryOptions, NamedConsequence, SupportVerification, discover_closures,
};
use sroiq_tableau::expression_discovery::{
    ExpressionBudget, ExpressionConsequence, ExpressionDiscoveryOptions, canonical_expression,
    discover_expressions,
};
use sroiq_tableau::expression_invalidation::{ClosureSupportIndex, ExpressionSupportIndex};
use sroiq_tableau::expression_naming::{NamingOptions, name_expressions};
use sroiq_tableau::{CancellationToken, Consistency, ReasonerError};

struct LensFixture {
    ontology: Ontology,
    classes: [ConceptName; 7],
    individuals: [IndividualName; 3],
    roles: [Role; 3],
    ids: [AxiomId; 12],
    expression: Concept,
    workload: Vec<ExpressionConsequence>,
}

fn build_lens() -> LensFixture {
    let mut ontology = Ontology::new();
    let classes = ["Alpha", "Beta", "X", "Y", "Signal", "Hyp", "Split"].map(|name| {
        ontology
            .interner_mut()
            .intern_concept(&format!("urn:sroiq:shared-witness-lens:{name}"))
    });
    let individuals = ["alpha", "beta", "split"].map(|name| {
        ontology
            .interner_mut()
            .intern_individual(&format!("urn:sroiq:shared-witness-lens:{name}"))
    });
    let roles = ["obs", "supports", "investigates"].map(|name| {
        Role::Atomic(
            ontology
                .interner_mut()
                .intern_role(&format!("urn:sroiq:shared-witness-lens:{name}")),
        )
    });
    let [alpha, beta, x, y, signal, hyp, split] = classes.map(Concept::Named);
    let [obs, supports, investigates] = roles;
    let expression = canonical_expression(&Concept::exists(
        obs,
        Concept::and([signal.clone(), Concept::exists(supports, hyp.clone())]),
    ))
    .unwrap();
    let axioms = [
        Axiom::SubClassOf(alpha.clone(), Concept::exists(obs, x.clone())),
        Axiom::SubClassOf(beta.clone(), Concept::exists(obs, y.clone())),
        Axiom::SubClassOf(x.clone(), signal.clone()),
        Axiom::SubClassOf(y.clone(), signal.clone()),
        Axiom::SubClassOf(x, Concept::exists(supports, hyp.clone())),
        Axiom::SubClassOf(y, Concept::exists(supports, hyp.clone())),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![obs, supports]), investigates),
        Axiom::SubClassOf(split.clone(), Concept::exists(obs, signal)),
        Axiom::SubClassOf(
            split.clone(),
            Concept::exists(obs, Concept::exists(supports, hyp.clone())),
        ),
        Axiom::ClassAssertion(alpha.clone(), individuals[0]),
        Axiom::ClassAssertion(beta.clone(), individuals[1]),
        Axiom::ClassAssertion(split.clone(), individuals[2]),
    ];
    let ids = axioms.map(|a| ontology.add_axiom(a));
    let workload = vec![
        ExpressionConsequence::Subsumption {
            sub: alpha,
            sup: expression.clone(),
        },
        ExpressionConsequence::Subsumption {
            sub: beta,
            sup: expression.clone(),
        },
        ExpressionConsequence::Instance {
            individual: individuals[0],
            class: expression.clone(),
        },
        ExpressionConsequence::Instance {
            individual: individuals[1],
            class: expression.clone(),
        },
        ExpressionConsequence::Subsumption {
            sub: split,
            sup: expression.clone(),
        },
        ExpressionConsequence::Instance {
            individual: individuals[2],
            class: expression.clone(),
        },
        ExpressionConsequence::Subsumption {
            sub: expression.clone(),
            sup: Concept::exists(investigates, hyp),
        },
    ];
    LensFixture {
        ontology,
        classes,
        individuals,
        roles,
        ids,
        expression,
        workload,
    }
}

#[test]
fn support_index_invalidates_only_dependents_on_premise_removal_and_rebinds_shifted_ids() {
    let f = build_lens();
    let mut discovery =
        discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    // Tamper with public diagnostic fields: support index must still use
    // immutable certified_support and certified_consequence!
    for closure in &mut discovery.closures {
        closure.support = BTreeSet::from([f.ids[6]]);
    }
    let index = discovery.support_index().unwrap();
    assert!(index.matches_source(&f.ontology));
    let affected = index.invalidated_by_removed_axioms(&BTreeSet::from([f.ids[4]]));
    assert!(!affected.is_empty());
    assert_eq!(
        affected,
        index
            .closures_for_axiom(f.ids[4])
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
    );

    // Build a target ontology that DELETES axiom 4 (`X ⊑ ∃supports.Hyp`), shifting
    // all subsequent AxiomIds down by 1!
    let mut edited = Ontology::with_interner(f.ontology.interner().clone());
    for (id, axiom) in f.ontology.axioms() {
        if id != f.ids[4] {
            edited.add_axiom(axiom.clone());
        }
    }
    assert_eq!(edited.len(), 11);

    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let retained = index.retain_for_snapshot(&edited, &mut budget).unwrap();
    assert!(retained.complete(), "{retained:?}");
    assert!(retained.matches_target(&edited));
    assert_eq!(retained.invalidated_missing_support, affected.len());

    // Alpha ⊑ E and E(alpha) must be gone; Beta ⊑ E, E(beta), and chain must survive
    // with shifted target AxiomIds and pass independent verify_against(&edited)!
    let alpha_sub = ExpressionConsequence::Subsumption {
        sub: Concept::Named(f.classes[0]),
        sup: f.expression.clone(),
    };
    let beta_sub = ExpressionConsequence::Subsumption {
        sub: Concept::Named(f.classes[1]),
        sup: f.expression.clone(),
    };
    let beta_inst = ExpressionConsequence::Instance {
        individual: f.individuals[1],
        class: f.expression.clone(),
    };
    let chain = ExpressionConsequence::Subsumption {
        sub: f.expression.clone(),
        sup: Concept::exists(f.roles[2], Concept::Named(f.classes[5])),
    };
    assert!(
        retained
            .retained_closures
            .iter()
            .all(|c| c.consequence != alpha_sub)
    );
    let rebound_beta = retained
        .retained_closures
        .iter()
        .find(|c| c.consequence == beta_sub)
        .expect("Beta <= E must survive deleting X's axiom");
    // Original support was {1, 3, 5}; after deleting index 4, index 5 shifts to 4!
    assert_eq!(
        rebound_beta.support,
        BTreeSet::from([
            AxiomId::from_raw(1),
            AxiomId::from_raw(3),
            AxiomId::from_raw(4),
        ])
    );
    let rebound_beta_inst = retained
        .retained_closures
        .iter()
        .find(|c| c.consequence == beta_inst)
        .expect("E(beta) must survive");
    // Original support was {1, 3, 5, 10}; after deleting index 4, {1, 3, 4, 9}!
    assert_eq!(
        rebound_beta_inst.support,
        BTreeSet::from([
            AxiomId::from_raw(1),
            AxiomId::from_raw(3),
            AxiomId::from_raw(4),
            AxiomId::from_raw(9),
        ])
    );
    let rebound_chain = retained
        .retained_closures
        .iter()
        .find(|c| c.consequence == chain)
        .expect("chain consequence must survive");
    // Original support was {6}; shifted to {5}!
    assert_eq!(
        rebound_chain.support,
        BTreeSet::from([AxiomId::from_raw(5)])
    );

    for closure in &retained.retained_closures {
        assert_eq!(
            closure.verify_against(&edited).unwrap(),
            SupportVerification::Verified
        );
    }
}

#[test]
fn rebinding_handles_reversed_interner_ids_and_reordered_axioms() {
    let f = build_lens();
    let discovery =
        discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    let index = ExpressionSupportIndex::from_report(&discovery).unwrap();

    // Build a fresh ontology with reversed symbol allocation order and reversed axioms!
    let mut reordered = Ontology::new();
    let rev_classes = ["Split", "Hyp", "Signal", "Y", "X", "Beta", "Alpha"].map(|name| {
        Concept::Named(
            reordered
                .interner_mut()
                .intern_concept(&format!("urn:sroiq:shared-witness-lens:{name}")),
        )
    });
    let [split, hyp, signal, y, x, beta, alpha] = rev_classes;
    let [investigates, supports, obs] = ["investigates", "supports", "obs"].map(|name| {
        Role::Atomic(
            reordered
                .interner_mut()
                .intern_role(&format!("urn:sroiq:shared-witness-lens:{name}")),
        )
    });
    let [ind_split, ind_beta, ind_alpha] = ["split", "beta", "alpha"].map(|name| {
        reordered
            .interner_mut()
            .intern_individual(&format!("urn:sroiq:shared-witness-lens:{name}"))
    });
    for axiom in [
        Axiom::ClassAssertion(split.clone(), ind_split),
        Axiom::ClassAssertion(beta.clone(), ind_beta),
        Axiom::ClassAssertion(alpha.clone(), ind_alpha),
        Axiom::SubClassOf(
            split.clone(),
            Concept::exists(obs, Concept::exists(supports, hyp.clone())),
        ),
        Axiom::SubClassOf(split, Concept::exists(obs, signal.clone())),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![obs, supports]), investigates),
        Axiom::SubClassOf(y.clone(), Concept::exists(supports, hyp.clone())),
        Axiom::SubClassOf(x.clone(), Concept::exists(supports, hyp)),
        Axiom::SubClassOf(y.clone(), signal.clone()),
        Axiom::SubClassOf(x.clone(), signal),
        Axiom::SubClassOf(beta, Concept::exists(obs, y)),
        Axiom::SubClassOf(alpha, Concept::exists(obs, x)),
    ] {
        reordered.add_axiom(axiom);
    }
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let retained = index.retain_for_snapshot(&reordered, &mut budget).unwrap();
    assert!(retained.complete(), "{retained:?}");
    assert_eq!(retained.retained_closures.len(), discovery.closures.len());
    for closure in &retained.retained_closures {
        assert_eq!(
            closure.verify_against(&reordered).unwrap(),
            SupportVerification::Verified
        );
    }
}

#[test]
fn non_monotonic_discovery_hazards_on_additions_are_invalidated_fail_closed() {
    let f = build_lens();
    let mut discovery =
        discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    let naming = name_expressions(
        &f.ontology,
        &mut discovery,
        &f.workload,
        NamingOptions::default(),
    )
    .unwrap();
    assert_eq!(naming.definitions.len(), 1);
    let index = discovery.support_index().unwrap();

    // 1. Target becomes Inconsistent -> zero closures and zero definitions retained!
    let mut inconsistent = f.ontology.clone();
    inconsistent.add_axiom(Axiom::ClassAssertion(Concept::Bottom, f.individuals[0]));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let inc_report = index
        .retain_with_definitions(
            &naming.definitions,
            &inconsistent,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert_eq!(inc_report.base_consistency, Consistency::Inconsistent);
    assert!(inc_report.retained_closures.is_empty());
    assert!(inc_report.retained_definitions.is_empty());
    assert_eq!(inc_report.invalidated_base, discovery.closures.len());
    assert_eq!(inc_report.invalidated_definitions_base, 1);

    // 2. Target becomes Unknown -> zero closures and zero definitions retained!
    let mut unknown = f.ontology.clone();
    let prop = unknown.interner_mut().intern_data_property("urn:p");
    unknown.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            prop,
            DataRange::Datatype(Datatype::Custom("urn:unknown:dt".into())),
        ),
        f.individuals[2],
    ));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let unk_report = index
        .retain_with_definitions(
            &naming.definitions,
            &unknown,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert_eq!(unk_report.base_consistency, Consistency::Unknown);
    assert!(unk_report.retained_closures.is_empty());
    assert!(unk_report.retained_definitions.is_empty());

    // 3. Added axiom makes Beta unsatisfiable (`Beta ⊑ ⊥`, after removing `Beta(beta)`):
    //    Beta's TBox support {1, 3, 5} is still present, yet `Beta ⊑ E` is now vacuous!
    let mut vacuous_beta = Ontology::with_interner(f.ontology.interner().clone());
    for (id, axiom) in f.ontology.axioms() {
        if id != f.ids[10] {
            vacuous_beta.add_axiom(axiom.clone());
        }
    }
    vacuous_beta.add_axiom(Axiom::SubClassOf(
        Concept::Named(f.classes[1]),
        Concept::Bottom,
    ));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let vac_report = index
        .retain_for_snapshot(&vacuous_beta, &mut budget)
        .unwrap();
    assert!(vac_report.complete());
    assert!(vac_report.invalidated_unsatisfiable_antecedent > 0);
    assert!(vac_report.retained_closures.iter().all(|c| !matches!(
        &c.consequence,
        ExpressionConsequence::Subsumption { sub, .. } if sub == &Concept::Named(f.classes[1])
    )));

    // 4. Added axiom directly asserts `Alpha ⊑ E`: no longer an unasserted discovery!
    let mut now_asserted = f.ontology.clone();
    let alpha_lens = ExpressionConsequence::Subsumption {
        sub: Concept::Named(f.classes[0]),
        sup: f.expression.clone(),
    };
    now_asserted.add_axiom(Axiom::SubClassOf(
        Concept::Named(f.classes[0]),
        f.expression.clone(),
    ));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let asserted_report = index
        .retain_for_snapshot(&now_asserted, &mut budget)
        .unwrap();
    assert!(asserted_report.complete());
    assert!(asserted_report.invalidated_now_asserted >= 1);
    assert!(
        asserted_report
            .retained_closures
            .iter()
            .all(|c| c.consequence != alpha_lens)
    );
}

#[test]
fn conservative_definitions_survive_benign_edits_and_invalidate_on_collision_or_equivalence() {
    let f = build_lens();
    let mut discovery =
        discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    let naming = name_expressions(
        &f.ontology,
        &mut discovery,
        &f.workload,
        NamingOptions::default(),
    )
    .unwrap();
    let def = &naming.definitions[0];
    let index = discovery.support_index().unwrap();

    // 1. Benign edit (adding an unrelated individual/assertion) retains the definition!
    let mut benign = f.ontology.clone();
    let extra_ind = benign.interner_mut().intern_individual("urn:extra");
    benign.add_axiom(Axiom::ClassAssertion(Concept::Top, extra_ind));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let ok_report = index
        .retain_with_definitions(
            &naming.definitions,
            &benign,
            Some(&f.workload),
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert!(ok_report.complete(), "{ok_report:?}");
    assert_eq!(ok_report.retained_definitions.len(), 1);
    assert_eq!(ok_report.retained_definitions[0].name_iri, def.name_iri);
    assert_eq!(ok_report.retained_definitions[0].gain, 33);

    // 2. Target claims the fresh definition IRI -> invalidated_definitions_collision!
    let mut colliding = f.ontology.clone();
    colliding.interner_mut().intern_concept(&def.name_iri);
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let col_report = index
        .retain_with_definitions(
            &naming.definitions,
            &colliding,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert!(col_report.retained_definitions.is_empty());
    assert_eq!(col_report.invalidated_definitions_collision, 1);

    // 3. Target adds an equivalent named class -> invalidated_definitions_equivalent!
    let mut equiv = f.ontology.clone();
    let existing = equiv.interner_mut().intern_concept("urn:ExistingLens");
    equiv.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(existing),
        f.expression.clone(),
    ]));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let eq_report = index
        .retain_with_definitions(
            &naming.definitions,
            &equiv,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert!(eq_report.retained_definitions.is_empty());
    assert_eq!(eq_report.invalidated_definitions_equivalent, 1);

    // 4. Target makes E universal (`Top ⊑ E`) -> invalidated_definitions_universal!
    let mut universal = f.ontology.clone();
    universal.add_axiom(Axiom::SubClassOf(Concept::Top, f.expression.clone()));
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let univ_report = index
        .retain_with_definitions(
            &naming.definitions,
            &universal,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert!(univ_report.retained_definitions.is_empty());
    assert_eq!(univ_report.invalidated_definitions_universal, 1);

    // 5. Removing Alpha, Beta, and chain premises leaves 0 certified contexts for E
    //    -> invalidated_definitions_insufficient_contexts!
    let mut stripped = Ontology::with_interner(f.ontology.interner().clone());
    for (id, axiom) in f.ontology.axioms() {
        if ![f.ids[0], f.ids[1], f.ids[6]].contains(&id) {
            stripped.add_axiom(axiom.clone());
        }
    }
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    let ctx_report = index
        .retain_with_definitions(
            &naming.definitions,
            &stripped,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            None,
        )
        .unwrap();
    assert!(ctx_report.retained_definitions.is_empty());
    assert_eq!(ctx_report.invalidated_definitions_insufficient_contexts, 1);

    // 6. Cancellation token observed cleanly!
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    let mut budget = ExpressionBudget::new(4_096, 200_000);
    assert!(matches!(
        index.retain_with_definitions(
            &naming.definitions,
            &benign,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            &mut budget,
            Some(&cancelled),
        ),
        Err(ReasonerError::Cancelled)
    ));
}

#[test]
fn named_closure_support_index_invalidates_deleted_premises_and_rebinds_survivors() {
    let mut source = Ontology::new();
    let [a, b, c, d, e] = ["urn:A", "urn:B", "urn:C", "urn:D", "urn:E"]
        .map(|n| source.interner_mut().intern_concept(n));
    let ind = source.interner_mut().intern_individual("urn:i");
    let ab = source.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)));
    let bc = source.add_axiom(Axiom::SubClassOf(Concept::Named(b), Concept::Named(c)));
    let de = source.add_axiom(Axiom::SubClassOf(Concept::Named(d), Concept::Named(e)));
    let ec = source.add_axiom(Axiom::SubClassOf(Concept::Named(e), Concept::Named(c)));
    let ai = source.add_axiom(Axiom::ClassAssertion(Concept::Named(a), ind));
    let _ = (ab, de, ec, ai);

    let report = discover_closures(&source, DiscoveryOptions::default()).unwrap();
    assert!(report.complete());
    let index = ClosureSupportIndex::from_report(&report).unwrap();
    assert!(
        !index
            .invalidated_by_removed_axioms(&BTreeSet::from([bc]))
            .is_empty()
    );

    // Remove `B ⊑ C`: `A ⊑ C` and `C(i)` are invalidated, while `D ⊑ C` and `B(i)` survive!
    let mut edited = Ontology::with_interner(source.interner().clone());
    for (id, axiom) in source.axioms() {
        if id != bc {
            edited.add_axiom(axiom.clone());
        }
    }
    let retained = index.retain_for_snapshot(&edited, 256).unwrap();
    assert!(retained.complete());
    assert!(retained.invalidated_missing_support >= 2);
    assert!(
        retained
            .retained_closures
            .iter()
            .any(|cl| { cl.consequence == NamedConsequence::Subsumption { sub: d, sup: c } })
    );
    assert!(retained.retained_closures.iter().any(|cl| {
        cl.consequence
            == NamedConsequence::Instance {
                individual: ind,
                class: b,
            }
    }));
    assert!(retained.retained_closures.iter().all(|cl| {
        cl.consequence != NamedConsequence::Subsumption { sub: a, sup: c }
            && cl.consequence
                != NamedConsequence::Instance {
                    individual: ind,
                    class: c,
                }
    }));
    for closure in &retained.retained_closures {
        assert_eq!(
            closure.verify_against(&edited).unwrap(),
            SupportVerification::Verified
        );
    }
}
