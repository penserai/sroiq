//! Conservative naming adds abbreviations only after source certification and
//! positive compression on distinct queries chosen independently of candidates.

use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::expression_discovery::{
    ExpressionConsequence as Query, ExpressionDiscoveryOptions, ExpressionDiscoveryReport,
    canonical_expression, discover_expressions,
};
use sroiq_tableau::expression_naming::{
    NamingOptions, name_expressions, name_expressions_with_cancel,
};
use sroiq_tableau::{CancellationToken, ReasonerError};

fn lens() -> (Ontology, Concept, Vec<Query>) {
    let mut source = Ontology::new();
    let [alpha, beta, x, y, signal, hyp, split] =
        ["Alpha", "Beta", "X", "Y", "Signal", "Hyp", "Split"]
            .map(|s| Concept::Named(source.interner_mut().intern_concept(s)));
    let [obs, supports, investigates] = ["obs", "supports", "investigates"]
        .map(|s| Role::Atomic(source.interner_mut().intern_role(s)));
    let [a, b, c] = ["alpha", "beta", "split"].map(|s| source.interner_mut().intern_individual(s));
    let expression = canonical_expression(&Concept::exists(
        obs,
        Concept::and([signal.clone(), Concept::exists(supports, hyp.clone())]),
    ))
    .unwrap();
    for axiom in [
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
        Axiom::ClassAssertion(alpha.clone(), a),
        Axiom::ClassAssertion(beta.clone(), b),
        Axiom::ClassAssertion(split.clone(), c),
    ] {
        source.add_axiom(axiom);
    }
    let workload = vec![
        Query::Subsumption {
            sub: alpha,
            sup: expression.clone(),
        },
        Query::Subsumption {
            sub: beta,
            sup: expression.clone(),
        },
        Query::Instance {
            individual: a,
            class: expression.clone(),
        },
        Query::Instance {
            individual: b,
            class: expression.clone(),
        },
        Query::Subsumption {
            sub: split,
            sup: expression.clone(),
        },
        Query::Instance {
            individual: c,
            class: expression.clone(),
        },
        Query::Subsumption {
            sub: expression.clone(),
            sup: Concept::exists(investigates, hyp),
        },
    ];
    (source, expression, workload)
}

fn discover(source: &Ontology) -> ExpressionDiscoveryReport {
    discover_expressions(source, ExpressionDiscoveryOptions::default()).unwrap()
}

#[test]
fn lens_names_only_old_signature_with_exact_held_out_score() {
    let (source, expression, workload) = lens();
    let before = (
        source.len(),
        source.interner().concept_count(),
        source.interner().role_count(),
        source.interner().individual_count(),
    );
    let mut discovery = discover(&source);
    let calls = discovery.budget.reasoner_calls;
    let retained = discovery.budget.retained_proof_nodes;
    let report =
        name_expressions(&source, &mut discovery, &workload, NamingOptions::default()).unwrap();
    let definition = report
        .definitions
        .iter()
        .find(|d| d.expression == expression)
        .unwrap_or_else(|| panic!("no Lens name: {report:?}"));
    assert_eq!(definition.cost, 7);
    assert_eq!(definition.occurrences, 7);
    assert_eq!(definition.contexts, 7);
    assert_eq!(definition.gain, 33);
    assert!(definition.certified_contexts >= 2);
    assert!(
        source
            .interner()
            .get_concept(&definition.name_iri)
            .is_none()
    );
    assert_eq!(
        before,
        (
            source.len(),
            source.interner().concept_count(),
            source.interner().role_count(),
            source.interner().individual_count()
        )
    );
    assert!(discovery.budget.reasoner_calls > calls);
    assert_eq!(discovery.budget.retained_proof_nodes, retained);
    assert!(discovery.matches_source(&source));

    // Public diagnostic fields cannot manufacture or replace certified contexts.
    let mut changed = discover(&source);
    for closure in &mut changed.closures {
        closure.consequence = Query::Subsumption {
            sub: Concept::Top,
            sup: Concept::Bottom,
        };
        closure.support.clear();
    }
    let unchanged =
        name_expressions(&source, &mut changed, &workload, NamingOptions::default()).unwrap();
    assert_eq!(unchanged.definitions, report.definitions);
}

#[test]
fn duplicate_candidates_and_queries_do_not_manufacture_utility_or_contexts() {
    let (source, expression, workload) = lens();
    let discovery = discover(&source);
    let mut repeated_queries = discovery.clone();
    let naming = name_expressions(
        &source,
        &mut repeated_queries,
        &vec![workload[0].clone(); 100],
        NamingOptions::default(),
    )
    .unwrap();
    assert!(naming.definitions.is_empty());
    assert_eq!(naming.workload_contexts, 1);
    assert_eq!(naming.duplicate_workload_contexts, 99);

    let mut repeated_certificates = discovery;
    let certificate = repeated_certificates
        .closures
        .iter()
        .find(|c| match c.certified_consequence() {
            Query::Subsumption { sup, .. } => sup == &expression,
            _ => false,
        })
        .unwrap()
        .clone();
    repeated_certificates.closures = vec![certificate; 100];
    let naming = name_expressions(
        &source,
        &mut repeated_certificates,
        &workload,
        NamingOptions::default(),
    )
    .unwrap();
    assert!(naming.definitions.is_empty());
    assert!(naming.rejected_insufficient_contexts > 0);
}

#[test]
fn naming_budget_cancellation_and_stale_source_fail_closed() {
    let (source, _, workload) = lens();
    let discovery = discover(&source);

    let cancelled = CancellationToken::new();
    cancelled.cancel();
    let mut cancelled_disc = discovery.clone();
    assert!(matches!(
        name_expressions_with_cancel(
            &source,
            &mut cancelled_disc,
            &workload,
            NamingOptions::default(),
            std::iter::empty(),
            Some(&cancelled),
        ),
        Err(ReasonerError::Cancelled)
    ));

    let mut exhausted = discovery.clone();
    exhausted.budget.max_reasoner_calls = exhausted.budget.reasoner_calls;
    let result =
        name_expressions(&source, &mut exhausted, &workload, NamingOptions::default()).unwrap();
    assert!(result.definitions.is_empty());
    assert!(result.reasoner_call_limit_reached);
    assert!(!result.complete());

    let mut no_definitions = discovery.clone();
    let result = name_expressions(
        &source,
        &mut no_definitions,
        &workload,
        NamingOptions {
            max_definitions: 0,
            ..NamingOptions::default()
        },
    )
    .unwrap();
    assert!(result.definitions.is_empty());
    assert!(result.definition_limit_reached);
    assert!(!result.complete());

    let mut changed = source.clone();
    changed
        .interner_mut()
        .intern_concept("unused snapshot edit");
    let mut discovery = discovery;
    assert!(
        name_expressions(
            &changed,
            &mut discovery,
            &workload,
            NamingOptions::default()
        )
        .is_err()
    );
}

#[test]
fn an_existing_equivalent_name_is_never_renamed() {
    let (mut source, expression, workload) = lens();
    let named = source.interner_mut().intern_concept("ExistingLens");
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(named),
        expression.clone(),
    ]));
    let mut discovery = discover(&source);
    let naming =
        name_expressions(&source, &mut discovery, &workload, NamingOptions::default()).unwrap();
    assert!(
        !naming
            .definitions
            .iter()
            .any(|d| d.expression == expression)
    );
    assert!(naming.rejected_equivalent > 0, "{naming:?}");
}

#[test]
fn a_universal_expression_is_not_given_a_fresh_name() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    source.interner_mut().intern_concept("B");
    source.interner_mut().intern_concept("C");
    let role = Role::Atomic(source.interner_mut().intern_role("r"));
    let expression = Concept::forall(role, Concept::Named(a));
    source.add_axiom(Axiom::SubClassOf(Concept::Top, expression.clone()));
    let workload: Vec<_> = ["first", "second", "third"]
        .into_iter()
        .map(|iri| Query::Instance {
            individual: source.interner_mut().intern_individual(iri),
            class: expression.clone(),
        })
        .collect();
    let mut discovery = discover(&source);
    let naming =
        name_expressions(&source, &mut discovery, &workload, NamingOptions::default()).unwrap();
    assert!(
        !naming
            .definitions
            .iter()
            .any(|d| d.expression == expression)
    );
    assert!(naming.rejected_universal > 0, "{naming:?}");
}
