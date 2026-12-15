use sroiq_syntax::{Axiom, Concept};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode, Proof};

fn source(m: u32, n: u32, aliases: bool, syntax: usize, reverse: bool) -> String {
    let qi = if aliases {
        ":qi"
    } else {
        "ObjectInverseOf(:q)"
    };
    let ri = if aliases {
        ":ri"
    } else {
        "ObjectInverseOf(:r)"
    };
    let filler = match syntax {
        0 => "",
        1 => " owl:Thing",
        _ => " <http://www.w3.org/2002/07/owl#Thing>",
    };
    let group = "ObjectSomeValuesFrom(:p ObjectOneOf(:d))";
    let point_degree = format!("ObjectExactCardinality({m} {ri}{filler})");
    let group_degree = format!("ObjectExactCardinality({n} {qi}{filler})");
    let mut axioms = vec![
        "FunctionalObjectProperty(:q)".to_owned(),
        match syntax {
            0 => format!("EquivalentClasses(ObjectOneOf(:d) {point_degree})"),
            1 => format!("SubClassOf(ObjectOneOf(:d) {point_degree})"),
            _ => format!("ClassAssertion({point_degree} :d)"),
        },
        if syntax == 0 {
            format!("EquivalentClasses({group} {group_degree})")
        } else {
            format!("SubClassOf({group} {group_degree})")
        },
        format!(
            "EquivalentClasses(ObjectSomeValuesFrom(:q {group}) ObjectSomeValuesFrom(:r ObjectOneOf(:d)))"
        ),
    ];
    if aliases {
        axioms.extend([
            "InverseObjectProperties(:q :qi)".to_owned(),
            "InverseObjectProperties(:r :ri)".to_owned(),
        ]);
    }
    if reverse {
        axioms.reverse();
    }
    format!(
        "Prefix(:=<urn:population-parser:>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nOntology(\n{}\n)",
        axioms.join("\n")
    )
}

#[test]
fn parsed_singleton_fibres_have_native_proofs_across_surface_syntax() {
    for (m, n) in [(1, 2), (7, 3), (6, 3)] {
        for aliases in [false, true] {
            for syntax in 0..3 {
                for reverse in [false, true] {
                    let ontology =
                        sroiq_io::ofn::parse(&source(m, n, aliases, syntax, reverse)).unwrap();
                    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
                        let mut reasoner = AlchReasoner::new(ontology.clone())
                            .unwrap()
                            .with_forall_mode(mode);
                        let expected = if m % n == 0 {
                            Consistency::Consistent
                        } else {
                            Consistency::Inconsistent
                        };
                        assert_eq!(reasoner.check_consistency(), expected);
                        if m % n == 0 {
                            assert!(reasoner.compiled.population.divisibility.is_none());
                            continue;
                        }
                        assert_eq!(reasoner.search_profile().saturation_iterations, 0);
                        assert_eq!(reasoner.search_profile().alternatives_tried, 0);
                        let certificate =
                            reasoner.compiled.population.divisibility.as_ref().unwrap();
                        let proof = Proof {
                            root: reasoner.witness_clash.unwrap(),
                            graph: reasoner.tableau.proof.clone(),
                            ontology: ontology.clone(),
                            clause_sources: reasoner
                                .compiled
                                .absorbed
                                .iter()
                                .map(|c| c.source_axiom)
                                .collect(),
                            source_origins: reasoner.compiled.source_origins.clone(),
                        };
                        assert_eq!(
                            proof.used_axioms(),
                            certificate.support().iter().copied().collect()
                        );
                        assert!(proof.render().contains("source-certified finite fibre"));
                    }
                }
            }
        }
    }
}

#[test]
fn parsed_missing_cover_and_functionality_have_consistent_models() {
    let group = "ObjectSomeValuesFrom(:p ObjectOneOf(:d))";
    let fibre = "ObjectSomeValuesFrom(:r ObjectOneOf(:d))";
    let equality = format!("EquivalentClasses(ObjectSomeValuesFrom(:q {group}) {fibre})");
    for (m, n, missing_cover) in [(1, 3, true), (3, 2, false)] {
        let text = source(m, n, false, 0, false);
        let text = if missing_cover {
            text.replace(
                &equality,
                &format!("SubClassOf({fibre} ObjectSomeValuesFrom(:q {group}))"),
            )
        } else {
            text.replace("FunctionalObjectProperty(:q)", "")
        };
        let ontology = sroiq_io::ofn::parse(&text).unwrap();
        // Confirm this regression exercises the actual parser's unary union.
        assert!(ontology.axioms().any(|(_, ax)| matches!(ax,
            Axiom::EquivalentClasses(cs) if cs.iter().any(|c| matches!(c, Concept::Or(ns) if ns.len() == 1)))));
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            let mut reasoner = AlchReasoner::new(ontology.clone())
                .unwrap()
                .with_forall_mode(mode);
            assert!(reasoner.compiled.population.divisibility.is_none());
            assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
            assert_eq!(reasoner.search_profile().population_clashes, 0);
        }
    }
}
