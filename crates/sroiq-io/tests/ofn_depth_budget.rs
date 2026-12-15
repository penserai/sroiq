use sroiq_io::{ofn, parallel};

fn range(constructor: &str, depth: usize) -> String {
    let prefix = match constructor {
        "DataComplementOf" => "DataComplementOf(",
        "DataIntersectionOf" => "DataIntersectionOf(xsd:string ",
        "DataUnionOf" => "DataUnionOf(xsd:string ",
        _ => unreachable!(),
    };
    format!("{}xsd:string{}", prefix.repeat(depth), ")".repeat(depth))
}

fn document(body: &str) -> String {
    format!(
        "Prefix(:=<urn:depth:>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n{body}\n)"
    )
}

#[test]
fn excessive_datatype_nesting_returns_errors_in_a_child_process() {
    const CHILD: &str = "SROIQ_DEPTH_REGRESSION_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let text = document(&format!(
            "DataPropertyRange(:p {})",
            range("DataComplementOf", 20_000)
        ));
        let result = ofn::parse(&text);
        assert!(result.is_err(), "excessive nesting must be rejected");
        let padding = "Annotation(:note \"padding\")\n".repeat(210_000);
        let text = document(&format!(
            "{padding}DataPropertyRange(:p {})",
            range("DataComplementOf", 20_000)
        ));
        assert!(text.len() > 5 * 1024 * 1024);
        assert!(
            parallel::parse(&text).is_err(),
            "parallel descent must be bounded"
        );
        return;
    }
    // Isolate a stack-overflow regression so it fails this test instead of
    // aborting the entire test suite. Only this exact test runs in the child.
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "excessive_datatype_nesting_returns_errors_in_a_child_process",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "child failed: {:?}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn datatype_constructor_boundaries_follow_the_shared_limit() {
    for constructor in ["DataComplementOf", "DataIntersectionOf", "DataUnionOf"] {
        for (depth, accepted) in [(ofn::MAX_DEPTH - 1, true), (ofn::MAX_DEPTH, false)] {
            for axiom in ["DataPropertyRange(:p", "DatatypeDefinition(:D"] {
                let text = document(&format!("{axiom} {})", range(constructor, depth)));
                let result = ofn::parse(&text);
                assert_eq!(result.is_ok(), accepted, "{constructor}: depth {depth}");
                if let Err(errors) = result {
                    assert!(
                        errors
                            .iter()
                            .any(|e| e.message.contains("MAX_DEPTH") && e.line == 4 && e.col > 0),
                        "{errors:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn class_to_datatype_transitions_do_not_reset_the_budget() {
    for restriction in [
        "DataSomeValuesFrom(:p",
        "DataAllValuesFrom(:p",
        "DataMinCardinality(1 :p",
        "DataMaxCardinality(1 :p",
        "DataExactCardinality(1 :p",
    ] {
        let class_depth = ofn::MAX_DEPTH / 2;
        for (data_depth, accepted) in [
            (ofn::MAX_DEPTH - class_depth - 2, true),
            (ofn::MAX_DEPTH - class_depth - 1, false),
        ] {
            let expression = format!(
                "{}{restriction} {}){}",
                "ObjectComplementOf(".repeat(class_depth),
                range("DataComplementOf", data_depth),
                ")".repeat(class_depth)
            );
            let text = document(&format!("ClassAssertion({expression} :a)"));
            assert_eq!(
                ofn::parse(&text).is_ok(),
                accepted,
                "{restriction}: class {class_depth}, data {data_depth}"
            );
        }
    }
}

#[test]
fn recovery_and_later_axioms_have_independent_depth_budgets() {
    let excessive = range("DataComplementOf", ofn::MAX_DEPTH);
    let text = document(&format!(
        "DataPropertyRange(:p {excessive})\nDataPropertyRange(:q {excessive})\nUnknownAxiom()"
    ));
    let errors = ofn::parse(&text).err().unwrap_or_default();
    for line in [4, 5] {
        assert!(
            errors
                .iter()
                .any(|e| e.line == line && e.message.contains("MAX_DEPTH")),
            "{errors:?}"
        );
    }
    assert!(
        errors
            .iter()
            .any(|e| e.line == 6 && e.message.contains("UnknownAxiom")),
        "{errors:?}"
    );
    let allowed = range("DataComplementOf", ofn::MAX_DEPTH - 1);
    let text = document(&format!(
        "DataPropertyRange(:p {allowed})\nDataPropertyRange(:q {allowed})"
    ));
    assert_eq!(ofn::parse(&text).unwrap().len(), 2);
}

#[test]
fn parallel_workers_report_depth_errors_in_document_coordinates() {
    let padding = "Annotation(:note \"padding\")\n".repeat(210_000);
    let text = document(&format!(
        "{padding}DataPropertyRange(:p {})",
        range("DataComplementOf", ofn::MAX_DEPTH)
    ));
    assert!(text.len() > 5 * 1024 * 1024);
    let serial = ofn::parse(&text).map(|_| ()).expect_err("excessive depth");
    let parallel = parallel::parse(&text)
        .map(|_| ())
        .expect_err("excessive depth");
    assert_eq!(parallel, serial);
}
