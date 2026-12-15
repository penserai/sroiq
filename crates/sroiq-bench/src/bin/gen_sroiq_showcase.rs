//! Generate the BioPharma Cold-Chain & Fleet Telemetry `SROIQ(D)` showcase
//! ontology in OWL 2 Functional-Style Syntax (`.ofn`).
//!
//! Usage:
//!   cargo +1.88.0 run --manifest-path sroiq/Cargo.toml --release -p sroiq-bench \
//!     --bin gen_sroiq_showcase -- --batches 600 > biopharma_600.ofn
//!
//! Each batch produces 3–5 named individuals (~3.7x batches + 17 topology
//! individuals), exercising inverses, 2-stage role chains + transitivity,
//! symmetry, irreflexivity, `ObjectHasSelf`, functional merges across aliases,
//! closed `ObjectOneOf` nominals, qualified cardinality + pigeonhole
//! unsatisfiability, disjunction + disjointness elimination, `xsd:integer`
//! facet-restricted datatype ranges, `NegativeDataPropertyAssertion`, and
//! `rdf:PlainLiteral` bilingual notes with `DataMinCardinality`.

use std::fmt::Write as _;
use std::process::ExitCode;

const NS: &str = "urn:tesserai:showcase:biopharma:";

fn render_biopharma_ofn(num_batches: usize) -> String {
    let mut out = String::with_capacity(num_batches * 1024 + 8192);
    writeln!(out, "Prefix(:=<{NS}>)").unwrap();
    writeln!(out, "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)").unwrap();
    writeln!(out, "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)").unwrap();
    writeln!(out, "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)").unwrap();
    writeln!(out, "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)").unwrap();
    writeln!(out).unwrap();
    writeln!(out, "Ontology(<{NS}ontology>").unwrap();

    // Declarations
    for cls in [
        "Batch",
        "InspectedBatch",
        "ColdTruck",
        "TelemetryTruck",
        "CalibratedSensor",
        "Depot",
        "Hub",
        "Region",
        "CertifiedHub",
        "ApprovedTierHub",
        "RedundantFacility",
        "QuadBackupHub",
        "DualSensorBatch",
        "SelfMonitoredUnit",
        "AuditedUnit",
        "StandardDispatch",
        "EmergencyDispatch",
        "ContaminatedBatch",
        "FrozenBatch",
        "ExcursionBatch",
        "ImpossibleBatch",
        "MultilingualBatch",
    ] {
        writeln!(out, "Declaration(Class(:{cls}))").unwrap();
    }
    for op in [
        "locatedIn",
        "carriedBy",
        "dockedAt",
        "batchAtDepot",
        "batchInRegion",
        "adjacentBay",
        "selfMonitors",
        "assignedHub",
        "managesBatch",
        "hasBackupHub",
        "hasSensor",
    ] {
        writeln!(out, "Declaration(ObjectProperty(:{op}))").unwrap();
    }
    for dp in ["celsiusTemp", "shippingNote"] {
        writeln!(out, "Declaration(DataProperty(:{dp}))").unwrap();
    }
    for ind in ["hub_alpha", "hub_beta", "hub_gamma", "global_network"] {
        writeln!(out, "Declaration(NamedIndividual(:{ind}))").unwrap();
    }
    for k in 0..10 {
        writeln!(out, "Declaration(NamedIndividual(:depot_{k:02}))").unwrap();
    }
    for r in 0..3 {
        writeln!(out, "Declaration(NamedIndividual(:region_{r}))").unwrap();
    }

    // RBox (strictly OWL 2 DL global-restriction compliant)
    writeln!(out, "TransitiveObjectProperty(:locatedIn)").unwrap();
    writeln!(
        out,
        "SubObjectPropertyOf(ObjectPropertyChain(:carriedBy :dockedAt) :batchAtDepot)"
    )
    .unwrap();
    writeln!(
        out,
        "SubObjectPropertyOf(ObjectPropertyChain(:batchAtDepot :locatedIn) :batchInRegion)"
    )
    .unwrap();
    writeln!(out, "SymmetricObjectProperty(:adjacentBay)").unwrap();
    writeln!(out, "IrreflexiveObjectProperty(:adjacentBay)").unwrap();
    writeln!(out, "InverseObjectProperties(:assignedHub :managesBatch)").unwrap();
    writeln!(out, "FunctionalObjectProperty(:assignedHub)").unwrap();

    // TBox: Top-level domain taxonomy & disjointness
    writeln!(
        out,
        "DisjointClasses(:Batch :ColdTruck :CalibratedSensor :Depot :Hub :Region)"
    )
    .unwrap();
    writeln!(out, "SubClassOf(:CertifiedHub :Hub)").unwrap();
    writeln!(out, "SubClassOf(:AuditedUnit :ColdTruck)").unwrap();
    writeln!(out, "SubClassOf(:StandardDispatch :Batch)").unwrap();
    writeln!(out, "SubClassOf(:EmergencyDispatch :Batch)").unwrap();
    writeln!(out, "SubClassOf(:ContaminatedBatch :Batch)").unwrap();

    // TBox: Nominals & Cardinality
    writeln!(
        out,
        "EquivalentClasses(:ApprovedTierHub ObjectIntersectionOf(:Hub ObjectOneOf(:hub_alpha :hub_beta :hub_gamma)))"
    )
    .unwrap();
    writeln!(out, "DifferentIndividuals(:hub_alpha :hub_beta :hub_gamma)").unwrap();
    for h in ["hub_alpha", "hub_beta", "hub_gamma"] {
        writeln!(out, "ClassAssertion(:Hub :{h})").unwrap();
    }
    writeln!(out, "ClassAssertion(:CertifiedHub :hub_alpha)").unwrap();
    writeln!(
        out,
        "EquivalentClasses(:RedundantFacility ObjectIntersectionOf(:Depot ObjectMinCardinality(2 :hasBackupHub :ApprovedTierHub)))"
    )
    .unwrap();
    writeln!(
        out,
        "EquivalentClasses(:QuadBackupHub ObjectIntersectionOf(:Depot ObjectMinCardinality(4 :hasBackupHub :ApprovedTierHub)))"
    )
    .unwrap();
    writeln!(out, "SubClassOf(:InspectedBatch :Batch)").unwrap();
    writeln!(out, "SubClassOf(:TelemetryTruck :ColdTruck)").unwrap();
    writeln!(
        out,
        "EquivalentClasses(:DualSensorBatch ObjectIntersectionOf(:InspectedBatch ObjectMinCardinality(2 :hasSensor :CalibratedSensor)))"
    )
    .unwrap();

    // TBox: HasSelf
    writeln!(
        out,
        "EquivalentClasses(:SelfMonitoredUnit ObjectIntersectionOf(:TelemetryTruck ObjectHasSelf(:selfMonitors)))"
    )
    .unwrap();
    writeln!(out, "SubClassOf(:SelfMonitoredUnit :AuditedUnit)").unwrap();

    // TBox: Disjunction + Disjointness Elimination
    writeln!(out, "DisjointClasses(:StandardDispatch :EmergencyDispatch)").unwrap();
    writeln!(
        out,
        "SubClassOf(:ContaminatedBatch ObjectUnionOf(:StandardDispatch :EmergencyDispatch))"
    )
    .unwrap();
    writeln!(out, "DisjointClasses(:ContaminatedBatch :StandardDispatch)").unwrap();

    // TBox: Datatypes
    writeln!(out, "FunctionalDataProperty(:celsiusTemp)").unwrap();
    writeln!(out, "DataPropertyRange(:celsiusTemp xsd:integer)").unwrap();
    writeln!(
        out,
        "EquivalentClasses(:FrozenBatch ObjectIntersectionOf(:InspectedBatch DataSomeValuesFrom(:celsiusTemp DatatypeRestriction(xsd:integer xsd:maxInclusive \"-15\"^^xsd:integer))))"
    )
    .unwrap();
    writeln!(
        out,
        "EquivalentClasses(:ExcursionBatch ObjectIntersectionOf(:InspectedBatch DataSomeValuesFrom(:celsiusTemp DatatypeRestriction(xsd:integer xsd:minInclusive \"8\"^^xsd:integer))))"
    )
    .unwrap();
    writeln!(
        out,
        "EquivalentClasses(:ImpossibleBatch ObjectIntersectionOf(:FrozenBatch :ExcursionBatch))"
    )
    .unwrap();
    writeln!(
        out,
        "EquivalentClasses(:MultilingualBatch ObjectIntersectionOf(:InspectedBatch DataMinCardinality(2 :shippingNote rdf:PlainLiteral)))"
    )
    .unwrap();

    // ABox: Fixed Topology
    writeln!(out, "ClassAssertion(:Region :global_network)").unwrap();
    for r in 0..3 {
        writeln!(out, "ClassAssertion(:Region :region_{r})").unwrap();
        writeln!(
            out,
            "ObjectPropertyAssertion(:locatedIn :region_{r} :global_network)"
        )
        .unwrap();
    }
    for k in 0..10 {
        writeln!(out, "ClassAssertion(:Depot :depot_{k:02})").unwrap();
        writeln!(
            out,
            "ObjectPropertyAssertion(:locatedIn :depot_{k:02} :region_{})",
            k % 3
        )
        .unwrap();
        if k % 2 == 0 {
            writeln!(
                out,
                "ObjectPropertyAssertion(:hasBackupHub :depot_{k:02} :hub_alpha)"
            )
            .unwrap();
            writeln!(
                out,
                "ObjectPropertyAssertion(:hasBackupHub :depot_{k:02} :hub_beta)"
            )
            .unwrap();
        } else {
            writeln!(
                out,
                "ObjectPropertyAssertion(:hasBackupHub :depot_{k:02} :hub_gamma)"
            )
            .unwrap();
        }
        if k + 1 < 10 {
            writeln!(
                out,
                "ObjectPropertyAssertion(:adjacentBay :depot_{k:02} :depot_{:02})",
                k + 1
            )
            .unwrap();
        }
    }

    // ABox: Scalable Fleet & Batches
    for i in 0..num_batches {
        writeln!(out, "Declaration(NamedIndividual(:batch_{i:04}))").unwrap();
        writeln!(out, "Declaration(NamedIndividual(:truck_{i:04}))").unwrap();
        writeln!(out, "Declaration(NamedIndividual(:sensor_a_{i:04}))").unwrap();
        writeln!(out, "ClassAssertion(:Batch :batch_{i:04})").unwrap();
        writeln!(out, "ClassAssertion(:ColdTruck :truck_{i:04})").unwrap();
        if i % 20 == 0 {
            writeln!(out, "ClassAssertion(:InspectedBatch :batch_{i:04})").unwrap();
            writeln!(out, "ClassAssertion(:TelemetryTruck :truck_{i:04})").unwrap();
        }
        writeln!(out, "ClassAssertion(:CalibratedSensor :sensor_a_{i:04})").unwrap();
        writeln!(
            out,
            "ObjectPropertyAssertion(:carriedBy :batch_{i:04} :truck_{i:04})"
        )
        .unwrap();
        writeln!(
            out,
            "ObjectPropertyAssertion(:dockedAt :truck_{i:04} :depot_{:02})",
            i % 10
        )
        .unwrap();
        writeln!(
            out,
            "ObjectPropertyAssertion(:hasSensor :batch_{i:04} :sensor_a_{i:04})"
        )
        .unwrap();

        if i % 2 == 0 {
            writeln!(out, "Declaration(NamedIndividual(:sensor_b_{i:04}))").unwrap();
            writeln!(out, "ClassAssertion(:CalibratedSensor :sensor_b_{i:04})").unwrap();
            writeln!(
                out,
                "ObjectPropertyAssertion(:hasSensor :batch_{i:04} :sensor_b_{i:04})"
            )
            .unwrap();
            writeln!(
                out,
                "DifferentIndividuals(:sensor_a_{i:04} :sensor_b_{i:04})"
            )
            .unwrap();
        }

        if i % 5 == 0 {
            writeln!(out, "Declaration(NamedIndividual(:hub_alias_{i:04}))").unwrap();
            writeln!(
                out,
                "ObjectPropertyAssertion(:assignedHub :batch_{i:04} :hub_alias_{i:04})"
            )
            .unwrap();
            writeln!(
                out,
                "ObjectPropertyAssertion(:managesBatch :hub_alpha :batch_{i:04})"
            )
            .unwrap();
        }

        if i % 4 == 0 {
            writeln!(
                out,
                "ObjectPropertyAssertion(:selfMonitors :truck_{i:04} :truck_{i:04})"
            )
            .unwrap();
        }

        if i % 10 == 0 {
            writeln!(out, "ClassAssertion(:ContaminatedBatch :batch_{i:04})").unwrap();
        }

        match i % 3 {
            0 => {
                writeln!(
                    out,
                    "DataPropertyAssertion(:celsiusTemp :batch_{i:04} \"-20\"^^xsd:integer)"
                )
                .unwrap();
                writeln!(
                    out,
                    "NegativeDataPropertyAssertion(:celsiusTemp :batch_{i:04} \"0\"^^xsd:integer)"
                )
                .unwrap();
            }
            1 => {
                writeln!(
                    out,
                    "DataPropertyAssertion(:celsiusTemp :batch_{i:04} \"12\"^^xsd:integer)"
                )
                .unwrap();
            }
            _ => {
                writeln!(
                    out,
                    "DataPropertyAssertion(:celsiusTemp :batch_{i:04} \"2\"^^xsd:integer)"
                )
                .unwrap();
            }
        }

        if i % 4 == 0 {
            writeln!(
                out,
                "DataPropertyAssertion(:shippingNote :batch_{i:04} \"Keep frozen\"@en)"
            )
            .unwrap();
            writeln!(
                out,
                "DataPropertyAssertion(:shippingNote :batch_{i:04} \"Mantener congelado\"@es)"
            )
            .unwrap();
        } else {
            writeln!(
                out,
                "DataPropertyAssertion(:shippingNote :batch_{i:04} \"Standard cold chain\"@en)"
            )
            .unwrap();
        }
    }

    writeln!(out, ")").unwrap();
    out
}

fn main() -> ExitCode {
    let mut batches: usize = 600;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--batches" | "-b" => {
                let Some(val) = args.next() else {
                    eprintln!("missing value for {arg}");
                    return ExitCode::from(2);
                };
                match val.parse::<usize>() {
                    Ok(n) if n > 0 => batches = n,
                    _ => {
                        eprintln!("--batches must be a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--help" | "-h" => {
                eprintln!("Usage: gen_sroiq_showcase [--batches N]");
                eprintln!("Emits the BioPharma SROIQ(D) showcase ontology in OWL 2 OFN to stdout.");
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("unexpected argument: {other}");
                return ExitCode::from(2);
            }
        }
    }
    print!("{}", render_biopharma_ofn(batches));
    ExitCode::SUCCESS
}
