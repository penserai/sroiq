//! Deterministic OWL 2 Functional Syntax (`.ofn`) generator for Enterprise
//! Domain Benchmarks:
//! 1. **FIBO** (`fibo_finance.ofn`) — Financial Industry Business Ontology
//!    (corporate ownership chains, functional LEI resolution, regulatory
//!    issuer-exposure property chains, notional exposure analytics).
//! 2. **Brick + W3C SOSA/SSN** (`brick_sosa_iot.ofn`) — Smart-building & IoT
//!    digital-twin telemetry ontology (spatial `isPartOf+`, HVAC `feeds+`,
//!    sensor observations, monitored-zone existential inference).
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin gen_enterprise_benchmarks -- \
//!     --out-dir sroiq/corpus/enterprise-benchmarks
//! ```

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

const FIBO_NS: &str = "https://spec.edmcouncil.org/fibo/ontology/benchmark#";
const BRICK_NS: &str = "https://brickschema.org/schema/BrickSosa#";
const XSD_NS: &str = "http://www.w3.org/2001/XMLSchema#";

fn main() {
    let mut out_dir = PathBuf::from("sroiq/corpus/enterprise-benchmarks");
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() >= 2 && args[0] == "--out-dir" {
        out_dir = PathBuf::from(&args[1]);
    }
    fs::create_dir_all(&out_dir).expect("create output directory");

    let fibo = generate_fibo(10);
    let fibo_path = out_dir.join("fibo_finance.ofn");
    fs::write(&fibo_path, &fibo).expect("write fibo_finance.ofn");

    let brick = generate_brick_sosa(6);
    let brick_path = out_dir.join("brick_sosa_iot.ofn");
    fs::write(&brick_path, &brick).expect("write brick_sosa_iot.ofn");

    println!(
        "Wrote {} ({} bytes) and {} ({} bytes)",
        fibo_path.display(),
        fibo.len(),
        brick_path.display(),
        brick.len()
    );
}

fn generate_fibo(num_groups: usize) -> String {
    let mut out = String::with_capacity(64 * 1024);
    let _ = writeln!(out, "Prefix(:=<{FIBO_NS}>)");
    let _ = writeln!(out, "Prefix(xsd:=<{XSD_NS}>)");
    let _ = writeln!(out, "Ontology(<{FIBO_NS}fibo-finance>");

    let classes = [
        "LegalEntity",
        "FinancialInstitution",
        "Bank",
        "AssetManager",
        "Subsidiary",
        "SovereignIssuer",
        "RegulatedIssuer",
        "FinancialInstrument",
        "EquityInstrument",
        "DebtInstrument",
        "CorporateBond",
        "SovereignBond",
        "DerivativeContract",
        "LEIRecord",
        "Portfolio",
    ];
    for c in classes {
        let _ = writeln!(out, "  Declaration(Class(:{c}))");
    }

    let obj_props = [
        "controlsEntity",
        "controlledBy",
        "issues",
        "issuedBy",
        "holdsInstrument",
        "exposedToIssuer",
        "hasLEI",
        "leiOf",
        "managedBy",
    ];
    for p in obj_props {
        let _ = writeln!(out, "  Declaration(ObjectProperty(:{p}))");
    }
    for dp in ["notionalUsd", "creditRatingScore", "jurisdiction"] {
        let _ = writeln!(out, "  Declaration(DataProperty(:{dp}))");
    }

    let subs = [
        ("FinancialInstitution", "LegalEntity"),
        ("Bank", "FinancialInstitution"),
        ("AssetManager", "FinancialInstitution"),
        ("Subsidiary", "LegalEntity"),
        ("SovereignIssuer", "LegalEntity"),
        ("RegulatedIssuer", "LegalEntity"),
        ("EquityInstrument", "FinancialInstrument"),
        ("DebtInstrument", "FinancialInstrument"),
        ("CorporateBond", "DebtInstrument"),
        ("SovereignBond", "DebtInstrument"),
        ("DerivativeContract", "FinancialInstrument"),
    ];
    for (sub, sup) in subs {
        let _ = writeln!(out, "  SubClassOf(:{sub} :{sup})");
    }

    let _ = writeln!(
        out,
        "  DisjointClasses(:EquityInstrument :DebtInstrument :DerivativeContract)"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:RegulatedIssuer ObjectIntersectionOf(:LegalEntity ObjectSomeValuesFrom(:issues :DebtInstrument)))"
    );

    let _ = writeln!(out, "  TransitiveObjectProperty(:controlsEntity)");
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:controlsEntity :controlledBy)"
    );
    let _ = writeln!(out, "  InverseObjectProperties(:issues :issuedBy)");
    let _ = writeln!(out, "  InverseObjectProperties(:hasLEI :leiOf)");
    let _ = writeln!(out, "  FunctionalObjectProperty(:leiOf)");
    // Regulatory exposure chain: Entity --holdsInstrument--> Instrument --issuedBy--> Issuer --controlledBy*--> UltimateParent
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:holdsInstrument :issuedBy) :exposedToIssuer)"
    );
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:exposedToIssuer :controlledBy) :exposedToIssuer)"
    );

    for g in 0..num_groups {
        let parent = format!(":HoldingGroup{g}");
        let bank = format!(":Bank{g}");
        let sub = format!(":Subsidiary{g}");
        let lei = format!(":LEI_{g}");
        let alias = format!(":BankAlias{g}");

        for ind in [&parent, &bank, &sub, &lei, &alias] {
            let _ = writeln!(out, "  Declaration(NamedIndividual({ind}))");
        }
        let _ = writeln!(out, "  ClassAssertion(:FinancialInstitution {parent})");
        let _ = writeln!(out, "  ClassAssertion(:Bank {bank})");
        let _ = writeln!(out, "  ClassAssertion(:Subsidiary {sub})");
        let _ = writeln!(out, "  ClassAssertion(:LEIRecord {lei})");

        let _ = writeln!(
            out,
            "  ObjectPropertyAssertion(:controlsEntity {parent} {bank})"
        );
        let _ = writeln!(out, "  ObjectPropertyAssertion(:controlsEntity {bank} {sub})");
        // Functional LEI resolution merges BankAlias{g} == Bank{g}!
        let _ = writeln!(out, "  ObjectPropertyAssertion(:leiOf {lei} {bank})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:leiOf {lei} {alias})");

        let jur = if g % 2 == 0 { "US" } else { "EU" };
        let _ = writeln!(
            out,
            "  DataPropertyAssertion(:jurisdiction {bank} \"{jur}\"^^xsd:string)"
        );

        // 3 instruments issued by Subsidiary{g}, held by next Bank{(g+1)%num_groups}
        let holder = format!(":Bank{}", (g + 1) % num_groups);
        for k in 0..3 {
            let inst = format!(":Instrument{g}_{k}");
            let cls = match k {
                0 => "CorporateBond",
                1 => "EquityInstrument",
                _ => "DerivativeContract",
            };
            let notional = 500_000 + (g * 125_000) + (k * 200_000);
            let _ = writeln!(out, "  Declaration(NamedIndividual({inst}))");
            let _ = writeln!(out, "  ClassAssertion(:{cls} {inst})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:issuedBy {inst} {sub})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:holdsInstrument {holder} {inst})"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:notionalUsd {inst} \"{notional}.0\"^^xsd:double)"
            );
        }
    }

    let _ = writeln!(out, ")");
    out
}

fn generate_brick_sosa(num_buildings: usize) -> String {
    let mut out = String::with_capacity(64 * 1024);
    let _ = writeln!(out, "Prefix(:=<{BRICK_NS}>)");
    let _ = writeln!(out, "Prefix(xsd:=<{XSD_NS}>)");
    let _ = writeln!(out, "Ontology(<{BRICK_NS}brick-sosa-iot>");

    let classes = [
        "Location",
        "Site",
        "Building",
        "Floor",
        "HVACZone",
        "Room",
        "MonitoredZone",
        "Equipment",
        "HVAC",
        "Chiller",
        "AHU",
        "VAV",
        "Sensor",
        "TemperatureSensor",
        "CO2Sensor",
        "Observation",
    ];
    for c in classes {
        let _ = writeln!(out, "  Declaration(Class(:{c}))");
    }

    let obj_props = [
        "isPartOf",
        "hasPart",
        "feeds",
        "isFedBy",
        "hasPoint",
        "isPointOf",
        "madeObservation",
        "madeBySensor",
        "observesZone",
    ];
    for p in obj_props {
        let _ = writeln!(out, "  Declaration(ObjectProperty(:{p}))");
    }
    for dp in ["numericResult", "unitSymbol"] {
        let _ = writeln!(out, "  Declaration(DataProperty(:{dp}))");
    }

    let subs = [
        ("Site", "Location"),
        ("Building", "Location"),
        ("Floor", "Location"),
        ("HVACZone", "Location"),
        ("Room", "Location"),
        ("MonitoredZone", "HVACZone"),
        ("HVAC", "Equipment"),
        ("Chiller", "HVAC"),
        ("AHU", "HVAC"),
        ("VAV", "HVAC"),
        ("TemperatureSensor", "Sensor"),
        ("CO2Sensor", "Sensor"),
    ];
    for (sub, sup) in subs {
        let _ = writeln!(out, "  SubClassOf(:{sub} :{sup})");
    }

    let _ = writeln!(out, "  DisjointClasses(:Location :Equipment :Sensor :Observation)");
    let _ = writeln!(
        out,
        "  EquivalentClasses(:MonitoredZone ObjectIntersectionOf(:HVACZone ObjectSomeValuesFrom(:hasPoint :Sensor)))"
    );

    let _ = writeln!(out, "  TransitiveObjectProperty(:isPartOf)");
    let _ = writeln!(out, "  TransitiveObjectProperty(:feeds)");
    let _ = writeln!(out, "  InverseObjectProperties(:isPartOf :hasPart)");
    let _ = writeln!(out, "  InverseObjectProperties(:feeds :isFedBy)");
    let _ = writeln!(out, "  InverseObjectProperties(:hasPoint :isPointOf)");
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:madeObservation :madeBySensor)"
    );
    // Observation --madeBySensor--> Sensor --isPointOf--> HVACZone
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:madeBySensor :isPointOf) :observesZone)"
    );

    let _ = writeln!(out, "  Declaration(NamedIndividual(:Campus0))");
    let _ = writeln!(out, "  ClassAssertion(:Site :Campus0)");

    for b in 0..num_buildings {
        let bldg = format!(":Building{b}");
        let chiller = format!(":Chiller{b}");
        let ahu = format!(":AHU{b}");
        for ind in [&bldg, &chiller, &ahu] {
            let _ = writeln!(out, "  Declaration(NamedIndividual({ind}))");
        }
        let _ = writeln!(out, "  ClassAssertion(:Building {bldg})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:isPartOf {bldg} :Campus0)");
        let _ = writeln!(out, "  ClassAssertion(:Chiller {chiller})");
        let _ = writeln!(out, "  ClassAssertion(:AHU {ahu})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:feeds {chiller} {ahu})");

        for fl in 0..2 {
            let floor = format!(":Floor{b}_{fl}");
            let zone = format!(":Zone{b}_{fl}");
            let vav = format!(":VAV{b}_{fl}");
            let temp_s = format!(":TempSensor{b}_{fl}");
            let co2_s = format!(":CO2Sensor{b}_{fl}");
            let obs_t = format!(":ObsTemp{b}_{fl}");
            let obs_c = format!(":ObsCO2{b}_{fl}");

            for ind in [&floor, &zone, &vav, &temp_s, &co2_s, &obs_t, &obs_c] {
                let _ = writeln!(out, "  Declaration(NamedIndividual({ind}))");
            }
            let _ = writeln!(out, "  ClassAssertion(:Floor {floor})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:isPartOf {floor} {bldg})");
            let _ = writeln!(out, "  ClassAssertion(:HVACZone {zone})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:isPartOf {zone} {floor})");
            let _ = writeln!(out, "  ClassAssertion(:VAV {vav})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:feeds {ahu} {vav})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:feeds {vav} {zone})");

            let _ = writeln!(out, "  ClassAssertion(:TemperatureSensor {temp_s})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:isPointOf {temp_s} {zone})");
            let _ = writeln!(out, "  ClassAssertion(:CO2Sensor {co2_s})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:isPointOf {co2_s} {zone})");

            let temp_c = 20 + ((b * 2 + fl * 3) % 9);
            let co2_ppm = 420 + (b * 95) + (fl * 140);
            let _ = writeln!(out, "  ClassAssertion(:Observation {obs_t})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:madeBySensor {obs_t} {temp_s})"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:numericResult {obs_t} \"{temp_c}.5\"^^xsd:double)"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:unitSymbol {obs_t} \"degC\"^^xsd:string)"
            );

            let _ = writeln!(out, "  ClassAssertion(:Observation {obs_c})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:madeBySensor {obs_c} {co2_s})"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:numericResult {obs_c} \"{co2_ppm}.0\"^^xsd:double)"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:unitSymbol {obs_c} \"ppm\"^^xsd:string)"
            );
        }
    }

    let _ = writeln!(out, ")");
    out
}
