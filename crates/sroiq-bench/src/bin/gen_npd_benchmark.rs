//! Deterministic OWL 2 Functional Syntax (`.ofn`) generator for the
//! **NPD (Norwegian Petroleum Directorate)** Industrial Analytical SPARQL-OWL
//! benchmark (modeled on the FactPages OBDA/DL industrial benchmark).
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin gen_npd_benchmark -- \
//!     --out-dir sroiq/corpus/npd-benchmark --fields 12
//! ```

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

const NPD_NS: &str = "http://sws.ifi.uio.no/vocab/npd-v2#";
const XSD_NS: &str = "http://www.w3.org/2001/XMLSchema#";

fn main() {
    let mut out_dir = PathBuf::from("sroiq/corpus/npd-benchmark");
    let mut fields: usize = 12;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" if i + 1 < args.len() => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--fields" if i + 1 < args.len() => {
                fields = args[i + 1]
                    .parse()
                    .expect("--fields must be a positive integer");
                i += 2;
            }
            other => panic!("unknown argument: {other}"),
        }
    }

    fs::create_dir_all(&out_dir).expect("create output directory");
    let ofn = generate_npd(fields);
    let path = out_dir.join("npd_industrial.ofn");
    fs::write(&path, &ofn).expect("write npd_industrial.ofn");
    println!(
        "Wrote {} ({} bytes) for {fields} North Sea fields",
        path.display(),
        ofn.len()
    );
}

fn generate_npd(num_fields: usize) -> String {
    let mut out = String::with_capacity(256 * 1024);
    let _ = writeln!(out, "Prefix(:=<{NPD_NS}>)");
    let _ = writeln!(out, "Prefix(xsd:=<{XSD_NS}>)");
    let _ = writeln!(out, "Ontology(<{NPD_NS}benchmark>");

    // --- TBox & RBox ---
    let classes = [
        "Facility",
        "FixedFacility",
        "MoveableFacility",
        "Platform",
        "SubseaStructure",
        "SemiSubmersible",
        "Wellbore",
        "ExplorationWellbore",
        "DevelopmentWellbore",
        "ShallowWellbore",
        "Discovery",
        "OilDiscovery",
        "GasDiscovery",
        "Field",
        "ActiveField",
        "ProductionLicence",
        "Company",
        "Operator",
        "Licensee",
        "StratigraphicUnit",
        "Basin",
        "Group",
        "Formation",
        "WellboreCore",
        "ProductionReport",
    ];
    for c in classes {
        let _ = writeln!(out, "  Declaration(Class(:{c}))");
    }

    let obj_props = [
        "drillingFacility",
        "hasWellbore",
        "belongsToField",
        "hasDiscovery",
        "fieldHasWellbore",
        "hasLicence",
        "hasOperator",
        "operatesLicence",
        "holdsInterestIn",
        "hasInterestHolder",
        "penetratesUnit",
        "partOfUnit",
        "fieldPenetratesUnit",
        "hasCore",
        "hasProductionReport",
        "reportForField",
    ];
    for p in obj_props {
        let _ = writeln!(out, "  Declaration(ObjectProperty(:{p}))");
    }

    let data_props = [
        "totalDepthMeters",
        "waterDepthMeters",
        "completionYear",
        "oilProductionSm3",
        "gasProductionSm3",
        "coreLengthMeters",
        "facilityName",
        "wellboreStatus",
        "fieldName",
    ];
    for dp in data_props {
        let _ = writeln!(out, "  Declaration(DataProperty(:{dp}))");
    }

    // Class hierarchy
    let subs = [
        ("FixedFacility", "Facility"),
        ("MoveableFacility", "Facility"),
        ("Platform", "FixedFacility"),
        ("SubseaStructure", "FixedFacility"),
        ("SemiSubmersible", "MoveableFacility"),
        ("ExplorationWellbore", "Wellbore"),
        ("DevelopmentWellbore", "Wellbore"),
        ("ShallowWellbore", "Wellbore"),
        ("OilDiscovery", "Discovery"),
        ("GasDiscovery", "Discovery"),
        ("ActiveField", "Field"),
        ("Operator", "Licensee"),
        ("Licensee", "Company"),
        ("Basin", "StratigraphicUnit"),
        ("Group", "StratigraphicUnit"),
        ("Formation", "StratigraphicUnit"),
    ];
    for (sub, sup) in subs {
        let _ = writeln!(out, "  SubClassOf(:{sub} :{sup})");
    }

    // Disjointness
    let _ = writeln!(
        out,
        "  DisjointClasses(:ExplorationWellbore :DevelopmentWellbore :ShallowWellbore)"
    );
    let _ = writeln!(out, "  DisjointClasses(:FixedFacility :MoveableFacility)");

    // OWL 2 DL EquivalentClass definitions
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Operator ObjectIntersectionOf(:Company ObjectSomeValuesFrom(:operatesLicence :ProductionLicence)))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:Licensee ObjectIntersectionOf(:Company ObjectSomeValuesFrom(:holdsInterestIn :ProductionLicence)))"
    );
    let _ = writeln!(
        out,
        "  EquivalentClasses(:ActiveField ObjectIntersectionOf(:Field ObjectSomeValuesFrom(:hasProductionReport :ProductionReport)))"
    );

    // RBox axioms: inverses, subproperties, functional, transitivity, property chains
    let _ = writeln!(out, "  SubObjectPropertyOf(:operatesLicence :holdsInterestIn)");
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:drillingFacility :hasWellbore)"
    );
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:belongsToField :hasDiscovery)"
    );
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:hasOperator :operatesLicence)"
    );
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:hasInterestHolder :holdsInterestIn)"
    );
    let _ = writeln!(
        out,
        "  InverseObjectProperties(:hasProductionReport :reportForField)"
    );
    let _ = writeln!(out, "  FunctionalObjectProperty(:hasOperator)");
    let _ = writeln!(out, "  TransitiveObjectProperty(:partOfUnit)");
    // SROIQ property chains: Field --fieldHasWellbore--> Wellbore --penetratesUnit--> Unit --partOfUnit--> Basin
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:fieldHasWellbore :penetratesUnit) :fieldPenetratesUnit)"
    );
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:fieldPenetratesUnit :partOfUnit) :fieldPenetratesUnit)"
    );
    let _ = writeln!(out, "  ObjectPropertyDomain(:drillingFacility :Wellbore)");
    let _ = writeln!(out, "  ObjectPropertyRange(:drillingFacility :Facility)");
    let _ = writeln!(out, "  ObjectPropertyDomain(:hasCore :Wellbore)");
    let _ = writeln!(out, "  ObjectPropertyRange(:hasCore :WellboreCore)");

    // --- Stratigraphic hierarchy (3 Basins -> 6 Groups -> 12 Formations) ---
    let basins = ["NorthSeaBasin", "NorwegianSeaBasin", "BarentsSeaBasin"];
    for (bi, basin) in basins.iter().enumerate() {
        let _ = writeln!(out, "  Declaration(NamedIndividual(:{basin}))");
        let _ = writeln!(out, "  ClassAssertion(:Basin :{basin})");
        for g in 0..2 {
            let grp = format!("StratGroup_{bi}_{g}");
            let _ = writeln!(out, "  Declaration(NamedIndividual(:{grp}))");
            let _ = writeln!(out, "  ClassAssertion(:Group :{grp})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:partOfUnit :{grp} :{basin})");
            for f in 0..2 {
                let fm = format!("Formation_{bi}_{g}_{f}");
                let _ = writeln!(out, "  Declaration(NamedIndividual(:{fm}))");
                let _ = writeln!(out, "  ClassAssertion(:Formation :{fm})");
                let _ = writeln!(out, "  ObjectPropertyAssertion(:partOfUnit :{fm} :{grp})");
            }
        }
    }

    // --- Companies (6 companies) ---
    let num_companies = 6usize;
    for c in 0..num_companies {
        let cid = format!(":Company{c}");
        let _ = writeln!(out, "  Declaration(NamedIndividual({cid}))");
        let _ = writeln!(out, "  ClassAssertion(:Company {cid})");
    }

    // --- Fields, Licences, Facilities, Wellbores, Cores, ProductionReports ---
    let statuses = ["PRODUCING", "TESTING", "PLUGGED", "SUSPENDED"];
    for f in 0..num_fields {
        let field = format!(":Field{f}");
        let lic = format!(":Licence{f}");
        let op_idx = f % num_companies;
        let partner_idx = (f + 1) % num_companies;
        let op = format!(":Company{op_idx}");
        let partner = format!(":Company{partner_idx}");

        let _ = writeln!(out, "  Declaration(NamedIndividual({field}))");
        let _ = writeln!(out, "  ClassAssertion(:Field {field})");
        let _ = writeln!(
            out,
            "  DataPropertyAssertion(:fieldName {field} \"NORTH_FIELD_{f}\"^^xsd:string)"
        );

        let _ = writeln!(out, "  Declaration(NamedIndividual({lic}))");
        let _ = writeln!(out, "  ClassAssertion(:ProductionLicence {lic})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:hasLicence {field} {lic})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:hasOperator {lic} {op})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:holdsInterestIn {partner} {lic})");

        // Functional operator alias on first 4 fields -> merged with Company{op_idx} via FunctionalObjectProperty(hasOperator)!
        if f < 4 {
            let alias = format!(":OperatorAlias{f}");
            let _ = writeln!(out, "  Declaration(NamedIndividual({alias}))");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:hasOperator {lic} {alias})");
        }

        // Discovery (alternating OilDiscovery / GasDiscovery)
        let disc = format!(":Discovery{f}");
        let disc_cls = if f % 2 == 0 {
            "OilDiscovery"
        } else {
            "GasDiscovery"
        };
        let _ = writeln!(out, "  Declaration(NamedIndividual({disc}))");
        let _ = writeln!(out, "  ClassAssertion(:{disc_cls} {disc})");
        let _ = writeln!(out, "  ObjectPropertyAssertion(:belongsToField {disc} {field})");

        // 2 Facilities per field (1 Platform + 1 SemiSubmersible or SubseaStructure)
        let fac0 = format!(":Facility{f}_0");
        let fac1 = format!(":Facility{f}_1");
        let _ = writeln!(out, "  Declaration(NamedIndividual({fac0}))");
        let _ = writeln!(out, "  ClassAssertion(:Platform {fac0})");
        let _ = writeln!(
            out,
            "  DataPropertyAssertion(:facilityName {fac0} \"PLAT_{f}_A\"^^xsd:string)"
        );
        let wd0 = 120 + (f * 35);
        let _ = writeln!(
            out,
            "  DataPropertyAssertion(:waterDepthMeters {fac0} \"{wd0}.0\"^^xsd:double)"
        );

        let _ = writeln!(out, "  Declaration(NamedIndividual({fac1}))");
        let fac1_cls = if f % 2 == 0 {
            "SubseaStructure"
        } else {
            "SemiSubmersible"
        };
        let _ = writeln!(out, "  ClassAssertion(:{fac1_cls} {fac1})");
        let _ = writeln!(
            out,
            "  DataPropertyAssertion(:facilityName {fac1} \"RIG_{f}_B\"^^xsd:string)"
        );
        // Intentionally omit waterDepthMeters on odd fac1 to exercise OPTIONAL left-joins!
        if f % 2 == 0 {
            let wd1 = 210 + (f * 40);
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:waterDepthMeters {fac1} \"{wd1}.5\"^^xsd:double)"
            );
        }

        // 4 Wellbores per field
        let basin_idx = f % 3;
        for w in 0..4 {
            let wb = format!(":Wellbore{f}_{w}");
            let wb_cls = match w {
                0 | 1 => "ExplorationWellbore",
                2 => "DevelopmentWellbore",
                _ => "ShallowWellbore",
            };
            let fac = if w < 2 { &fac0 } else { &fac1 };
            let depth = 1800 + (f * 180) + (w * 750);
            let year = 2012 + ((f + w * 2) % 13);
            let status = statuses[(f + w) % statuses.len()];
            let fm = format!("Formation_{basin_idx}_{}_{}", w % 2, (f + w) % 2);

            let _ = writeln!(out, "  Declaration(NamedIndividual({wb}))");
            let _ = writeln!(out, "  ClassAssertion(:{wb_cls} {wb})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:drillingFacility {wb} {fac})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:fieldHasWellbore {field} {wb})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:penetratesUnit {wb} :{fm})");
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:totalDepthMeters {wb} \"{depth}.0\"^^xsd:double)"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:completionYear {wb} \"{year}\"^^xsd:integer)"
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:wellboreStatus {wb} \"{status}\"^^xsd:string)"
            );

            // Cores on exploration wellbores
            if w < 2 {
                let core = format!(":Core{f}_{w}");
                let core_len = 12 + ((f * 5 + w * 11) % 30);
                let _ = writeln!(out, "  Declaration(NamedIndividual({core}))");
                let _ = writeln!(out, "  ClassAssertion(:WellboreCore {core})");
                let _ = writeln!(out, "  ObjectPropertyAssertion(:hasCore {wb} {core})");
                let _ = writeln!(
                    out,
                    "  DataPropertyAssertion(:coreLengthMeters {core} \"{core_len}.5\"^^xsd:double)"
                );
            }
        }

        // Production reports on fields 0..10 (leaving last 2 fields inactive to test ActiveField inference!)
        if f + 2 < num_fields {
            for r in 0..3 {
                let rep = format!(":ProdReport{f}_{r}");
                let oil = 12000 + (f * 4500) + (r * 3200);
                let gas = 80000 + (f * 12000) + (r * 9500);
                let _ = writeln!(out, "  Declaration(NamedIndividual({rep}))");
                let _ = writeln!(out, "  ClassAssertion(:ProductionReport {rep})");
                let _ = writeln!(
                    out,
                    "  ObjectPropertyAssertion(:reportForField {rep} {field})"
                );
                let _ = writeln!(
                    out,
                    "  DataPropertyAssertion(:oilProductionSm3 {rep} \"{oil}.0\"^^xsd:double)"
                );
                let _ = writeln!(
                    out,
                    "  DataPropertyAssertion(:gasProductionSm3 {rep} \"{gas}.0\"^^xsd:double)"
                );
            }
        }
    }

    let _ = writeln!(out, ")");
    out
}
