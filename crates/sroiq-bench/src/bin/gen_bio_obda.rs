//! Deterministic OWL 2 Functional Syntax (`.ofn`) generator for the
//! **Bio-OBDA** biomedical pathway / gene / protein / tissue / disease
//! benchmark (modeled on Reactome & Fly-Anatomy OBDA/DL workloads).
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin gen_bio_obda -- \
//!     --out-dir sroiq/corpus/bio-obda --pathways 15
//! ```

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

const BIO_NS: &str = "http://bio-obda.example.org/reactome#";
const XSD_NS: &str = "http://www.w3.org/2001/XMLSchema#";

fn main() {
    let mut out_dir = PathBuf::from("sroiq/corpus/bio-obda");
    let mut pathways: usize = 15;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" if i + 1 < args.len() => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--pathways" if i + 1 < args.len() => {
                pathways = args[i + 1]
                    .parse()
                    .expect("--pathways must be a positive integer");
                i += 2;
            }
            other => panic!("unknown argument: {other}"),
        }
    }

    fs::create_dir_all(&out_dir).expect("create output directory");
    let ofn = generate_bio_obda(pathways);
    let path = out_dir.join("bio_obda.ofn");
    fs::write(&path, &ofn).expect("write bio_obda.ofn");
    println!(
        "Wrote {} ({} bytes) for {pathways} biomedical pathway trees",
        path.display(),
        ofn.len()
    );
}

fn generate_bio_obda(num_pathways: usize) -> String {
    let mut out = String::with_capacity(128 * 1024);
    let _ = writeln!(out, "Prefix(:=<{BIO_NS}>)");
    let _ = writeln!(out, "Prefix(xsd:=<{XSD_NS}>)");
    let _ = writeln!(out, "Ontology(<{BIO_NS}benchmark>");

    let classes = [
        "BiologicalEntity",
        "Pathway",
        "SuperPathway",
        "SubPathway",
        "Reaction",
        "Molecule",
        "Gene",
        "Protein",
        "Enzyme",
        "Kinase",
        "DrugTarget",
        "Disease",
        "OncologyDisease",
        "MetabolicDisease",
        "AnatomicalStructure",
        "Organ",
        "Tissue",
        "Compound",
        "ApprovedDrug",
    ];
    for c in classes {
        let _ = writeln!(out, "  Declaration(Class(:{c}))");
    }

    let obj_props = [
        "partOfPathway",
        "participatesIn",
        "encodes",
        "encodedBy",
        "regulates",
        "inhibits",
        "targets",
        "targetedBy",
        "expressedIn",
        "partOfAnatomy",
        "associatedWithDisease",
        "geneInPathway",
        "geneExpressedInOrgan",
    ];
    for p in obj_props {
        let _ = writeln!(out, "  Declaration(ObjectProperty(:{p}))");
    }

    let data_props = ["expressionLevel", "bindingAffinityNm", "pathwayId"];
    for dp in data_props {
        let _ = writeln!(out, "  Declaration(DataProperty(:{dp}))");
    }

    // Class hierarchy
    let subs = [
        ("Pathway", "BiologicalEntity"),
        ("SuperPathway", "Pathway"),
        ("SubPathway", "Pathway"),
        ("Reaction", "BiologicalEntity"),
        ("Molecule", "BiologicalEntity"),
        ("Gene", "Molecule"),
        ("Protein", "Molecule"),
        ("Enzyme", "Protein"),
        ("Kinase", "Enzyme"),
        ("DrugTarget", "Protein"),
        ("OncologyDisease", "Disease"),
        ("MetabolicDisease", "Disease"),
        ("Organ", "AnatomicalStructure"),
        ("Tissue", "AnatomicalStructure"),
        ("ApprovedDrug", "Compound"),
    ];
    for (sub, sup) in subs {
        let _ = writeln!(out, "  SubClassOf(:{sub} :{sup})");
    }

    let _ = writeln!(out, "  DisjointClasses(:Gene :Protein :Compound :Disease)");
    let _ = writeln!(out, "  DisjointClasses(:OncologyDisease :MetabolicDisease)");

    // Existential equivalence: DrugTarget ≡ Protein ⊓ ∃targetedBy.ApprovedDrug
    let _ = writeln!(
        out,
        "  EquivalentClasses(:DrugTarget ObjectIntersectionOf(:Protein ObjectSomeValuesFrom(:targetedBy :ApprovedDrug)))"
    );

    // RBox: transitivity, inverses, subproperties, SROIQ property chains
    let _ = writeln!(out, "  TransitiveObjectProperty(:partOfPathway)");
    let _ = writeln!(out, "  TransitiveObjectProperty(:partOfAnatomy)");
    let _ = writeln!(out, "  SubObjectPropertyOf(:inhibits :regulates)");
    let _ = writeln!(out, "  InverseObjectProperties(:encodes :encodedBy)");
    let _ = writeln!(out, "  InverseObjectProperties(:targets :targetedBy)");
    // Gene --encodes--> Protein --participatesIn--> SubPathway --partOfPathway*--> SuperPathway
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:encodes :participatesIn) :geneInPathway)"
    );
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:geneInPathway :partOfPathway) :geneInPathway)"
    );
    // Gene --encodes--> Protein --expressedIn--> Tissue --partOfAnatomy*--> Organ
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:encodes :expressedIn) :geneExpressedInOrgan)"
    );
    let _ = writeln!(
        out,
        "  SubObjectPropertyOf(ObjectPropertyChain(:geneExpressedInOrgan :partOfAnatomy) :geneExpressedInOrgan)"
    );

    // Anatomy hierarchy (3 organs -> 6 tissues)
    let organs = ["Brain", "Liver", "Heart"];
    for (oi, organ) in organs.iter().enumerate() {
        let _ = writeln!(out, "  Declaration(NamedIndividual(:{organ}))");
        let _ = writeln!(out, "  ClassAssertion(:Organ :{organ})");
        for t in 0..2 {
            let tissue = format!("Tissue_{oi}_{t}");
            let _ = writeln!(out, "  Declaration(NamedIndividual(:{tissue}))");
            let _ = writeln!(out, "  ClassAssertion(:Tissue :{tissue})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:partOfAnatomy :{tissue} :{organ})"
            );
        }
    }

    // Diseases
    for d in 0..4 {
        let dis = format!(":Disease{d}");
        let cls = if d % 2 == 0 {
            "OncologyDisease"
        } else {
            "MetabolicDisease"
        };
        let _ = writeln!(out, "  Declaration(NamedIndividual({dis}))");
        let _ = writeln!(out, "  ClassAssertion(:{cls} {dis})");
    }

    // 3 SuperPathways
    for sp in 0..3 {
        let sp_id = format!(":SuperPathway{sp}");
        let _ = writeln!(out, "  Declaration(NamedIndividual({sp_id}))");
        let _ = writeln!(out, "  ClassAssertion(:SuperPathway {sp_id})");
    }

    // SubPathways, Genes, Proteins, Drugs
    for p in 0..num_pathways {
        let sub_id = format!(":SubPathway{p}");
        let sp_id = format!(":SuperPathway{}", p % 3);
        let _ = writeln!(out, "  Declaration(NamedIndividual({sub_id}))");
        let _ = writeln!(out, "  ClassAssertion(:SubPathway {sub_id})");
        let _ = writeln!(
            out,
            "  ObjectPropertyAssertion(:partOfPathway {sub_id} {sp_id})"
        );
        let _ = writeln!(
            out,
            "  DataPropertyAssertion(:pathwayId {sub_id} \"R-HSA-{p}\"^^xsd:string)"
        );

        for k in 0..4 {
            let gene = format!(":Gene{p}_{k}");
            let prot = format!(":Protein{p}_{k}");
            let prot_cls = if k == 0 { "Kinase" } else { "Enzyme" };
            let tissue = format!(":Tissue_{}_{}", (p + k) % 3, k % 2);
            let expr = format!("{}.{}", 2 + ((p * 3 + k * 7) % 18), (p + k) % 10);

            let _ = writeln!(out, "  Declaration(NamedIndividual({gene}))");
            let _ = writeln!(out, "  ClassAssertion(:Gene {gene})");
            let _ = writeln!(out, "  Declaration(NamedIndividual({prot}))");
            let _ = writeln!(out, "  ClassAssertion(:{prot_cls} {prot})");
            let _ = writeln!(out, "  ObjectPropertyAssertion(:encodes {gene} {prot})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:participatesIn {prot} {sub_id})"
            );
            let _ = writeln!(out, "  ObjectPropertyAssertion(:expressedIn {prot} {tissue})");
            let _ = writeln!(
                out,
                "  ObjectPropertyAssertion(:associatedWithDisease {prot} :Disease{})",
                (p + k) % 4
            );
            let _ = writeln!(
                out,
                "  DataPropertyAssertion(:expressionLevel {prot} \"{expr}\"^^xsd:double)"
            );

            // Approved drug targets every Kinase (k == 0) -> infers DrugTarget via inverse(targets) = targetedBy!
            if k == 0 {
                let drug = format!(":Drug{p}");
                let aff = 5 + ((p * 13) % 90);
                let _ = writeln!(out, "  Declaration(NamedIndividual({drug}))");
                let _ = writeln!(out, "  ClassAssertion(:ApprovedDrug {drug})");
                let _ = writeln!(out, "  ObjectPropertyAssertion(:targets {drug} {prot})");
                let _ = writeln!(out, "  ObjectPropertyAssertion(:inhibits {drug} {prot})");
                let _ = writeln!(
                    out,
                    "  DataPropertyAssertion(:bindingAffinityNm {drug} \"{aff}.0\"^^xsd:double)"
                );
            }
        }
    }

    let _ = writeln!(out, ")");
    out
}
