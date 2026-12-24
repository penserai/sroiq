//! Command-line interface for the **SROIQ** OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) reasoner.
//!
//! Supports bounded-memory streaming ingestion across OWL 2 Functional Syntax (`.ofn`),
//! OWL/XML (`.owx`), RDF/XML (`.owl`/`.rdf`), and Turtle (`.ttl`).

use clap::{Parser, Subcommand};
use serde::Serialize;
use sroiq_syntax::{
    Concept, ConceptName, DataPropertyName, IndividualName, Interner, Ontology, Role, RoleName,
};
use sroiq_tableau::certificates::export_constructive_subsumption_lean4;
use sroiq_tableau::justification::{
    EntailmentQuery, find_all_minimal_justifications, find_one_minimal_justification,
    render_justification,
};
use sroiq_tableau::kernel_cert::{
    export_verified_class_assertion_lean4, export_verified_fibre_divisibility_lean4,
    export_verified_inconsistency_lean4, export_verified_population_cancellation_lean4,
    export_verified_subsumption_lean4,
};
use sroiq_tableau::population::{self, Limits as PopulationLimits};
use sroiq_tableau::reasoner::Consistency;
use sroiq_tableau::services::{QueryValue, ReasonerSession, SparqlResult};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Instant;

#[derive(Debug, Parser)]
#[command(
    name = "sroiq",
    version,
    about = "Byte-deterministic, source-certified hybrid OWL 2 DL (SROIQ(D)) reasoner",
    long_about = None
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Classify an ontology and output its closed named-class hierarchy.
    Classify {
        /// Path to an OWL 2 ontology (.ofn, .owx, .owl, .rdf, .ttl).
        file: PathBuf,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Check ontology consistency (exit 0 = consistent, 1 = inconsistent, 2 = unknown).
    Consistent {
        /// Path to an OWL 2 ontology (.ofn, .owx, .owl, .rdf, .ttl).
        file: PathBuf,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Realize all named individuals to their most-specific named classes.
    Realize {
        /// Path to an OWL 2 ontology (.ofn, .owx, .owl, .rdf, .ttl).
        file: PathBuf,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Check whether `sub_iri ⊑ sup_iri` is entailed (exit 0 = entailed, 1 = not entailed).
    Subclass {
        /// Path to an OWL 2 ontology.
        file: PathBuf,
        /// Subclass IRI.
        sub_iri: String,
        /// Superclass IRI.
        sup_iri: String,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// List inferred named instances of `class_iri`.
    Instances {
        /// Path to an OWL 2 ontology.
        file: PathBuf,
        /// Target class IRI.
        class_iri: String,
        /// Return only direct (most-specific) instances.
        #[arg(long)]
        direct: bool,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Evaluate a SPARQL 1.1 SELECT or ASK query under full OWL 2 DL entailment.
    Query {
        /// Path to an OWL 2 ontology.
        file: PathBuf,
        /// SPARQL 1.1 query string (SELECT or ASK).
        sparql: String,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Compute minimal justifications (responsible axiom subsets) for an entailment.
    Justify {
        /// Path to an OWL 2 ontology.
        file: PathBuf,
        /// Justify ontology inconsistency.
        #[arg(long)]
        inconsistent: bool,
        /// Justify unsatisfiability of this class IRI.
        #[arg(long)]
        unsat: Option<String>,
        /// Subclass IRI for a subsumption justification (requires --sup).
        #[arg(long)]
        sub: Option<String>,
        /// Superclass IRI for a subsumption justification (requires --sub).
        #[arg(long)]
        sup: Option<String>,
        /// Individual IRI for a class-assertion justification (requires --class).
        #[arg(long)]
        individual: Option<String>,
        /// Class IRI for a class-assertion justification (requires --individual).
        #[arg(long = "class")]
        class_iri: Option<String>,
        /// Enumerate all minimal justifications (default: one).
        #[arg(long)]
        all: bool,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Export a zero-`sorry`, zero-custom-`axiom` Lean 4 (v4.36.0) proof certificate.
    Prove {
        /// Path to an OWL 2 ontology.
        file: PathBuf,
        /// Export an inconsistency refutation (`: False`).
        #[arg(long)]
        inconsistent: bool,
        /// Subclass IRI for a subsumption proof (requires --sup).
        #[arg(long)]
        sub: Option<String>,
        /// Superclass IRI for a subsumption proof (requires --sub).
        #[arg(long)]
        sup: Option<String>,
        /// Individual IRI for a class-assertion proof (requires --class).
        #[arg(long)]
        individual: Option<String>,
        /// Class IRI for a class-assertion proof (requires --individual).
        #[arg(long = "class")]
        class_iri: Option<String>,
        /// Export a standalone finite-population cancellation proof for this class IRI.
        #[arg(long)]
        population: Option<String>,
        /// Export a standalone functional fibre divisibility refutation (`: False`).
        #[arg(long)]
        fibre: bool,
        /// Lean 4 theorem identifier to emit.
        #[arg(long, default_value = "sroiq_cert")]
        theorem: String,
    },
    /// Emit a complete JSON reasoning snapshot used by the Protégé 5.6+ plugin.
    #[command(name = "protege-snapshot")]
    ProtegeSnapshot {
        /// Path to an OWL 2 ontology (.ofn, .owx, .owl, .rdf, .ttl).
        file: PathBuf,
        /// Also compute full ABox realization (individual types, same/different individuals).
        #[arg(long)]
        realize: bool,
    },
}

#[derive(Debug, Serialize)]
struct ClassifyOutput {
    consistent: bool,
    consistency: &'static str,
    classes: Vec<String>,
    direct_subsumptions: Vec<(String, String)>,
    equivalence_classes: Vec<Vec<String>>,
    unsatisfiable: Vec<String>,
    duration_ms: u64,
}

#[derive(Debug, Serialize)]
struct ConsistentOutput {
    consistent: bool,
    status: &'static str,
    duration_ms: u64,
}

#[derive(Debug, Serialize)]
struct RealizeOutput {
    consistent: bool,
    assertions: Vec<(String, String)>,
    types_by_individual: BTreeMap<String, Vec<String>>,
    duration_ms: u64,
}

#[derive(Debug, Serialize)]
struct SubclassOutput {
    sub: String,
    sup: String,
    entailed: bool,
    duration_ms: u64,
}

#[derive(Debug, Serialize)]
struct InstancesOutput {
    class: String,
    direct: bool,
    instances: Vec<String>,
    duration_ms: u64,
}

#[derive(Debug, Serialize)]
struct JustifyOutput {
    justifications: Vec<Vec<String>>,
    duration_ms: u64,
}

#[derive(Debug, Serialize)]
struct ProtegeSnapshotOutput {
    version: &'static str,
    consistency: &'static str,
    consistent: bool,
    classes: Vec<String>,
    direct_subsumptions: Vec<(String, String)>,
    equivalence_classes: Vec<Vec<String>>,
    unsatisfiable: Vec<String>,
    object_properties: Vec<String>,
    sub_object_properties: Vec<(String, String)>,
    equivalent_object_properties: Vec<Vec<String>>,
    inverse_object_properties: Vec<(String, String)>,
    data_properties: Vec<String>,
    sub_data_properties: Vec<(String, String)>,
    equivalent_data_properties: Vec<Vec<String>>,
    individuals: Vec<String>,
    direct_types: BTreeMap<String, Vec<String>>,
    same_individuals: BTreeMap<String, Vec<String>>,
    different_individuals: BTreeMap<String, Vec<String>>,
    duration_ms: u64,
}

fn load_ontology(path: &Path) -> Result<Ontology, String> {
    sroiq_io::load_path_streaming(path)
}

fn consistency_str(c: Consistency) -> &'static str {
    match c {
        Consistency::Consistent => "consistent",
        Consistency::Inconsistent => "inconsistent",
        Consistency::Unknown => "unknown",
    }
}

fn public_concepts(interner: &Interner) -> Vec<ConceptName> {
    (0..interner.concept_count())
        .map(|i| ConceptName::from_raw(i as u32))
        .filter(|&c| interner.is_public_concept(c))
        .collect()
}

fn public_roles(interner: &Interner) -> Vec<RoleName> {
    (0..interner.role_count())
        .map(|i| RoleName::from_raw(i as u32))
        .filter(|&r| interner.is_public_role(r))
        .collect()
}

fn all_data_properties(interner: &Interner) -> Vec<DataPropertyName> {
    (0..interner.data_property_count())
        .map(|i| DataPropertyName::from_raw(i as u32))
        .collect()
}

fn named_individuals(interner: &Interner) -> Vec<IndividualName> {
    (0..interner.individual_count())
        .map(|i| IndividualName::from_raw(i as u32))
        .filter(|&ind| interner.is_named_individual(ind))
        .collect()
}

fn run_classify(path: &Path) -> Result<ClassifyOutput, String> {
    let start = Instant::now();
    let ontology = load_ontology(path)?;
    let session = ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
    let cons = session.check_consistency();
    let hierarchy = session.classify().map_err(|e| format!("{e:?}"))?;
    let interner = session.compiled().source_ontology.interner();

    let mut classes: Vec<String> = public_concepts(interner)
        .into_iter()
        .filter_map(|c| interner.resolve_concept(c).map(str::to_owned))
        .collect();
    classes.sort();

    let mut direct_subsumptions: Vec<(String, String)> = hierarchy
        .direct_subsumptions
        .iter()
        .filter_map(|(sub, sup)| {
            Some((
                interner.resolve_concept(*sub)?.to_owned(),
                interner.resolve_concept(*sup)?.to_owned(),
            ))
        })
        .collect();
    direct_subsumptions.sort();

    let mut equivalence_classes: Vec<Vec<String>> = hierarchy
        .equivalence_classes
        .iter()
        .map(|cls| {
            let mut iris: Vec<String> = cls
                .iter()
                .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
                .collect();
            iris.sort();
            iris
        })
        .filter(|v| v.len() > 1)
        .collect();
    equivalence_classes.sort();

    let mut unsatisfiable: Vec<String> = hierarchy
        .unsatisfiable
        .iter()
        .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
        .collect();
    unsatisfiable.sort();

    Ok(ClassifyOutput {
        consistent: cons == Consistency::Consistent,
        consistency: consistency_str(cons),
        classes,
        direct_subsumptions,
        equivalence_classes,
        unsatisfiable,
        duration_ms: start.elapsed().as_millis() as u64,
    })
}

fn run_realize(path: &Path) -> Result<RealizeOutput, String> {
    let start = Instant::now();
    let ontology = load_ontology(path)?;
    let session = ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
    let cons = session.check_consistency();
    let realization = session.realize().map_err(|e| format!("{e:?}"))?;
    let interner = session.compiled().source_ontology.interner();

    let mut assertions: Vec<(String, String)> = Vec::new();
    let mut by_ind: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (concept, ind) in &realization.assertions {
        if let (Some(c_iri), Some(i_iri)) = (
            interner.resolve_concept(*concept),
            interner.resolve_individual(*ind),
        ) {
            assertions.push((i_iri.to_owned(), c_iri.to_owned()));
            by_ind
                .entry(i_iri.to_owned())
                .or_default()
                .insert(c_iri.to_owned());
        }
    }
    assertions.sort();
    let types_by_individual = by_ind
        .into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect();

    Ok(RealizeOutput {
        consistent: cons == Consistency::Consistent,
        assertions,
        types_by_individual,
        duration_ms: start.elapsed().as_millis() as u64,
    })
}

fn run_protege_snapshot(path: &Path, include_realize: bool) -> Result<ProtegeSnapshotOutput, String> {
    let start = Instant::now();
    let ontology = load_ontology(path)?;
    let session = ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
    let cons = session.check_consistency();
    let interner = session.compiled().source_ontology.interner();

    let mut classes: Vec<String> = public_concepts(interner)
        .into_iter()
        .filter_map(|c| interner.resolve_concept(c).map(str::to_owned))
        .collect();
    classes.sort();

    let roles = public_roles(interner);
    let mut object_properties: Vec<String> = roles
        .iter()
        .filter_map(|&r| interner.resolve_role(r).map(str::to_owned))
        .collect();
    object_properties.sort();

    let data_props = all_data_properties(interner);
    let mut data_properties: Vec<String> = data_props
        .iter()
        .filter_map(|&d| interner.resolve_data_property(d).map(str::to_owned))
        .collect();
    data_properties.sort();

    let named_inds = named_individuals(interner);
    let mut individuals: Vec<String> = named_inds
        .iter()
        .filter_map(|&i| interner.resolve_individual(i).map(str::to_owned))
        .collect();
    individuals.sort();

    let hierarchy = session.classify().map_err(|e| format!("{e:?}"))?;
    let mut direct_subsumptions: Vec<(String, String)> = hierarchy
        .direct_subsumptions
        .iter()
        .filter_map(|(sub, sup)| {
            Some((
                interner.resolve_concept(*sub)?.to_owned(),
                interner.resolve_concept(*sup)?.to_owned(),
            ))
        })
        .collect();
    direct_subsumptions.sort();

    let mut equivalence_classes: Vec<Vec<String>> = hierarchy
        .equivalence_classes
        .iter()
        .map(|cls| {
            let mut iris: Vec<String> = cls
                .iter()
                .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
                .collect();
            iris.sort();
            iris
        })
        .filter(|v| v.len() > 1)
        .collect();
    equivalence_classes.sort();

    let mut unsatisfiable: Vec<String> = hierarchy
        .unsatisfiable
        .iter()
        .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
        .collect();
    unsatisfiable.sort();

    // Object property hierarchy & inverses (direct).
    let mut sub_object_properties: Vec<(String, String)> = Vec::new();
    let mut eq_obj_groups: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut inverse_object_properties: Vec<(String, String)> = Vec::new();
    if cons == Consistency::Consistent {
        for &r in &roles {
            let Some(r_iri) = interner.resolve_role(r) else {
                continue;
            };
            if let Ok(sups) = session.super_object_properties(Role::Atomic(r), true) {
                for sup in sups {
                    if let Role::Atomic(sup_name) = sup
                        && let Some(sup_iri) = interner.resolve_role(sup_name)
                        && sup_iri != r_iri
                    {
                        sub_object_properties.push((r_iri.to_owned(), sup_iri.to_owned()));
                    }
                }
            }
            if let Ok(eqs) = session.equivalent_object_properties(Role::Atomic(r)) {
                let mut group: Vec<String> = eqs
                    .into_iter()
                    .filter_map(|er| match er {
                        Role::Atomic(n) => interner.resolve_role(n).map(str::to_owned),
                        _ => None,
                    })
                    .collect();
                group.sort();
                group.dedup();
                if group.len() > 1 {
                    eq_obj_groups.insert(group);
                }
            }
            if let Ok(invs) = session.inverse_object_properties(Role::Atomic(r)) {
                for inv in invs {
                    if let Role::Atomic(inv_name) = inv
                        && let Some(inv_iri) = interner.resolve_role(inv_name)
                    {
                        inverse_object_properties.push((r_iri.to_owned(), inv_iri.to_owned()));
                    }
                }
            }
        }
    }
    sub_object_properties.sort();
    sub_object_properties.dedup();
    inverse_object_properties.sort();
    inverse_object_properties.dedup();

    // Data property hierarchy.
    let mut sub_data_properties: Vec<(String, String)> = Vec::new();
    let mut eq_data_groups: BTreeSet<Vec<String>> = BTreeSet::new();
    if cons == Consistency::Consistent {
        for &d in &data_props {
            let Some(d_iri) = interner.resolve_data_property(d) else {
                continue;
            };
            if let Ok(sups) = session.super_data_properties(d, true) {
                for sup in sups {
                    if let Some(sup_iri) = interner.resolve_data_property(sup)
                        && sup_iri != d_iri
                    {
                        sub_data_properties.push((d_iri.to_owned(), sup_iri.to_owned()));
                    }
                }
            }
            if let Ok(eqs) = session.equivalent_data_properties(d) {
                let mut group: Vec<String> = eqs
                    .into_iter()
                    .filter_map(|ed| interner.resolve_data_property(ed).map(str::to_owned))
                    .collect();
                group.sort();
                group.dedup();
                if group.len() > 1 {
                    eq_data_groups.insert(group);
                }
            }
        }
    }
    sub_data_properties.sort();
    sub_data_properties.dedup();

    let mut direct_types: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut same_individuals: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut different_individuals: BTreeMap<String, Vec<String>> = BTreeMap::new();

    if include_realize && cons == Consistency::Consistent {
        let realization = session.realize().map_err(|e| format!("{e:?}"))?;
        let mut by_ind: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (concept, ind) in &realization.assertions {
            if let (Some(c_iri), Some(i_iri)) = (
                interner.resolve_concept(*concept),
                interner.resolve_individual(*ind),
            ) {
                by_ind
                    .entry(i_iri.to_owned())
                    .or_default()
                    .insert(c_iri.to_owned());
            }
        }
        direct_types = by_ind
            .into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect();

        // Populate same/different individuals for small/medium ABoxes (cap at 2,000 individuals
        // to keep Protégé interactive snapshots fast).
        if named_inds.len() <= 2_000 {
            for &ind in &named_inds {
                let Some(i_iri) = interner.resolve_individual(ind) else {
                    continue;
                };
                if let Ok(same) = session.same_individuals(ind) {
                    let mut list: Vec<String> = same
                        .into_iter()
                        .filter_map(|other| interner.resolve_individual(other).map(str::to_owned))
                        .filter(|s| s != i_iri)
                        .collect();
                    list.sort();
                    if !list.is_empty() {
                        same_individuals.insert(i_iri.to_owned(), list);
                    }
                }
                if let Ok(diff) = session.different_individuals(ind) {
                    let mut list: Vec<String> = diff
                        .into_iter()
                        .filter_map(|other| interner.resolve_individual(other).map(str::to_owned))
                        .collect();
                    list.sort();
                    if !list.is_empty() {
                        different_individuals.insert(i_iri.to_owned(), list);
                    }
                }
            }
        }
    }

    Ok(ProtegeSnapshotOutput {
        version: env!("CARGO_PKG_VERSION"),
        consistency: consistency_str(cons),
        consistent: cons == Consistency::Consistent,
        classes,
        direct_subsumptions,
        equivalence_classes,
        unsatisfiable,
        object_properties,
        sub_object_properties,
        equivalent_object_properties: eq_obj_groups.into_iter().collect(),
        inverse_object_properties,
        data_properties,
        sub_data_properties,
        equivalent_data_properties: eq_data_groups.into_iter().collect(),
        individuals,
        direct_types,
        same_individuals,
        different_individuals,
        duration_ms: start.elapsed().as_millis() as u64,
    })
}

fn execute(cli: Cli) -> Result<ExitCode, String> {
    match cli.command {
        Command::Classify { file, json } => {
            let out = run_classify(&file)?;
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "Consistency: {} | Classes: {} | Direct subsumptions: {} | Unsatisfiable: {} ({} ms)",
                    out.consistency,
                    out.classes.len(),
                    out.direct_subsumptions.len(),
                    out.unsatisfiable.len(),
                    out.duration_ms
                );
                for (sub, sup) in &out.direct_subsumptions {
                    println!("  {sub} ⊑ {sup}");
                }
                for eq in &out.equivalence_classes {
                    println!("  ≡ {}", eq.join(" = "));
                }
                for u in &out.unsatisfiable {
                    println!("  ⊥ {u}");
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Consistent { file, json } => {
            let start = Instant::now();
            let ontology = load_ontology(&file)?;
            let session =
                ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
            let cons = session.check_consistency();
            let out = ConsistentOutput {
                consistent: cons == Consistency::Consistent,
                status: consistency_str(cons),
                duration_ms: start.elapsed().as_millis() as u64,
            };
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
                );
            } else {
                println!("{} ({} ms)", out.status, out.duration_ms);
            }
            Ok(match cons {
                Consistency::Consistent => ExitCode::SUCCESS,
                Consistency::Inconsistent => ExitCode::from(1),
                Consistency::Unknown => ExitCode::from(2),
            })
        }
        Command::Realize { file, json } => {
            let out = run_realize(&file)?;
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "Consistent: {} | Assertions: {} ({} ms)",
                    out.consistent,
                    out.assertions.len(),
                    out.duration_ms
                );
                for (ind, classes) in &out.types_by_individual {
                    println!("  {ind} : {}", classes.join(", "));
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Subclass {
            file,
            sub_iri,
            sup_iri,
            json,
        } => {
            let start = Instant::now();
            let ontology = load_ontology(&file)?;
            let sub = ontology
                .interner()
                .get_concept(&sub_iri)
                .ok_or_else(|| format!("unknown class IRI: {sub_iri}"))?;
            let sup = ontology
                .interner()
                .get_concept(&sup_iri)
                .ok_or_else(|| format!("unknown class IRI: {sup_iri}"))?;
            let session =
                ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
            let entailed = session
                .is_named_subsumed_by(sub, sup)
                .map_err(|e| format!("{e:?}"))?
                .try_holds()
                .map_err(|e| format!("{e:?}"))?;
            let out = SubclassOutput {
                sub: sub_iri,
                sup: sup_iri,
                entailed,
                duration_ms: start.elapsed().as_millis() as u64,
            };
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
                );
            } else {
                println!("{} ({} ms)", out.entailed, out.duration_ms);
            }
            Ok(if entailed {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            })
        }
        Command::Instances {
            file,
            class_iri,
            direct,
            json,
        } => {
            let start = Instant::now();
            let ontology = load_ontology(&file)?;
            let cls = ontology
                .interner()
                .get_concept(&class_iri)
                .ok_or_else(|| format!("unknown class IRI: {class_iri}"))?;
            let session =
                ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
            let interner = session.compiled().source_ontology.interner();
            let mut instances: Vec<String> = if direct {
                let real = session.realize().map_err(|e| format!("{e:?}"))?;
                real.assertions
                    .iter()
                    .filter(|(c, _)| *c == cls)
                    .filter_map(|(_, ind)| interner.resolve_individual(*ind).map(str::to_owned))
                    .collect()
            } else {
                session
                    .instances_of(&Concept::Named(cls))
                    .map_err(|e| format!("{e:?}"))?
                    .into_iter()
                    .filter_map(|ind| interner.resolve_individual(ind).map(str::to_owned))
                    .collect()
            };
            instances.sort();
            instances.dedup();
            let out = InstancesOutput {
                class: class_iri,
                direct,
                instances,
                duration_ms: start.elapsed().as_millis() as u64,
            };
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
                );
            } else {
                for ind in &out.instances {
                    println!("{ind}");
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Query { file, sparql, json } => {
            let ontology = load_ontology(&file)?;
            let session =
                ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
            let result = session
                .query_sparql(&sparql)
                .map_err(|e| format!("{e:?}"))?;
            let interner = session.compiled().source_ontology.interner();
            match result {
                SparqlResult::Boolean(b) => {
                    if json {
                        println!("{}", serde_json::json!({ "boolean": b }));
                    } else {
                        println!("{b}");
                    }
                }
                SparqlResult::Solutions { vars, rows } => {
                    let var_names: Vec<String> = vars.iter().map(|(_, n)| n.clone()).collect();
                    let formatted_rows: Vec<BTreeMap<String, String>> = rows
                        .iter()
                        .map(|row| {
                            let mut map = BTreeMap::new();
                            for (qv, name) in &vars {
                                if let Some(val) = row.get(qv) {
                                    let s = match val {
                                        QueryValue::Individual(ind) => interner
                                            .resolve_individual(*ind)
                                            .unwrap_or("")
                                            .to_owned(),
                                        QueryValue::Literal(lit) => lit.lexical.clone(),
                                    };
                                    map.insert(name.clone(), s);
                                }
                            }
                            map
                        })
                        .collect();
                    if json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "vars": var_names,
                                "bindings": formatted_rows,
                            }))
                            .map_err(|e| e.to_string())?
                        );
                    } else {
                        println!("{}", var_names.join("\t"));
                        for row in &formatted_rows {
                            let cols: Vec<&str> = var_names
                                .iter()
                                .map(|v| row.get(v).map_or("", String::as_str))
                                .collect();
                            println!("{}", cols.join("\t"));
                        }
                    }
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Justify {
            file,
            inconsistent,
            unsat,
            sub,
            sup,
            individual,
            class_iri,
            all,
            json,
        } => {
            let start = Instant::now();
            let ontology = load_ontology(&file)?;
            let query = if inconsistent {
                EntailmentQuery::Inconsistency
            } else if let Some(c_iri) = unsat {
                let c = ontology
                    .interner()
                    .get_concept(&c_iri)
                    .ok_or_else(|| format!("unknown class IRI: {c_iri}"))?;
                EntailmentQuery::Unsatisfiability(Concept::Named(c))
            } else if let (Some(sub_iri), Some(sup_iri)) = (sub, sup) {
                let sc = ontology
                    .interner()
                    .get_concept(&sub_iri)
                    .ok_or_else(|| format!("unknown class IRI: {sub_iri}"))?;
                let sp = ontology
                    .interner()
                    .get_concept(&sup_iri)
                    .ok_or_else(|| format!("unknown class IRI: {sup_iri}"))?;
                EntailmentQuery::NamedSubsumption { sub: sc, sup: sp }
            } else if let (Some(ind_iri), Some(cls_iri)) = (individual, class_iri) {
                let i = ontology
                    .interner()
                    .get_individual(&ind_iri)
                    .ok_or_else(|| format!("unknown individual IRI: {ind_iri}"))?;
                let c = ontology
                    .interner()
                    .get_concept(&cls_iri)
                    .ok_or_else(|| format!("unknown class IRI: {cls_iri}"))?;
                EntailmentQuery::Instance {
                    individual: i,
                    concept: Concept::Named(c),
                }
            } else {
                return Err(
                    "specify one of --inconsistent, --unsat <IRI>, --sub <A> --sup <B>, or --individual <I> --class <C>"
                        .to_owned(),
                );
            };

            let sets = if all {
                find_all_minimal_justifications(&ontology, &query, 16)
                    .map_err(|e| format!("{e:?}"))?
            } else {
                find_one_minimal_justification(&ontology, &query)
                    .map_err(|e| format!("{e:?}"))?
                    .into_iter()
                    .collect()
            };

            let justifications: Vec<Vec<String>> = sets
                .iter()
                .map(|j| {
                    render_justification(&ontology, j)
                        .lines()
                        .map(str::to_owned)
                        .filter(|l| !l.trim().is_empty())
                        .collect()
                })
                .collect();

            let out = JustifyOutput {
                justifications,
                duration_ms: start.elapsed().as_millis() as u64,
            };
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
                );
            } else if out.justifications.is_empty() {
                println!("No justification found (entailment does not hold).");
            } else {
                for (idx, j) in out.justifications.iter().enumerate() {
                    println!("Justification #{}:", idx + 1);
                    for line in j {
                        println!("  {line}");
                    }
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Prove {
            file,
            inconsistent,
            sub,
            sup,
            individual,
            class_iri,
            population,
            fibre,
            theorem,
        } => {
            let ontology = load_ontology(&file)?;
            let lean = if inconsistent {
                export_verified_inconsistency_lean4(&ontology, None, &theorem)
            } else if let (Some(sub_iri), Some(sup_iri)) = (sub, sup) {
                let sc = ontology
                    .interner()
                    .get_concept(&sub_iri)
                    .ok_or_else(|| format!("unknown class IRI: {sub_iri}"))?;
                let sp = ontology
                    .interner()
                    .get_concept(&sup_iri)
                    .ok_or_else(|| format!("unknown class IRI: {sup_iri}"))?;
                export_constructive_subsumption_lean4(&ontology, sc, sp, &theorem).or_else(|| {
                    export_verified_subsumption_lean4(
                        &ontology,
                        &Concept::Named(sc),
                        &Concept::Named(sp),
                        None,
                        &theorem,
                    )
                })
            } else if let (Some(ind_iri), Some(cls_iri)) = (individual, class_iri) {
                let i = ontology
                    .interner()
                    .get_individual(&ind_iri)
                    .ok_or_else(|| format!("unknown individual IRI: {ind_iri}"))?;
                let c = ontology
                    .interner()
                    .get_concept(&cls_iri)
                    .ok_or_else(|| format!("unknown class IRI: {cls_iri}"))?;
                export_verified_class_assertion_lean4(
                    &ontology,
                    i,
                    &Concept::Named(c),
                    None,
                    &theorem,
                )
            } else if let Some(pop_iri) = population {
                let c = ontology
                    .interner()
                    .get_concept(&pop_iri)
                    .ok_or_else(|| format!("unknown class IRI: {pop_iri}"))?;
                let analysis =
                    population::derive(Arc::new(ontology), PopulationLimits::default());
                analysis
                    .empty
                    .get(&c)
                    .and_then(|v| export_verified_population_cancellation_lean4(v, &theorem))
            } else if fibre {
                let analysis =
                    population::derive(Arc::new(ontology), PopulationLimits::default());
                analysis
                    .divisibility
                    .as_deref()
                    .and_then(|v| export_verified_fibre_divisibility_lean4(v, &theorem))
            } else {
                return Err(
                    "specify one of --inconsistent, --sub <A> --sup <B>, --individual <I> --class <C>, --population <C>, or --fibre"
                        .to_owned(),
                );
            };

            match lean {
                Some(code) => {
                    print!("{code}");
                    Ok(ExitCode::SUCCESS)
                }
                None => Err(
                    "could not emit a zero-sorry Lean 4 certificate (entailment may not hold or falls outside the kernel-replay fragment)"
                        .to_owned(),
                ),
            }
        }
        Command::ProtegeSnapshot { file, realize } => {
            let out = run_protege_snapshot(&file, realize)?;
            println!(
                "{}",
                serde_json::to_string(&out).map_err(|e| e.to_string())?
            );
            Ok(ExitCode::SUCCESS)
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match execute(cli) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn sample_ofn() -> tempfile::NamedTempFile {
        let mut tmp = tempfile::Builder::new()
            .suffix(".ofn")
            .tempfile()
            .expect("temp ofn");
        writeln!(
            tmp,
            r"Prefix(:=<http://ex/>)
Ontology(<http://ex/ont>
  Declaration(Class(:Animal))
  Declaration(Class(:Mammal))
  Declaration(Class(:Dog))
  Declaration(ObjectProperty(:parentOf))
  Declaration(ObjectProperty(:childOf))
  Declaration(NamedIndividual(:fido))
  SubClassOf(:Dog :Mammal)
  SubClassOf(:Mammal :Animal)
  InverseObjectProperties(:parentOf :childOf)
  ClassAssertion(:Dog :fido)
)"
        )
        .expect("write ofn");
        tmp
    }

    #[test]
    fn classify_realize_and_protege_snapshot_work() {
        let tmp = sample_ofn();
        let cls = run_classify(tmp.path()).expect("classify");
        assert!(cls.consistent);
        assert!(
            cls.direct_subsumptions
                .contains(&("http://ex/Dog".to_owned(), "http://ex/Mammal".to_owned()))
        );
        assert!(
            cls.direct_subsumptions
                .contains(&("http://ex/Mammal".to_owned(), "http://ex/Animal".to_owned()))
        );

        let real = run_realize(tmp.path()).expect("realize");
        assert!(real.consistent);
        assert!(
            real.assertions
                .contains(&("http://ex/fido".to_owned(), "http://ex/Dog".to_owned()))
        );

        let snap = run_protege_snapshot(tmp.path(), true).expect("protege snapshot");
        assert!(snap.consistent);
        assert!(snap.classes.contains(&"http://ex/Animal".to_owned()));
        assert!(snap.direct_types.contains_key("http://ex/fido"));
        assert!(
            snap.inverse_object_properties
                .contains(&("http://ex/parentOf".to_owned(), "http://ex/childOf".to_owned()))
        );
    }

    #[test]
    fn prove_command_exports_zero_sorry_lean4() {
        let tmp = sample_ofn();
        let cli = Cli {
            command: Command::Prove {
                file: tmp.path().to_path_buf(),
                inconsistent: false,
                sub: Some("http://ex/Dog".to_owned()),
                sup: Some("http://ex/Animal".to_owned()),
                individual: None,
                class_iri: None,
                population: None,
                fibre: false,
                theorem: "dog_is_animal".to_owned(),
            },
        };
        let code = execute(cli).expect("prove");
        assert_eq!(code, ExitCode::SUCCESS);
    }
}
