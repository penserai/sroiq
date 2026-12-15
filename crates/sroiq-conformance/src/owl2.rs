//! OWL 2 conformance test harness (Phase 8).
//!
//! Directory-driven runner for OWL 2-style test cases. Each test
//! lives in its own subdirectory under `corpus/owl2-tests/<name>/`
//! with the following layout:
//!
//! - `premise.ofn` — the input ontology (OFN format).
//! - `type.txt` — one of `CONSISTENCY`, `INCONSISTENCY`,
//!   `POSITIVE_ENTAILMENT`, `NEGATIVE_ENTAILMENT`.
//! - `conclusion.ofn` — required for entailment tests; the test
//!   passes iff `premise + ¬conclusion` is inconsistent (positive)
//!   or consistent (negative). Currently the harness supports
//!   conclusion files containing one ABox-shape axiom that can be
//!   directly negated; richer conclusion shapes (e.g.
//!   `SubClassOf(C, D)`) require a probe-individual translation
//!   the runner generates automatically.
//!
//! The local corpus contains focused regression fixtures. The separate
//! `corpus/scripts/official-owl2` controller authenticates and extracts the
//! original W3C approved archive, retains every selected obligation, and runs
//! each in a process with a hard deadline. Supported serializations here include
//! Functional Syntax, OWL/XML, Turtle and RDF/XML. This adapter supports ground
//! conclusion axioms and selected universally quantified schema probes; joined
//! anonymous-individual conclusions require a different entailment reduction.
//!
//! # Test types
//!
//! - **CONSISTENCY** — premise must be consistent. No conclusion file.
//! - **INCONSISTENCY** — premise must be inconsistent. No conclusion.
//! - **POSITIVE_ENTAILMENT** — premise entails conclusion.
//!   Verified by checking that `premise ∪ {¬conclusion}` is
//!   inconsistent.
//! - **NEGATIVE_ENTAILMENT** — premise does NOT entail conclusion.
//!   Verified by checking that `premise ∪ {¬conclusion}` is
//!   consistent (the conclusion's negation is satisfiable in the
//!   premise's models).

use sroiq_syntax::{
    Axiom, Concept, FxMap, FxSet, IndividualName, Ontology, Role, SubRoleExpression,
};
use sroiq_tableau::{AlchReasoner, Consistency};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// One of the W3C OWL 2 test types we recognise.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum TestType {
    Consistency,
    Inconsistency,
    PositiveEntailment,
    NegativeEntailment,
}

impl TestType {
    fn parse(s: &str) -> Option<Self> {
        match s.trim() {
            "CONSISTENCY" => Some(Self::Consistency),
            "INCONSISTENCY" => Some(Self::Inconsistency),
            "POSITIVE_ENTAILMENT" => Some(Self::PositiveEntailment),
            "NEGATIVE_ENTAILMENT" => Some(Self::NegativeEntailment),
            _ => None,
        }
    }

    fn requires_conclusion(self) -> bool {
        matches!(self, Self::PositiveEntailment | Self::NegativeEntailment)
    }
}

impl fmt::Display for TestType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Consistency => f.write_str("CONSISTENCY"),
            Self::Inconsistency => f.write_str("INCONSISTENCY"),
            Self::PositiveEntailment => f.write_str("POSITIVE_ENTAILMENT"),
            Self::NegativeEntailment => f.write_str("NEGATIVE_ENTAILMENT"),
        }
    }
}

/// Result of running one test case.
#[derive(Debug)]
pub struct TestOutcome {
    pub name: String,
    pub test_type: TestType,
    pub passed: bool,
    pub detail: String,
}

/// Walk every test directory under `root` and run each case.
/// Returns `(passed_count, total_count)` plus a per-test outcome
/// vec for diagnostic reporting.
///
/// Each fixture's reasoning is independent so the per-directory
/// `run_one` calls run on rayon's global thread pool. Output order
/// is preserved (sorted by path) so failure diagnostics stay
/// deterministic.
pub fn run_suite(root: &Path) -> Vec<TestOutcome> {
    let entries = match fs::read_dir(root) {
        Ok(e) => e,
        Err(e) => {
            return vec![TestOutcome {
                name: format!("<read_dir {}>", root.display()),
                test_type: TestType::Consistency,
                passed: false,
                detail: format!("read_dir failed: {e}"),
            }];
        }
    };
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        match entry.and_then(|entry| Ok((entry.file_type()?, entry.path()))) {
            Ok((kind, path)) if kind.is_dir() => paths.push(path),
            Ok(_) => {}
            Err(error) => {
                return vec![TestOutcome {
                    name: format!("<read_dir {}>", root.display()),
                    test_type: TestType::Consistency,
                    passed: false,
                    detail: format!("directory entry failed: {error}"),
                }];
            }
        }
    }
    if paths.is_empty() {
        return vec![TestOutcome {
            name: format!("<empty corpus {}>", root.display()),
            test_type: TestType::Consistency,
            passed: false,
            detail: "no test directories".into(),
        }];
    }
    paths.sort();
    use rayon::prelude::*;
    paths.par_iter().map(|p| run_one(p)).collect()
}

/// Run a single test directory.
pub fn run_one(dir: &Path) -> TestOutcome {
    let name = dir
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("<?>")
        .to_string();
    let type_path = dir.join("type.txt");
    let test_type_text = match fs::read_to_string(&type_path) {
        Ok(t) => t,
        Err(e) => {
            return TestOutcome {
                name,
                test_type: TestType::Consistency,
                passed: false,
                detail: format!("missing type.txt: {e}"),
            };
        }
    };
    let Some(test_type) = TestType::parse(&test_type_text) else {
        return TestOutcome {
            name,
            test_type: TestType::Consistency,
            passed: false,
            detail: format!("unknown test type: {test_type_text:?}"),
        };
    };

    let premise = match load_premise(dir) {
        Ok(o) => o,
        Err(detail) => {
            return TestOutcome {
                name,
                test_type,
                passed: false,
                detail,
            };
        }
    };

    match test_type {
        TestType::Consistency | TestType::Inconsistency => {
            check_premise_only(name, test_type, premise)
        }
        TestType::PositiveEntailment | TestType::NegativeEntailment => {
            let conclusion = match load_conclusion(dir) {
                Ok(o) => o,
                Err(detail) => {
                    return TestOutcome {
                        name,
                        test_type,
                        passed: false,
                        detail,
                    };
                }
            };
            check_entailment(name, test_type, premise, conclusion)
        }
    }
}

/// Load `premise.{ofn,ttl,rdf,owl,xml}` in priority order. Returns
/// `Err(detail)` if no recognised premise file is present or parsing
/// fails on the first one we find.
fn load_premise(dir: &Path) -> Result<Ontology, String> {
    load_named(dir, "premise")
}

fn load_conclusion(dir: &Path) -> Result<Ontology, String> {
    load_named(dir, "conclusion")
}

fn load_named(dir: &Path, base: &str) -> Result<Ontology, String> {
    enum Format {
        Ofn,
        OwlXml,
        Turtle,
        RdfXml,
    }
    let candidates = [
        ("ofn", Format::Ofn),
        ("owx", Format::OwlXml),
        ("ttl", Format::Turtle),
        ("rdf", Format::RdfXml),
        ("owl", Format::RdfXml),
        ("xml", Format::RdfXml),
    ];
    for (ext, format) in candidates {
        let path = dir.join(format!("{base}.{ext}"));
        if !path.exists() {
            continue;
        }
        let bytes = fs::read(&path).map_err(|e| format!("read {} failed: {e}", path.display()))?;
        return match format {
            Format::Ofn => {
                let text = String::from_utf8(bytes)
                    .map_err(|e| format!("{base}.{ext} utf8 error: {e}"))?;
                sroiq_io::ofn::parse(&text).map_err(|errs| {
                    let detail = errs
                        .iter()
                        .take(3)
                        .map(|e| format!("{e:?}"))
                        .collect::<Vec<_>>()
                        .join("; ");
                    format!("{base}.ofn parse failed: {detail}")
                })
            }
            Format::OwlXml => {
                let text = String::from_utf8(bytes)
                    .map_err(|e| format!("{base}.{ext} utf8 error: {e}"))?;
                sroiq_io::xml::parse_owlxml(&text)
                    .map_err(|e| format!("{base}.{ext} parse failed: {e}"))
            }
            Format::Turtle => sroiq_io::rdf::parse_turtle(&bytes)
                .map_err(|e| format!("{base}.{ext} parse failed: {e}")),
            Format::RdfXml => sroiq_io::rdf::parse_rdfxml(&bytes)
                .map_err(|e| format!("{base}.{ext} parse failed: {e}")),
        };
    }
    Err(format!(
        "no {base}.{{ofn,owx,ttl,rdf,owl,xml}} file in {}",
        dir.display()
    ))
}

fn check_premise_only(name: String, test_type: TestType, ontology: Ontology) -> TestOutcome {
    debug_assert!(!test_type.requires_conclusion());
    let mut reasoner = match AlchReasoner::new(ontology) {
        Ok(r) => r,
        Err(e) => {
            return TestOutcome {
                name,
                test_type,
                passed: false,
                detail: format!("reasoner construction failed: {e:?}"),
            };
        }
    };
    let verdict = reasoner.check_consistency();
    let expected_consistent = matches!(test_type, TestType::Consistency);
    let passed = match verdict {
        Consistency::Consistent => expected_consistent,
        Consistency::Inconsistent => !expected_consistent,
        Consistency::Unknown => false,
    };
    TestOutcome {
        name,
        test_type,
        passed,
        detail: format!("verdict: {verdict:?}"),
    }
}

/// For entailment tests: build `premise ∪ {¬conclusion}` and check
/// consistency. Positive entailment = inconsistent, negative
/// entailment = consistent.
///
/// Only conclusion shapes that admit a direct negation are
/// supported today. The supported shapes are:
///
/// - `ClassAssertion(C, a)` → add `¬C(a)` (the negated class
///   assertion).
/// - `ObjectPropertyAssertion(R, a, b)` → add
///   `NegativeObjectPropertyAssertion(R, a, b)`.
/// - `SubClassOf(C, D)` → introduce a fresh probe individual `x`,
///   add `C(x)` and `¬D(x)` to the premise.
/// - `EquivalentClasses(C, D)` → split into pairwise SubClassOf
///   tests; the harness rejects the test if any direction fails.
///
/// Object role inclusions/chains, equivalence, symmetry and transitivity use
/// anonymous path counterexamples. Data property ranges use an existential
/// witness in the complement range. Negative data assertions use their positive
/// dual. Other shapes are counted as failures with an `unsupported` detail.
pub fn check_entailment(
    name: String,
    test_type: TestType,
    premise: Ontology,
    conclusion: Ontology,
) -> TestOutcome {
    let conclusion_axioms: Vec<Axiom> = conclusion
        .axioms()
        .flat_map(|(_, a)| entailment_obligations(a))
        .collect();
    if conclusion_axioms.is_empty() {
        // Under OWL direct semantics, annotations contribute no logical
        // axioms. Every ontology entails the resulting empty logical
        // ontology, so this is a valid positive entailment rather than an
        // unsupported adapter shape.
        let passed = test_type == TestType::PositiveEntailment;
        return TestOutcome {
            name,
            test_type,
            passed,
            detail: "empty logical conclusion is trivially entailed".into(),
        };
    }

    // RDF/XML and Turtle conclusions may contain existentially quantified
    // blank nodes.  A ground negative assertion is not a sound reduction for
    // those graphs: the blank node can map to any domain element.  Compile
    // the common tree-shaped ABox graph into one existential concept before
    // falling back to the per-axiom adapter.
    if conclusion_contains_anonymous_individual(&conclusion) {
        return check_anonymous_conclusion(name, test_type, premise, conclusion);
    }

    // Run each conclusion axiom independently. Positive entailment:
    // EVERY axiom must clash when negated. Negative entailment:
    // AT LEAST ONE axiom must NOT clash when negated (i.e., the
    // conclusion as a whole isn't entailed).
    let mut all_clashed = true;
    let mut any_consistent = false;
    let mut details: Vec<String> = Vec::new();

    for axiom in conclusion_axioms {
        let mut working = clone_with_premise_axioms(&premise);
        if !push_negated(&mut working, &axiom, &conclusion, &premise) {
            return TestOutcome {
                name,
                test_type,
                passed: false,
                detail: format!("unsupported conclusion shape: {}", axiom.kind()),
            };
        }
        let mut reasoner = match AlchReasoner::new(working) {
            Ok(r) => r,
            Err(e) => {
                return TestOutcome {
                    name,
                    test_type,
                    passed: false,
                    detail: format!("reasoner construction failed: {e:?}"),
                };
            }
        };
        match reasoner.check_consistency() {
            Consistency::Inconsistent => {
                details.push(format!("{} negated→inconsistent", axiom.kind()));
            }
            Consistency::Consistent => {
                all_clashed = false;
                any_consistent = true;
                details.push(format!("{} negated→consistent", axiom.kind()));
            }
            Consistency::Unknown => {
                all_clashed = false;
                details.push(format!("{} negated→unknown", axiom.kind()));
            }
        }
    }

    let passed = match test_type {
        TestType::PositiveEntailment => all_clashed,
        TestType::NegativeEntailment => any_consistent,
        _ => unreachable!(),
    };
    TestOutcome {
        name,
        test_type,
        passed,
        detail: details.join("; "),
    }
}

#[derive(Clone)]
struct ConclusionEdge {
    role: Role,
    from: IndividualName,
    to: IndividualName,
}

/// Check an RDF conclusion whose blank nodes denote existential variables.
/// Each connected tree component is reduced to a single concept assertion (or
/// a global inclusion when it has no named root).  Components are independent
/// existential obligations, so positive entailment requires every component
/// to clash under its negation while negative entailment needs one model.
fn check_anonymous_conclusion(
    name: String,
    test_type: TestType,
    premise: Ontology,
    conclusion: Ontology,
) -> TestOutcome {
    let mut classes: Vec<(Concept, IndividualName)> = Vec::new();
    let mut edges: Vec<ConclusionEdge> = Vec::new();
    for (_, axiom) in conclusion.axioms() {
        match axiom {
            Axiom::ClassAssertion(concept, individual) => {
                if concept_contains_anonymous_individual(concept, &conclusion) {
                    return unsupported_anonymous(
                        name,
                        test_type,
                        "anonymous nominal in class expression",
                    );
                }
                classes.push((concept.clone(), *individual));
            }
            Axiom::ObjectPropertyAssertion(role, from, to) => edges.push(ConclusionEdge {
                role: *role,
                from: *from,
                to: *to,
            }),
            Axiom::NegativeObjectPropertyAssertion(..)
            | Axiom::SameIndividual(..)
            | Axiom::DifferentIndividuals(..)
            | Axiom::DataPropertyAssertion(..)
            | Axiom::NegativeDataPropertyAssertion(..) => {
                return unsupported_anonymous(
                    name,
                    test_type,
                    "negative, identity, or data assertion",
                );
            }
            // Declarations and annotations are not represented as logical
            // axioms by the parser.  Any remaining TBox/RBox axiom mixed into
            // an existential graph would require a conjunction-level
            // negation that this adapter does not approximate.
            _ => {
                return unsupported_anonymous(name, test_type, "mixed TBox/RBox axiom");
            }
        }
    }

    let mut nodes: FxSet<IndividualName> = FxSet::default();
    for (_, individual) in &classes {
        nodes.insert(*individual);
    }
    for edge in &edges {
        nodes.insert(edge.from);
        nodes.insert(edge.to);
    }
    if nodes.is_empty() {
        return unsupported_anonymous(name, test_type, "empty existential graph");
    }

    let mut adjacency: FxMap<IndividualName, Vec<IndividualName>> = FxMap::default();
    for edge in &edges {
        adjacency.entry(edge.from).or_default().push(edge.to);
        adjacency.entry(edge.to).or_default().push(edge.from);
    }
    let mut unseen = nodes.clone();
    let mut components: Vec<FxSet<IndividualName>> = Vec::new();
    while let Some(start) = unseen.iter().next().copied() {
        unseen.shift_remove(&start);
        let mut component: FxSet<IndividualName> = [start].into_iter().collect();
        let mut stack = vec![start];
        while let Some(node) = stack.pop() {
            for next in adjacency.get(&node).into_iter().flatten() {
                if unseen.shift_remove(next) {
                    component.insert(*next);
                    stack.push(*next);
                }
            }
        }
        components.push(component);
    }

    let mut all_clashed = true;
    let mut any_consistent = false;
    let mut details: Vec<String> = Vec::new();
    for component in components {
        let named: Vec<_> = component
            .iter()
            .copied()
            .filter(|individual| !conclusion.interner().is_anonymous_individual(*individual))
            .collect();
        if named.len() > 1 {
            return unsupported_anonymous(name, test_type, "more than one named root");
        }
        let component_edges: Vec<_> = edges
            .iter()
            .filter(|edge| component.contains(&edge.from) && component.contains(&edge.to))
            .cloned()
            .collect();
        let mut indegree: FxMap<IndividualName, usize> = FxMap::default();
        for edge in &component_edges {
            *indegree.entry(edge.to).or_default() += 1;
        }
        if component_edges.iter().any(|edge| {
            conclusion.interner().is_anonymous_individual(edge.to)
                && indegree.get(&edge.to).copied().unwrap_or(0) != 1
        }) {
            return unsupported_anonymous(name, test_type, "shared anonymous target");
        }
        let root = if let Some(named_root) = named.first().copied() {
            if indegree.get(&named_root).copied().unwrap_or(0) != 0 {
                return unsupported_anonymous(name, test_type, "named root has an incoming edge");
            }
            named_root
        } else {
            let roots: Vec<_> = component
                .iter()
                .copied()
                .filter(|node| indegree.get(node).copied().unwrap_or(0) == 0)
                .collect();
            if roots.len() != 1 {
                return unsupported_anonymous(
                    name,
                    test_type,
                    "anonymous graph has no unique root",
                );
            }
            roots[0]
        };
        let component_classes: Vec<_> = classes
            .iter()
            .filter(|(_, individual)| component.contains(individual))
            .cloned()
            .collect();
        let mut visiting = FxSet::default();
        let mut visited = FxSet::default();
        let mut working = clone_with_premise_axioms(&premise);
        let pattern = match build_anonymous_pattern(
            root,
            &component,
            &component_edges,
            &component_classes,
            &conclusion,
            &premise,
            &mut working,
            &mut visiting,
            &mut visited,
        ) {
            Ok(pattern) if visited.len() == component.len() => pattern,
            Ok(_) => return unsupported_anonymous(name, test_type, "disconnected or cyclic graph"),
            Err(detail) => return unsupported_anonymous(name, test_type, detail),
        };
        let negated = Concept::not(pattern);
        if named.is_empty() {
            working.add_axiom(Axiom::SubClassOf(Concept::Top, negated));
        } else {
            let individual = port_individual(root, &conclusion, &mut working);
            working.add_axiom(Axiom::ClassAssertion(negated, individual));
        }
        let mut reasoner = match AlchReasoner::new(working) {
            Ok(reasoner) => reasoner,
            Err(error) => {
                return TestOutcome {
                    name,
                    test_type,
                    passed: false,
                    detail: format!("reasoner construction failed: {error:?}"),
                };
            }
        };
        match reasoner.check_consistency() {
            Consistency::Inconsistent => {
                details.push("anonymous graph negated→inconsistent".into())
            }
            Consistency::Consistent => {
                all_clashed = false;
                any_consistent = true;
                details.push("anonymous graph negated→consistent".into());
            }
            Consistency::Unknown => {
                all_clashed = false;
                details.push("anonymous graph negated→unknown".into());
            }
        }
    }
    TestOutcome {
        name,
        test_type,
        passed: match test_type {
            TestType::PositiveEntailment => all_clashed,
            TestType::NegativeEntailment => any_consistent,
            _ => unreachable!(),
        },
        detail: details.join("; "),
    }
}

fn unsupported_anonymous(
    name: String,
    test_type: TestType,
    detail: impl Into<String>,
) -> TestOutcome {
    TestOutcome {
        name,
        test_type,
        passed: false,
        detail: format!("unsupported anonymous conclusion graph: {}", detail.into()),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_anonymous_pattern(
    node: IndividualName,
    component: &FxSet<IndividualName>,
    edges: &[ConclusionEdge],
    classes: &[(Concept, IndividualName)],
    conclusion: &Ontology,
    premise: &Ontology,
    dst: &mut Ontology,
    visiting: &mut FxSet<IndividualName>,
    visited: &mut FxSet<IndividualName>,
) -> Result<Concept, String> {
    if !visiting.insert(node) {
        return Err("cyclic anonymous graph".into());
    }
    let mut parts = Vec::new();
    for (concept, _) in classes.iter().filter(|(_, individual)| *individual == node) {
        // `owl:Thing` assertions on RDF blank nodes carry no constraint on
        // the existential witness.  Dropping them also avoids constructing
        // the non-literal `¬Top` form in the clausifier.
        if !matches!(concept, Concept::Top) {
            parts.push(port_concept(concept, conclusion, premise, dst));
        }
    }
    for edge in edges.iter().filter(|edge| edge.from == node) {
        if !component.contains(&edge.to) {
            return Err("edge leaves graph component".into());
        }
        let child = build_anonymous_pattern(
            edge.to, component, edges, classes, conclusion, premise, dst, visiting, visited,
        )?;
        parts.push(Concept::exists(
            port_role(&edge.role, conclusion, dst),
            child,
        ));
    }
    visiting.shift_remove(&node);
    visited.insert(node);
    Ok(match parts.len() {
        0 => Concept::Top,
        1 => parts.pop().expect("one pattern part"),
        _ => Concept::and(parts),
    })
}

fn conclusion_contains_anonymous_individual(conclusion: &Ontology) -> bool {
    conclusion
        .axioms()
        .any(|(_, axiom)| axiom_contains_anonymous_individual(axiom, conclusion))
}

fn axiom_contains_anonymous_individual(axiom: &Axiom, ontology: &Ontology) -> bool {
    match axiom {
        Axiom::ClassAssertion(concept, individual) => {
            ontology.interner().is_anonymous_individual(*individual)
                || concept_contains_anonymous_individual(concept, ontology)
        }
        Axiom::ObjectPropertyAssertion(_, from, to)
        | Axiom::NegativeObjectPropertyAssertion(_, from, to) => {
            ontology.interner().is_anonymous_individual(*from)
                || ontology.interner().is_anonymous_individual(*to)
        }
        Axiom::SameIndividual(parts) | Axiom::DifferentIndividuals(parts) => parts
            .iter()
            .any(|individual| ontology.interner().is_anonymous_individual(*individual)),
        Axiom::DataPropertyAssertion(_, subject, _)
        | Axiom::NegativeDataPropertyAssertion(_, subject, _) => {
            ontology.interner().is_anonymous_individual(*subject)
        }
        _ => false,
    }
}

fn concept_contains_anonymous_individual(concept: &Concept, ontology: &Ontology) -> bool {
    match concept {
        Concept::Nominal(individual) => ontology.interner().is_anonymous_individual(*individual),
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => concept_contains_anonymous_individual(inner, ontology),
        Concept::And(parts) | Concept::Or(parts) => parts
            .iter()
            .any(|part| concept_contains_anonymous_individual(part, ontology)),
        _ => false,
    }
}

/// Expand conjunctions of logical obligations before negating them.
/// Every inclusion is required for equivalence; every pair is required
/// for n-ary disjointness. One successful direction is insufficient.
fn entailment_obligations(axiom: &Axiom) -> Vec<Axiom> {
    match axiom {
        Axiom::EquivalentClasses(parts) if parts.len() >= 2 => (0..parts.len())
            .map(|i| Axiom::SubClassOf(parts[i].clone(), parts[(i + 1) % parts.len()].clone()))
            .collect(),
        Axiom::EquivalentObjectProperties(roles) if roles.len() >= 2 => (0..roles.len())
            .map(|i| {
                Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(roles[i]),
                    roles[(i + 1) % roles.len()],
                )
            })
            .collect(),
        Axiom::DisjointClasses(parts) if parts.len() >= 2 => (0..parts.len())
            .flat_map(|i| {
                ((i + 1)..parts.len())
                    .map(move |j| Axiom::DisjointClasses(vec![parts[i].clone(), parts[j].clone()]))
            })
            .collect(),
        Axiom::SameIndividual(parts) if parts.len() >= 2 => parts[1..]
            .iter()
            .map(|&p| Axiom::SameIndividual(vec![parts[0], p]))
            .collect(),
        Axiom::DifferentIndividuals(parts) if parts.len() >= 2 => (0..parts.len())
            .flat_map(|i| {
                ((i + 1)..parts.len())
                    .map(move |j| Axiom::DifferentIndividuals(vec![parts[i], parts[j]]))
            })
            .collect(),
        _ => vec![axiom.clone()],
    }
}

/// Copy premise axioms into a fresh ontology (with shared interner
/// state). Used by the entailment path to avoid mutating the input.
fn clone_with_premise_axioms(premise: &Ontology) -> Ontology {
    let mut out = Ontology::new();
    *out.interner_mut() = premise.interner().clone();
    for (_, axiom) in premise.axioms() {
        out.add_axiom(axiom.clone());
    }
    out
}

/// Push the negation of `axiom` (sourced from `conclusion`) into
/// `working` (which holds the `premise`). Returns false if the
/// shape is unsupported.
fn push_negated(
    working: &mut Ontology,
    axiom: &Axiom,
    conclusion: &Ontology,
    premise: &Ontology,
) -> bool {
    use Axiom::*;
    match axiom {
        ClassAssertion(c, ind) => {
            // Migrate names from conclusion → working interner.
            let c_w = port_concept(c, conclusion, premise, working);
            let ind_w = port_individual(*ind, conclusion, working);
            working.add_axiom(ClassAssertion(Concept::not(c_w), ind_w));
            true
        }
        ObjectPropertyAssertion(r, a, b) => {
            let a_w = port_individual(*a, conclusion, working);
            let b_w = port_individual(*b, conclusion, working);
            let r_w = port_role(r, conclusion, working);
            working.add_axiom(NegativeObjectPropertyAssertion(r_w, a_w, b_w));
            true
        }
        SubClassOf(sub, sup) => {
            let sub_w = port_concept(sub, conclusion, premise, working);
            let sup_w = port_concept(sup, conclusion, premise, working);
            // Probe: introduce a fresh individual that has C and not D.
            let probe = working.interner_mut().intern_anonymous_individual();
            working.add_axiom(ClassAssertion(sub_w, probe));
            working.add_axiom(ClassAssertion(Concept::not(sup_w), probe));
            true
        }
        NegativeObjectPropertyAssertion(r, a, b) => {
            // Conclusion ¬R(a, b) — negate as the positive assertion
            // R(a, b). If R(a, b) is entailed by the premise we'd
            // already have a clash.
            let r_w = port_role(r, conclusion, working);
            let a_w = port_individual(*a, conclusion, working);
            let b_w = port_individual(*b, conclusion, working);
            working.add_axiom(ObjectPropertyAssertion(r_w, a_w, b_w));
            true
        }
        SubObjectPropertyOf(sub, sup) => {
            let roles: Vec<_> = match sub {
                SubRoleExpression::Role(role) => vec![*role],
                SubRoleExpression::Chain(roles) => roles.clone(),
            };
            if roles.is_empty() {
                return false;
            }
            // Negate universal role inclusion with a fresh path and a missing
            // super-role edge. Probes are anonymous: introducing named key
            // witnesses would strengthen the premise and invalidate the test.
            let probes: Vec<_> = (0..=roles.len())
                .map(|_| working.interner_mut().intern_anonymous_individual())
                .collect();
            for (index, role) in roles.iter().enumerate() {
                let role = port_role(role, conclusion, working);
                working.add_axiom(ObjectPropertyAssertion(
                    role,
                    probes[index],
                    probes[index + 1],
                ));
            }
            let sup = port_role(sup, conclusion, working);
            working.add_axiom(NegativeObjectPropertyAssertion(
                sup,
                probes[0],
                probes[roles.len()],
            ));
            true
        }
        TransitiveObjectProperty(role) => {
            let inclusion =
                SubObjectPropertyOf(SubRoleExpression::Chain(vec![*role, *role]), *role);
            push_negated(working, &inclusion, conclusion, premise)
        }
        SymmetricObjectProperty(role) => {
            let inclusion = SubObjectPropertyOf(SubRoleExpression::Role(*role), role.invert());
            push_negated(working, &inclusion, conclusion, premise)
        }
        DataPropertyRange(property, range) => {
            // A range fails iff some subject has a value outside it. The
            // existential uses the full data domain, not a sampled literal.
            let property = port_data_property(*property, conclusion, working);
            let probe = working.interner_mut().intern_anonymous_individual();
            working.add_axiom(ClassAssertion(
                Concept::DataSomeValuesFrom(
                    property,
                    sroiq_syntax::datatype::DataRange::complement(range.clone()),
                ),
                probe,
            ));
            true
        }
        NegativeDataPropertyAssertion(property, subject, value) => {
            let property = port_data_property(*property, conclusion, working);
            let subject = port_individual(*subject, conclusion, working);
            working.add_axiom(DataPropertyAssertion(property, subject, value.clone()));
            true
        }
        DataPropertyAssertion(p, a, v) => {
            // Conclusion P(a, v) — negate as ¬P(a, v).
            let p_w = port_data_property(*p, conclusion, working);
            let a_w = port_individual(*a, conclusion, working);
            working.add_axiom(NegativeDataPropertyAssertion(p_w, a_w, v.clone()));
            true
        }
        DisjointClasses(parts) if parts.len() == 2 => {
            // Conclusion DisjointClasses(A, B) — negate by asserting
            // a probe with both A and B; if disjointness holds the
            // probe clashes.
            let a = port_concept(&parts[0], conclusion, premise, working);
            let b = port_concept(&parts[1], conclusion, premise, working);
            let probe = working.interner_mut().intern_anonymous_individual();
            working.add_axiom(ClassAssertion(a, probe));
            working.add_axiom(ClassAssertion(b, probe));
            true
        }
        ObjectPropertyDomain(r, c) => {
            // Conclusion Domain(R, C): means `∃R.⊤ ⊑ C`. Probe:
            // introduce a fresh `x` with `R(x, _)` and `¬C(x)`. If
            // the domain entailment holds, this clashes.
            let r_w = port_role(r, conclusion, working);
            let c_w = port_concept(c, conclusion, premise, working);
            let probe = working.interner_mut().intern_anonymous_individual();
            let target = working.interner_mut().intern_anonymous_individual();
            working.add_axiom(ObjectPropertyAssertion(r_w, probe, target));
            working.add_axiom(ClassAssertion(Concept::not(c_w), probe));
            true
        }
        ObjectPropertyRange(r, c) => {
            // Conclusion Range(R, C): means `⊤ ⊑ ∀R.C`. Probe:
            // introduce `R(_, x)` and `¬C(x)`. If the range
            // entailment holds, this clashes.
            let r_w = port_role(r, conclusion, working);
            let c_w = port_concept(c, conclusion, premise, working);
            let source = working.interner_mut().intern_anonymous_individual();
            let probe = working.interner_mut().intern_anonymous_individual();
            working.add_axiom(ObjectPropertyAssertion(r_w, source, probe));
            working.add_axiom(ClassAssertion(Concept::not(c_w), probe));
            true
        }
        SameIndividual(parts) if parts.len() == 2 => {
            // Conclusion `a = b` — negate by `DifferentIndividuals(a, b)`.
            let a = port_individual(parts[0], conclusion, working);
            let b = port_individual(parts[1], conclusion, working);
            working.add_axiom(DifferentIndividuals(vec![a, b]));
            true
        }
        DifferentIndividuals(parts) if parts.len() == 2 => {
            let a = port_individual(parts[0], conclusion, working);
            let b = port_individual(parts[1], conclusion, working);
            working.add_axiom(SameIndividual(vec![a, b]));
            true
        }
        _ => false,
    }
}

fn port_data_property(
    p: sroiq_syntax::DataPropertyName,
    src: &Ontology,
    dst: &mut Ontology,
) -> sroiq_syntax::DataPropertyName {
    let name = src.interner().resolve_data_property(p).unwrap_or("<?>");
    dst.interner_mut().intern_data_property(name)
}

fn port_individual(
    ind: sroiq_syntax::IndividualName,
    src: &Ontology,
    dst: &mut Ontology,
) -> sroiq_syntax::IndividualName {
    let name = src.interner().resolve_individual(ind).unwrap_or("<?>");
    dst.interner_mut().intern_individual(name)
}

fn port_role(role: &sroiq_syntax::Role, src: &Ontology, dst: &mut Ontology) -> sroiq_syntax::Role {
    use sroiq_syntax::Role;
    match role {
        Role::Atomic(rn) => {
            let name = src.interner().resolve_role(*rn).unwrap_or("<?>");
            Role::Atomic(dst.interner_mut().intern_role(name))
        }
        Role::Inverse(rn) => {
            let name = src.interner().resolve_role(*rn).unwrap_or("<?>");
            Role::Inverse(dst.interner_mut().intern_role(name))
        }
        Role::Top => Role::Top,
    }
}

fn port_concept(
    c: &Concept,
    conclusion: &Ontology,
    _premise: &Ontology,
    dst: &mut Ontology,
) -> Concept {
    match c {
        Concept::Top => Concept::Top,
        Concept::Bottom => Concept::Bottom,
        Concept::Named(cn) => {
            let name = conclusion.interner().resolve_concept(*cn).unwrap_or("<?>");
            Concept::Named(dst.interner_mut().intern_concept(name))
        }
        Concept::Nominal(ind) => Concept::Nominal(port_individual(*ind, conclusion, dst)),
        Concept::Not(inner) => {
            Concept::Not(Box::new(port_concept(inner, conclusion, _premise, dst)))
        }
        Concept::And(parts) => Concept::And(
            parts
                .iter()
                .map(|p| port_concept(p, conclusion, _premise, dst))
                .collect(),
        ),
        Concept::Or(parts) => Concept::Or(
            parts
                .iter()
                .map(|p| port_concept(p, conclusion, _premise, dst))
                .collect(),
        ),
        Concept::Exists(r, inner) => Concept::Exists(
            port_role(r, conclusion, dst),
            Box::new(port_concept(inner, conclusion, _premise, dst)),
        ),
        Concept::Forall(r, inner) => Concept::Forall(
            port_role(r, conclusion, dst),
            Box::new(port_concept(inner, conclusion, _premise, dst)),
        ),
        Concept::AtLeast(n, r, inner) => Concept::AtLeast(
            *n,
            port_role(r, conclusion, dst),
            Box::new(port_concept(inner, conclusion, _premise, dst)),
        ),
        Concept::AtMost(n, r, inner) => Concept::AtMost(
            *n,
            port_role(r, conclusion, dst),
            Box::new(port_concept(inner, conclusion, _premise, dst)),
        ),
        Concept::HasSelf(r) => Concept::HasSelf(port_role(r, conclusion, dst)),
        Concept::DataSomeValuesFrom(p, dr) => {
            Concept::DataSomeValuesFrom(port_data_property(*p, conclusion, dst), dr.clone())
        }
        Concept::DataAllValuesFrom(p, dr) => {
            Concept::DataAllValuesFrom(port_data_property(*p, conclusion, dst), dr.clone())
        }
        Concept::DataHasValue(p, value) => {
            Concept::DataHasValue(port_data_property(*p, conclusion, dst), value.clone())
        }
        Concept::DataMinCardinality(k, p, dr) => {
            Concept::DataMinCardinality(*k, port_data_property(*p, conclusion, dst), dr.clone())
        }
        Concept::DataMaxCardinality(k, p, dr) => {
            Concept::DataMaxCardinality(*k, port_data_property(*p, conclusion, dst), dr.clone())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_io::ofn;

    #[test]
    fn equivalence_requires_reverse_inclusion() {
        let premise = ofn::parse("Prefix(:=<urn:test:>) Ontology(SubClassOf(:A :B))").unwrap();
        let conclusion =
            ofn::parse("Prefix(:=<urn:test:>) Ontology(EquivalentClasses(:A :B))").unwrap();
        let result = check_entailment(
            "one-way".into(),
            TestType::PositiveEntailment,
            premise,
            conclusion,
        );
        assert!(!result.passed, "one inclusion must not prove equivalence");
    }

    #[test]
    fn nary_disjointness_requires_every_pair() {
        let premise = ofn::parse(
            "Prefix(:=<urn:test:>) Ontology(DisjointClasses(:A :B) DisjointClasses(:A :C))",
        )
        .unwrap();
        let conclusion =
            ofn::parse("Prefix(:=<urn:test:>) Ontology(DisjointClasses(:A :B :C))").unwrap();
        let result = check_entailment(
            "missing-pair".into(),
            TestType::NegativeEntailment,
            premise,
            conclusion,
        );
        assert!(result.passed, "B and C are not known to be disjoint");
    }

    #[test]
    fn data_concepts_survive_interner_migration() {
        let premise =
            ofn::parse("Prefix(:=<urn:test:>) Ontology(Declaration(DataProperty(:other)))")
                .unwrap();
        let conclusion = ofn::parse("Prefix(:=<urn:test:>) Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(ClassAssertion(DataHasValue(:p \"7\"^^xsd:integer) :a))").unwrap();
        let result = check_entailment(
            "data-not-top".into(),
            TestType::NegativeEntailment,
            premise,
            conclusion,
        );
        assert!(
            result.passed,
            "an unasserted data value must not become Top during migration"
        );
    }

    #[test]
    fn empty_logical_conclusion_is_trivially_entailed() {
        let premise = Ontology::new();
        let conclusion = Ontology::new();
        assert!(
            check_entailment(
                "empty-positive".into(),
                TestType::PositiveEntailment,
                premise.clone(),
                conclusion.clone(),
            )
            .passed
        );
        assert!(
            !check_entailment(
                "empty-negative".into(),
                TestType::NegativeEntailment,
                premise,
                conclusion,
            )
            .passed
        );
    }

    #[test]
    fn anonymous_object_target_is_an_existential_witness() {
        let premise = ofn::parse(
            "Prefix(:=<urn:test:>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(ClassAssertion(ObjectSomeValuesFrom(:p owl:Thing) :a))",
        )
        .unwrap();
        let mut conclusion = Ontology::new();
        let role = conclusion.interner_mut().intern_role("urn:test:p");
        let subject = conclusion.interner_mut().intern_individual("urn:test:a");
        let witness = conclusion.interner_mut().intern_anonymous_individual();
        conclusion.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(role),
            subject,
            witness,
        ));
        let result = check_entailment(
            "anonymous-edge".into(),
            TestType::PositiveEntailment,
            premise,
            conclusion,
        );
        assert!(
            result.passed,
            "an existential restriction entails a blank-node edge: {result:?}"
        );
    }

    #[test]
    fn anonymous_chain_is_compiled_as_nested_existentials() {
        let premise = ofn::parse(
            "Prefix(:=<urn:test:>) Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(SubClassOf(:Person ObjectSomeValuesFrom(:parent :Person)) ClassAssertion(:Person :fred))",
        )
        .unwrap();
        let mut conclusion = Ontology::new();
        let role = conclusion.interner_mut().intern_role("urn:test:parent");
        let subject = conclusion.interner_mut().intern_individual("urn:test:fred");
        let first = conclusion.interner_mut().intern_anonymous_individual();
        let second = conclusion.interner_mut().intern_anonymous_individual();
        conclusion.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(role),
            subject,
            first,
        ));
        conclusion.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(role),
            first,
            second,
        ));
        let result = check_entailment(
            "anonymous-chain".into(),
            TestType::PositiveEntailment,
            premise,
            conclusion,
        );
        assert!(
            result.passed,
            "nested existential entailment failed: {result:?}"
        );
    }

    #[test]
    fn anonymous_graph_negative_entailment_remains_consistent() {
        let premise = Ontology::new();
        let mut conclusion = Ontology::new();
        let role = conclusion.interner_mut().intern_role("urn:test:p");
        let subject = conclusion.interner_mut().intern_individual("urn:test:a");
        let witness = conclusion.interner_mut().intern_anonymous_individual();
        conclusion.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(role),
            subject,
            witness,
        ));
        let result = check_entailment(
            "anonymous-negative".into(),
            TestType::NegativeEntailment,
            premise,
            conclusion,
        );
        assert!(
            result.passed,
            "absence of an existential edge must be a negative entailment: {result:?}"
        );
    }

    fn corpus_path() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/owl2-tests")
    }

    #[test]
    fn invalid_dl_role_combinations_are_rejected() {
        let root = corpus_path().parent().unwrap().join("invalid-dl");
        let mut checked = 0;
        for entry in std::fs::read_dir(root).unwrap() {
            let premise = entry.unwrap().path().join("premise.ofn");
            if !premise.is_file() {
                continue;
            }
            let ontology = ofn::parse(&std::fs::read_to_string(&premise).unwrap()).unwrap();
            assert!(
                matches!(
                    AlchReasoner::new(ontology),
                    Err(sroiq_tableau::ReasonerError::NonSimpleRoles(_))
                ),
                "{}",
                premise.display()
            );
            checked += 1;
        }
        assert_eq!(checked, 4);
    }

    #[test]
    fn run_owl2_test_suite_all_pass() {
        let root = corpus_path();
        let outcomes = run_suite(&root);
        assert!(
            !outcomes.is_empty(),
            "corpus/owl2-tests must contain at least one test directory"
        );
        let failed: Vec<&TestOutcome> = outcomes.iter().filter(|o| !o.passed).collect();
        if !failed.is_empty() {
            for f in &failed {
                eprintln!("[owl2] {} ({}): FAIL — {}", f.name, f.test_type, f.detail);
            }
        }
        assert!(
            failed.is_empty(),
            "{}/{} owl2 conformance tests failed",
            failed.len(),
            outcomes.len()
        );
    }
}
