//! Pure-Apache-2.0 CPython (`PyO3` ABI3) bindings for the **SROIQ** OWL 2 DL reasoner.
//!
//! Releases the Python GIL (`py.detach`) during OWL 2 DL compilation, classification,
//! realization, consistency checking, SPARQL 1.1 evaluation, minimal justification
//! extraction, and Lean 4 proof certificate export.

use pyo3::exceptions::{PyRuntimeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList};
use sroiq_syntax::{Concept, ConceptName, Ontology};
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
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::Arc;

fn consistency_str(c: Consistency) -> &'static str {
    match c {
        Consistency::Consistent => "consistent",
        Consistency::Inconsistent => "inconsistent",
        Consistency::Unknown => "unknown",
    }
}

/// Result of classifying an OWL 2 DL ontology with [`Reasoner::classify`].
#[pyclass(name = "ClassificationResult", frozen)]
#[derive(Clone, Debug)]
pub struct PyClassificationResult {
    #[pyo3(get)]
    consistent: bool,
    #[pyo3(get)]
    consistency: String,
    #[pyo3(get)]
    classes: Vec<String>,
    #[pyo3(get)]
    direct_subsumptions: Vec<(String, String)>,
    #[pyo3(get)]
    equivalence_classes: Vec<Vec<String>>,
    #[pyo3(get)]
    unsatisfiable: Vec<String>,
    direct_supers_map: BTreeMap<String, Vec<String>>,
    direct_subs_map: BTreeMap<String, Vec<String>>,
    equivalents_map: BTreeMap<String, Vec<String>>,
    unsat_set: BTreeSet<String>,
}

impl PyClassificationResult {
    fn from_session(session: &ReasonerSession) -> Result<Self, String> {
        let cons = session.check_consistency();
        let hierarchy = session.classify().map_err(|e| format!("{e:?}"))?;
        let interner = session.compiled().source_ontology.interner();

        let mut classes: Vec<String> = (0..interner.concept_count())
            .map(|i| ConceptName::from_raw(i as u32))
            .filter(|&c| interner.is_public_concept(c))
            .filter_map(|c| interner.resolve_concept(c).map(str::to_owned))
            .collect();
        classes.sort();

        let mut direct_subsumptions: Vec<(String, String)> = Vec::new();
        let mut supers_set: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut subs_set: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (sub, sup) in &hierarchy.direct_subsumptions {
            if let (Some(sub_iri), Some(sup_iri)) = (
                interner.resolve_concept(*sub),
                interner.resolve_concept(*sup),
            ) {
                direct_subsumptions.push((sub_iri.to_owned(), sup_iri.to_owned()));
                supers_set
                    .entry(sub_iri.to_owned())
                    .or_default()
                    .insert(sup_iri.to_owned());
                subs_set
                    .entry(sup_iri.to_owned())
                    .or_default()
                    .insert(sub_iri.to_owned());
            }
        }
        direct_subsumptions.sort();

        let mut equivalence_classes: Vec<Vec<String>> = Vec::new();
        let mut equivalents_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for cls in &hierarchy.equivalence_classes {
            let mut iris: Vec<String> = cls
                .iter()
                .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
                .collect();
            iris.sort();
            iris.dedup();
            if iris.len() > 1 {
                for iri in &iris {
                    equivalents_map.insert(iri.clone(), iris.clone());
                }
                equivalence_classes.push(iris);
            }
        }
        equivalence_classes.sort();

        let mut unsatisfiable: Vec<String> = hierarchy
            .unsatisfiable
            .iter()
            .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
            .collect();
        unsatisfiable.sort();
        let unsat_set: BTreeSet<String> = unsatisfiable.iter().cloned().collect();

        let direct_supers_map = supers_set
            .into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect();
        let direct_subs_map = subs_set
            .into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect();

        Ok(Self {
            consistent: cons == Consistency::Consistent,
            consistency: consistency_str(cons).to_owned(),
            classes,
            direct_subsumptions,
            equivalence_classes,
            unsatisfiable,
            direct_supers_map,
            direct_subs_map,
            equivalents_map,
            unsat_set,
        })
    }

    fn reachable(&self, start: &str, edges: &BTreeMap<String, Vec<String>>) -> BTreeSet<String> {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        if let Some(eqs) = self.equivalents_map.get(start) {
            for e in eqs {
                if e != start && visited.insert(e.clone()) {
                    queue.push_back(e.clone());
                }
            }
        }
        if let Some(nexts) = edges.get(start) {
            for n in nexts {
                if n != start && visited.insert(n.clone()) {
                    queue.push_back(n.clone());
                }
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(eqs) = self.equivalents_map.get(&cur) {
                for e in eqs {
                    if e != start && visited.insert(e.clone()) {
                        queue.push_back(e.clone());
                    }
                }
            }
            if let Some(nexts) = edges.get(&cur) {
                for n in nexts {
                    if n != start && visited.insert(n.clone()) {
                        queue.push_back(n.clone());
                    }
                }
            }
        }
        visited
    }
}

#[pymethods]
impl PyClassificationResult {
    /// Return direct (most-specific) named superclasses of `class_iri`.
    fn direct_supers(&self, class_iri: &str) -> Vec<String> {
        self.direct_supers_map
            .get(class_iri)
            .cloned()
            .unwrap_or_default()
    }

    /// Return all transitive named superclasses of `class_iri` (including equivalents).
    fn superclasses(&self, class_iri: &str) -> Vec<String> {
        if self.unsat_set.contains(class_iri) {
            return self
                .classes
                .iter()
                .filter(|c| c.as_str() != class_iri)
                .cloned()
                .collect();
        }
        self.reachable(class_iri, &self.direct_supers_map)
            .into_iter()
            .collect()
    }

    /// Return all transitive named subclasses of `class_iri` (including equivalents and unsatisfiable classes).
    fn subclasses(&self, class_iri: &str) -> Vec<String> {
        let mut out = self.reachable(class_iri, &self.direct_subs_map);
        for u in &self.unsat_set {
            if u != class_iri {
                out.insert(u.clone());
            }
        }
        out.into_iter().collect()
    }

    /// Check whether `sub_iri ⊑ sup_iri` holds in the classified hierarchy.
    fn is_subclass(&self, sub_iri: &str, sup_iri: &str) -> bool {
        if sub_iri == sup_iri || self.unsat_set.contains(sub_iri) {
            return true;
        }
        self.reachable(sub_iri, &self.direct_supers_map)
            .contains(sup_iri)
    }

    fn __repr__(&self) -> String {
        format!(
            "ClassificationResult(consistency={:?}, classes={}, direct_subsumptions={}, unsatisfiable={})",
            self.consistency,
            self.classes.len(),
            self.direct_subsumptions.len(),
            self.unsatisfiable.len()
        )
    }
}

/// Result of realizing an OWL 2 DL ontology with [`Reasoner::realize`].
#[pyclass(name = "RealizationResult", frozen)]
#[derive(Clone, Debug)]
pub struct PyRealizationResult {
    #[pyo3(get)]
    consistent: bool,
    #[pyo3(get)]
    assertions: Vec<(String, String)>,
    types_by_ind: BTreeMap<String, Vec<String>>,
    inds_by_class: BTreeMap<String, Vec<String>>,
}

impl PyRealizationResult {
    fn from_session(session: &ReasonerSession) -> Result<Self, String> {
        let cons = session.check_consistency();
        let realization = session.realize().map_err(|e| format!("{e:?}"))?;
        let interner = session.compiled().source_ontology.interner();

        let mut assertions: Vec<(String, String)> = Vec::new();
        let mut by_ind: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut by_cls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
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
                by_cls
                    .entry(c_iri.to_owned())
                    .or_default()
                    .insert(i_iri.to_owned());
            }
        }
        assertions.sort();

        Ok(Self {
            consistent: cons == Consistency::Consistent,
            assertions,
            types_by_ind: by_ind
                .into_iter()
                .map(|(k, v)| (k, v.into_iter().collect()))
                .collect(),
            inds_by_class: by_cls
                .into_iter()
                .map(|(k, v)| (k, v.into_iter().collect()))
                .collect(),
        })
    }
}

#[pymethods]
impl PyRealizationResult {
    /// Return the direct (most-specific) named classes realized for `individual_iri`.
    fn types(&self, individual_iri: &str) -> Vec<String> {
        self.types_by_ind
            .get(individual_iri)
            .cloned()
            .unwrap_or_default()
    }

    /// Return the named individuals whose direct realized types include `class_iri`.
    fn direct_instances(&self, class_iri: &str) -> Vec<String> {
        self.inds_by_class
            .get(class_iri)
            .cloned()
            .unwrap_or_default()
    }

    fn __repr__(&self) -> String {
        format!(
            "RealizationResult(consistent={}, assertions={})",
            self.consistent,
            self.assertions.len()
        )
    }
}

enum PySparqlOutput {
    Boolean(bool),
    Solutions(Vec<Vec<(String, String)>>),
}

fn eval_sparql(session: &ReasonerSession, sparql: &str) -> Result<PySparqlOutput, String> {
    let raw = session.query_sparql(sparql).map_err(|e| format!("{e:?}"))?;
    let interner = session.compiled().source_ontology.interner();
    match raw {
        SparqlResult::Boolean(b) => Ok(PySparqlOutput::Boolean(b)),
        SparqlResult::Solutions { vars, rows } => {
            let mut out = Vec::with_capacity(rows.len());
            for row in rows {
                let mut pairs = Vec::with_capacity(vars.len());
                for (qv, name) in &vars {
                    if let Some(val) = row.get(qv) {
                        let s = match val {
                            QueryValue::Individual(ind) => interner
                                .resolve_individual(*ind)
                                .unwrap_or("")
                                .to_owned(),
                            QueryValue::Literal(lit) => lit.lexical.clone(),
                        };
                        pairs.push((name.clone(), s));
                    }
                }
                out.push(pairs);
            }
            Ok(PySparqlOutput::Solutions(out))
        }
    }
}

fn sparql_output_to_py(py: Python<'_>, output: PySparqlOutput) -> PyResult<Py<PyAny>> {
    match output {
        PySparqlOutput::Boolean(b) => Ok(b.into_pyobject(py)?.to_owned().into_any().unbind()),
        PySparqlOutput::Solutions(rows) => {
            let py_rows = PyList::empty(py);
            for row in rows {
                let d = PyDict::new(py);
                for (k, v) in row {
                    d.set_item(k, v)?;
                }
                py_rows.append(d)?;
            }
            Ok(py_rows.into_any().unbind())
        }
    }
}

/// Reusable in-process **SROIQ** OWL 2 DL reasoner session.
///
/// Supports streaming load from disk (`.ofn`, `.owx`, `.owl`, `.rdf`, `.ttl`) or
/// in-memory parsing, classification, realization, SPARQL 1.1 querying, minimal
/// justifications, and zero-`sorry` Lean 4 proof certificate export.
#[pyclass(name = "Reasoner")]
pub struct PyReasoner {
    session: Arc<ReasonerSession>,
}

impl PyReasoner {
    fn from_ontology_inner(ontology: Ontology) -> Result<Self, String> {
        let session = ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
        Ok(Self {
            session: Arc::new(session),
        })
    }

    fn source_ontology(&self) -> &Ontology {
        &self.session.compiled().source_ontology
    }
}

#[pymethods]
impl PyReasoner {
    /// Stream-load an OWL 2 ontology from disk (`.ofn`, `.owx`, `.owl`, `.rdf`, `.ttl`).
    #[staticmethod]
    fn from_file(py: Python<'_>, path: &str) -> PyResult<Self> {
        let p = path.to_owned();
        py.detach(move || {
            let ont = sroiq_io::load_path_streaming(Path::new(&p))?;
            Self::from_ontology_inner(ont)
        })
        .map_err(PyRuntimeError::new_err)
    }

    /// Parse an OWL 2 Functional Syntax (OFN) ontology from a string.
    #[staticmethod]
    fn from_ofn(py: Python<'_>, text: &str) -> PyResult<Self> {
        let owned = text.to_owned();
        py.detach(move || {
            let ont = sroiq_io::ofn::parse(&owned)
                .map_err(|errs| errs.into_iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; "))?;
            Self::from_ontology_inner(ont)
        })
        .map_err(PyValueError::new_err)
    }

    /// Parse an OWL/XML ontology from a string.
    #[staticmethod]
    fn from_owlxml(py: Python<'_>, text: &str) -> PyResult<Self> {
        let owned = text.to_owned();
        py.detach(move || {
            let ont = sroiq_io::parse_owlxml(&owned).map_err(|e| e.to_string())?;
            Self::from_ontology_inner(ont)
        })
        .map_err(PyValueError::new_err)
    }

    /// Parse a Turtle (`.ttl`) ontology from a string.
    #[staticmethod]
    fn from_turtle(py: Python<'_>, text: &str) -> PyResult<Self> {
        let owned = text.to_owned();
        py.detach(move || {
            let ont =
                sroiq_io::rdf::parse_turtle(owned.as_bytes()).map_err(|e| format!("{e:?}"))?;
            Self::from_ontology_inner(ont)
        })
        .map_err(PyValueError::new_err)
    }

    /// Parse an RDF/XML (`.owl`/`.rdf`) ontology from a string.
    #[staticmethod]
    fn from_rdfxml(py: Python<'_>, text: &str) -> PyResult<Self> {
        let owned = text.to_owned();
        py.detach(move || {
            let ont =
                sroiq_io::rdf::parse_rdfxml(owned.as_bytes()).map_err(|e| format!("{e:?}"))?;
            Self::from_ontology_inner(ont)
        })
        .map_err(PyValueError::new_err)
    }

    /// Return `"consistent"`, `"inconsistent"`, or `"unknown"`.
    fn consistency(&self, py: Python<'_>) -> &'static str {
        let s = Arc::clone(&self.session);
        py.detach(move || consistency_str(s.check_consistency()))
    }

    /// Return `True` if the ontology is consistent, `False` if inconsistent, or raise on unknown.
    fn is_consistent(&self, py: Python<'_>) -> PyResult<bool> {
        let s = Arc::clone(&self.session);
        match py.detach(move || s.check_consistency()) {
            Consistency::Consistent => Ok(true),
            Consistency::Inconsistent => Ok(false),
            Consistency::Unknown => Err(PyRuntimeError::new_err(
                "reasoner returned Unknown consistency verdict",
            )),
        }
    }

    /// Classify the ontology and return a [`ClassificationResult`].
    fn classify(&self, py: Python<'_>) -> PyResult<PyClassificationResult> {
        let s = Arc::clone(&self.session);
        py.detach(move || PyClassificationResult::from_session(&s))
            .map_err(PyRuntimeError::new_err)
    }

    /// Realize all named individuals to their most-specific named classes.
    fn realize(&self, py: Python<'_>) -> PyResult<PyRealizationResult> {
        let s = Arc::clone(&self.session);
        py.detach(move || PyRealizationResult::from_session(&s))
            .map_err(PyRuntimeError::new_err)
    }

    /// Check whether `sub_iri ⊑ sup_iri` is entailed.
    fn is_subclass(&self, py: Python<'_>, sub_iri: &str, sup_iri: &str) -> PyResult<bool> {
        let s = Arc::clone(&self.session);
        let sub_s = sub_iri.to_owned();
        let sup_s = sup_iri.to_owned();
        py.detach(move || {
            let interner = s.compiled().source_ontology.interner();
            let sub = interner
                .get_concept(&sub_s)
                .ok_or_else(|| format!("unknown class IRI: {sub_s}"))?;
            let sup = interner
                .get_concept(&sup_s)
                .ok_or_else(|| format!("unknown class IRI: {sup_s}"))?;
            s.is_named_subsumed_by(sub, sup)
                .map_err(|e| format!("{e:?}"))?
                .try_holds()
                .map_err(|e| format!("{e:?}"))
        })
        .map_err(PyValueError::new_err)
    }

    /// Return all inferred named instances of `class_iri` (or only direct instances if `direct=True`).
    #[pyo3(signature = (class_iri, direct = false))]
    fn instances(&self, py: Python<'_>, class_iri: &str, direct: bool) -> PyResult<Vec<String>> {
        let s = Arc::clone(&self.session);
        let cls_s = class_iri.to_owned();
        py.detach(move || {
            let interner = s.compiled().source_ontology.interner();
            let cls = interner
                .get_concept(&cls_s)
                .ok_or_else(|| format!("unknown class IRI: {cls_s}"))?;
            let mut out: Vec<String> = if direct {
                let real = s.realize().map_err(|e| format!("{e:?}"))?;
                real.assertions
                    .iter()
                    .filter(|(c, _)| *c == cls)
                    .filter_map(|(_, ind)| interner.resolve_individual(*ind).map(str::to_owned))
                    .collect()
            } else {
                s.instances_of(&Concept::Named(cls))
                    .map_err(|e| format!("{e:?}"))?
                    .into_iter()
                    .filter_map(|ind| interner.resolve_individual(ind).map(str::to_owned))
                    .collect()
            };
            out.sort();
            out.dedup();
            Ok::<_, String>(out)
        })
        .map_err(PyRuntimeError::new_err)
    }

    /// Evaluate a SPARQL 1.1 SELECT or ASK query under full OWL 2 DL entailment.
    fn query(&self, py: Python<'_>, sparql: &str) -> PyResult<Py<PyAny>> {
        let s = Arc::clone(&self.session);
        let q = sparql.to_owned();
        let output = py
            .detach(move || eval_sparql(&s, &q))
            .map_err(PyValueError::new_err)?;
        sparql_output_to_py(py, output)
    }

    /// Compute one (or all, when `find_all=True`) minimal justification(s) for inconsistency.
    #[pyo3(signature = (find_all = false))]
    fn justify_inconsistency(&self, py: Python<'_>, find_all: bool) -> PyResult<Vec<Vec<String>>> {
        let ont = self.source_ontology().clone();
        py.detach(move || {
            let sets = if find_all {
                find_all_minimal_justifications(&ont, &EntailmentQuery::Inconsistency, 16)
                    .map_err(|e| format!("{e:?}"))?
            } else {
                find_one_minimal_justification(&ont, &EntailmentQuery::Inconsistency)
                    .map_err(|e| format!("{e:?}"))?
                    .into_iter()
                    .collect()
            };
            Ok::<_, String>(
                sets.iter()
                    .map(|j| {
                        render_justification(&ont, j)
                            .lines()
                            .map(str::to_owned)
                            .filter(|l| !l.trim().is_empty())
                            .collect()
                    })
                    .collect(),
            )
        })
        .map_err(PyRuntimeError::new_err)
    }

    /// Compute minimal justification(s) for the named subsumption `sub_iri ⊑ sup_iri`.
    #[pyo3(signature = (sub_iri, sup_iri, find_all = false))]
    fn justify_subsumption(
        &self,
        py: Python<'_>,
        sub_iri: &str,
        sup_iri: &str,
        find_all: bool,
    ) -> PyResult<Vec<Vec<String>>> {
        let ont = self.source_ontology().clone();
        let sub_s = sub_iri.to_owned();
        let sup_s = sup_iri.to_owned();
        py.detach(move || {
            let sub = ont
                .interner()
                .get_concept(&sub_s)
                .ok_or_else(|| format!("unknown class IRI: {sub_s}"))?;
            let sup = ont
                .interner()
                .get_concept(&sup_s)
                .ok_or_else(|| format!("unknown class IRI: {sup_s}"))?;
            let q = EntailmentQuery::NamedSubsumption { sub, sup };
            let sets = if find_all {
                find_all_minimal_justifications(&ont, &q, 16).map_err(|e| format!("{e:?}"))?
            } else {
                find_one_minimal_justification(&ont, &q)
                    .map_err(|e| format!("{e:?}"))?
                    .into_iter()
                    .collect()
            };
            Ok::<_, String>(
                sets.iter()
                    .map(|j| {
                        render_justification(&ont, j)
                            .lines()
                            .map(str::to_owned)
                            .filter(|l| !l.trim().is_empty())
                            .collect()
                    })
                    .collect(),
            )
        })
        .map_err(PyRuntimeError::new_err)
    }

    /// Export a zero-`sorry`, zero-custom-`axiom` Lean 4 inconsistency certificate (`: False`).
    #[pyo3(signature = (theorem_name = "sroiq_inconsistent"))]
    fn export_lean4_inconsistency(&self, py: Python<'_>, theorem_name: &str) -> Option<String> {
        let s = Arc::clone(&self.session);
        let name = theorem_name.to_owned();
        py.detach(move || {
            export_verified_inconsistency_lean4(&s.compiled().source_ontology, None, &name)
        })
    }

    /// Export a zero-`sorry`, zero-custom-`axiom` Lean 4 proof of `sub_iri ⊑ sup_iri`.
    #[pyo3(signature = (sub_iri, sup_iri, theorem_name = "sroiq_subsumption"))]
    fn export_lean4_subsumption(
        &self,
        py: Python<'_>,
        sub_iri: &str,
        sup_iri: &str,
        theorem_name: &str,
    ) -> Option<String> {
        let s = Arc::clone(&self.session);
        let sub_s = sub_iri.to_owned();
        let sup_s = sup_iri.to_owned();
        let name = theorem_name.to_owned();
        py.detach(move || {
            let ont = &s.compiled().source_ontology;
            let sub = ont.interner().get_concept(&sub_s)?;
            let sup = ont.interner().get_concept(&sup_s)?;
            export_constructive_subsumption_lean4(ont, sub, sup, &name).or_else(|| {
                export_verified_subsumption_lean4(
                    ont,
                    &Concept::Named(sub),
                    &Concept::Named(sup),
                    None,
                    &name,
                )
            })
        })
    }

    /// Export a zero-`sorry`, zero-custom-`axiom` Lean 4 proof of `class_iri(individual_iri)`.
    #[pyo3(signature = (individual_iri, class_iri, theorem_name = "sroiq_assertion"))]
    fn export_lean4_class_assertion(
        &self,
        py: Python<'_>,
        individual_iri: &str,
        class_iri: &str,
        theorem_name: &str,
    ) -> Option<String> {
        let s = Arc::clone(&self.session);
        let ind_s = individual_iri.to_owned();
        let cls_s = class_iri.to_owned();
        let name = theorem_name.to_owned();
        py.detach(move || {
            let ont = &s.compiled().source_ontology;
            let ind = ont.interner().get_individual(&ind_s)?;
            let cls = ont.interner().get_concept(&cls_s)?;
            export_verified_class_assertion_lean4(ont, ind, &Concept::Named(cls), None, &name)
        })
    }

    /// Export a standalone Lean 4 finite-population cancellation proof for `class_iri`.
    #[pyo3(signature = (class_iri, theorem_name = "sroiq_pop_empty"))]
    fn export_lean4_population_cancellation(
        &self,
        py: Python<'_>,
        class_iri: &str,
        theorem_name: &str,
    ) -> Option<String> {
        let ont = self.source_ontology().clone();
        let cls_s = class_iri.to_owned();
        let name = theorem_name.to_owned();
        py.detach(move || {
            let cls = ont.interner().get_concept(&cls_s)?;
            let analysis = population::derive(Arc::new(ont), PopulationLimits::default());
            let verified = analysis.empty.get(&cls)?;
            export_verified_population_cancellation_lean4(verified, &name)
        })
    }

    /// Export a standalone Lean 4 functional fibre divisibility refutation (`: False`).
    #[pyo3(signature = (theorem_name = "sroiq_fibre_unsat"))]
    fn export_lean4_fibre_divisibility(
        &self,
        py: Python<'_>,
        theorem_name: &str,
    ) -> Option<String> {
        let ont = self.source_ontology().clone();
        let name = theorem_name.to_owned();
        py.detach(move || {
            let analysis = population::derive(Arc::new(ont), PopulationLimits::default());
            let verified = analysis.divisibility.as_deref()?;
            export_verified_fibre_divisibility_lean4(verified, &name)
        })
    }
}

/// One-shot classification of an OWL 2 ontology file on disk.
#[pyfunction]
fn classify(py: Python<'_>, path: &str) -> PyResult<PyClassificationResult> {
    let r = PyReasoner::from_file(py, path)?;
    r.classify(py)
}

/// One-shot consistency check of an OWL 2 ontology file on disk.
#[pyfunction]
fn is_consistent(py: Python<'_>, path: &str) -> PyResult<bool> {
    let r = PyReasoner::from_file(py, path)?;
    r.is_consistent(py)
}

/// One-shot realization of an OWL 2 ontology file on disk.
#[pyfunction]
fn realize(py: Python<'_>, path: &str) -> PyResult<PyRealizationResult> {
    let r = PyReasoner::from_file(py, path)?;
    r.realize(py)
}

/// One-shot SPARQL 1.1 query over an OWL 2 ontology file on disk.
#[pyfunction]
fn query(py: Python<'_>, path: &str, sparql: &str) -> PyResult<Py<PyAny>> {
    let r = PyReasoner::from_file(py, path)?;
    r.query(py, sparql)
}

/// One-shot Lean 4 subsumption proof export from an OWL 2 ontology file on disk.
#[pyfunction]
#[pyo3(signature = (path, sub_iri, sup_iri, theorem_name = "sroiq_subsumption"))]
fn export_lean4_subsumption(
    py: Python<'_>,
    path: &str,
    sub_iri: &str,
    sup_iri: &str,
    theorem_name: &str,
) -> PyResult<Option<String>> {
    let r = PyReasoner::from_file(py, path)?;
    Ok(r.export_lean4_subsumption(py, sub_iri, sup_iri, theorem_name))
}

/// One-shot Lean 4 inconsistency proof export from an OWL 2 ontology file on disk.
#[pyfunction]
#[pyo3(signature = (path, theorem_name = "sroiq_inconsistent"))]
fn export_lean4_inconsistency(
    py: Python<'_>,
    path: &str,
    theorem_name: &str,
) -> PyResult<Option<String>> {
    let r = PyReasoner::from_file(py, path)?;
    Ok(r.export_lean4_inconsistency(py, theorem_name))
}

#[pymodule]
fn _sroiq(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;
    m.add_class::<PyReasoner>()?;
    m.add_class::<PyClassificationResult>()?;
    m.add_class::<PyRealizationResult>()?;
    m.add_function(wrap_pyfunction!(classify, m)?)?;
    m.add_function(wrap_pyfunction!(is_consistent, m)?)?;
    m.add_function(wrap_pyfunction!(realize, m)?)?;
    m.add_function(wrap_pyfunction!(query, m)?)?;
    m.add_function(wrap_pyfunction!(export_lean4_subsumption, m)?)?;
    m.add_function(wrap_pyfunction!(export_lean4_inconsistency, m)?)?;
    Ok(())
}
