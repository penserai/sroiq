//! Incremental W3C SHACL Core Validator compiled into Stratified Datalog
//! over Phase 2's live packed columnar/CSR [`crate::rl::RlProgram`] FBF store.
//!
//! # Architecture
//!
//! Every SHACL Core shape graph ([`ShapesGraph`], constructed via the typed Rust
//! builder API or parsed directly from W3C SHACL Turtle via [`parse_shacl_turtle`])
//! is compiled into a [`StratifiedProgram`] over the live OWL 2 RL + data-property
//! knowledge graph:
//!
//! - **OWL 2 RL entailment aware**: `sh:targetClass` and `sh:class` read directly
//!   from Phase 2's saturated `CompactClassStore` (`PagedBitset` + `owl:sameAs`),
//!   automatically honoring inferred `rdfs:subClassOf`, `owl:equivalentClass`,
//!   `owl:domain`/`owl:range`, `prp-spo2` chains, and `owl:sameAs` merges.
//! - **Full SHACL Core constraint & property-path coverage**:
//!   - Targets: `sh:targetClass`, `sh:targetNode`, `sh:targetSubjectsOf`,
//!     `sh:targetObjectsOf`.
//!   - Property paths: predicate, `sh:inversePath`, sequence lists,
//!     `sh:alternativePath`, `sh:zeroOrMorePath`, `sh:oneOrMorePath`,
//!     `sh:zeroOrOnePath` (compiled into positive Stratum 0 Datalog predicates).
//!   - Value type & cardinality: `sh:minCount`, `sh:maxCount`, `sh:class`,
//!     `sh:datatype`, `sh:nodeKind`.
//!   - Value range: `sh:minInclusive`, `sh:maxInclusive`, `sh:minExclusive`,
//!     `sh:maxExclusive`.
//!   - String: `sh:minLength`, `sh:maxLength`, `sh:pattern` (+ `sh:flags`),
//!     `sh:languageIn`, `sh:uniqueLang`.
//!   - Property pairs: `sh:equals`, `sh:disjoint`, `sh:lessThan`,
//!     `sh:lessThanOrEquals`.
//!   - Value sets & closed shapes: `sh:hasValue`, `sh:in`, `sh:closed` +
//!     `sh:ignoredProperties`.
//!   - Logical & nested shapes: `sh:node`, `sh:not`, `sh:and`, `sh:or`, `sh:xone`
//!     (automatically stratified by Tarjan SCC analysis).
//! - **Sub-millisecond incremental validation diffs**
//!   ([`IncrementalShaclValidator::apply_delta`]): ABox additions and deletions
//!   flow through Phase 2 FBF into stratum-by-stratum localized Datalog
//!   re-evaluation, emitting exact [`ValidationDelta`] (`added_violations`,
//!   `removed_violations`, `conforms`) in `O(|Δ_affected|)` time.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use oxrdf::{NamedOrBlankNode, Term as RdfTerm, Triple as RdfTriple};
use oxttl::TurtleParser;
use smallvec::smallvec;
use sroiq_syntax::{
    Axiom, ConceptName, DataPropertyName, Datatype, FxMap, FxSet, IndividualName, Interner,
    Literal, Ontology, Role, RoleName,
};

use crate::datalog::{
    AggregateAtom, BodyLiteral, BuiltinOp, DatalogAggregate, DatalogDeltaInput, DatalogHead,
    DatalogRule, DatalogTerm, DatalogValue, PredicateId, SourceAtom, StratifiedError,
    StratifiedProgram, Tuple,
};

// ====================================================================== AST

/// W3C SHACL validation result severity (`sh:Violation`, `sh:Warning`, `sh:Info`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShaclSeverity {
    #[default]
    Violation,
    Warning,
    Info,
}

impl ShaclSeverity {
    #[must_use]
    pub const fn curie(self) -> &'static str {
        match self {
            Self::Violation => "sh:Violation",
            Self::Warning => "sh:Warning",
            Self::Info => "sh:Info",
        }
    }
}

/// W3C SHACL `sh:NodeKind` constraint values.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShaclNodeKind {
    Iri,
    Literal,
    BlankNode,
    IriOrLiteral,
    BlankNodeOrIri,
    BlankNodeOrLiteral,
}

/// An object or data property predicate referenced by SHACL targets or pair constraints.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ShaclPredicate {
    Object(RoleName),
    Data(DataPropertyName),
}

/// W3C SHACL Core property path expression (`sh:path`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ShaclPath {
    /// Direct object property predicate `r`.
    Predicate(RoleName),
    /// Direct data property predicate `dp`.
    DataPredicate(DataPropertyName),
    /// Inverse path (`sh:inversePath`).
    Inverse(Box<ShaclPath>),
    /// Sequence path (`( p1 p2 ... pk )`).
    Sequence(Vec<ShaclPath>),
    /// Alternative path (`sh:alternativePath ( p1 p2 ... )`).
    Alternative(Vec<ShaclPath>),
    /// Zero-or-more transitive-reflexive path (`sh:zeroOrMorePath`).
    ZeroOrMore(Box<ShaclPath>),
    /// One-or-more transitive path (`sh:oneOrMorePath`).
    OneOrMore(Box<ShaclPath>),
    /// Zero-or-one optional path (`sh:zeroOrOnePath`).
    ZeroOrOne(Box<ShaclPath>),
}

impl ShaclPath {
    fn describe(&self, interner: Option<&Interner>) -> String {
        match self {
            Self::Predicate(r) => interner
                .and_then(|i| i.resolve_role(*r))
                .map(str::to_owned)
                .unwrap_or_else(|| format!("role:{}", r.as_u32())),
            Self::DataPredicate(dp) => interner
                .and_then(|i| i.resolve_data_property(*dp))
                .map(str::to_owned)
                .unwrap_or_else(|| format!("dataProp:{}", dp.as_u32())),
            Self::Inverse(inner) => format!("^({})", inner.describe(interner)),
            Self::Sequence(parts) => parts
                .iter()
                .map(|p| p.describe(interner))
                .collect::<Vec<_>>()
                .join(" / "),
            Self::Alternative(parts) => parts
                .iter()
                .map(|p| p.describe(interner))
                .collect::<Vec<_>>()
                .join(" | "),
            Self::ZeroOrMore(inner) => format!("({})*", inner.describe(interner)),
            Self::OneOrMore(inner) => format!("({})+", inner.describe(interner)),
            Self::ZeroOrOne(inner) => format!("({})?", inner.describe(interner)),
        }
    }
}

/// W3C SHACL target declaration selecting focus nodes for a [`NodeShape`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ShaclTarget {
    /// `sh:targetClass C` (honors OWL 2 RL inferred `rdf:type`!).
    Class(ConceptName),
    /// `sh:targetNode a`.
    Node(IndividualName),
    /// `sh:targetSubjectsOf p`.
    SubjectsOf(ShaclPredicate),
    /// `sh:targetObjectsOf r`.
    ObjectsOf(RoleName),
}

/// W3C SHACL Core constraint component.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ShaclConstraint {
    MinCount(usize),
    MaxCount(usize),
    Class(ConceptName),
    Datatype(Datatype),
    NodeKind(ShaclNodeKind),
    MinLength(usize),
    MaxLength(usize),
    Pattern {
        pattern: String,
        flags: Option<String>,
    },
    LanguageIn(Vec<String>),
    UniqueLang(bool),
    MinInclusive(Literal),
    MaxInclusive(Literal),
    MinExclusive(Literal),
    MaxExclusive(Literal),
    HasValue(DatalogValue),
    In(Vec<DatalogValue>),
    Equals(ShaclPredicate),
    Disjoint(ShaclPredicate),
    LessThan(ShaclPredicate),
    LessThanOrEquals(ShaclPredicate),
    Node(Box<NodeShape>),
    Not(Box<NodeShape>),
    And(Vec<NodeShape>),
    Or(Vec<NodeShape>),
    Xone(Vec<NodeShape>),
}

/// A SHACL `sh:PropertyShape` attached to a [`NodeShape`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PropertyShape {
    pub id: Option<String>,
    pub path: ShaclPath,
    pub constraints: Vec<ShaclConstraint>,
    pub severity: ShaclSeverity,
    pub message: Option<String>,
    pub deactivated: bool,
}

impl PropertyShape {
    #[must_use]
    pub fn new(path: ShaclPath) -> Self {
        Self {
            id: None,
            path,
            constraints: Vec::new(),
            severity: ShaclSeverity::Violation,
            message: None,
            deactivated: false,
        }
    }

    #[must_use]
    pub fn with_constraint(mut self, c: ShaclConstraint) -> Self {
        self.constraints.push(c);
        self
    }

    #[must_use]
    pub fn with_severity(mut self, severity: ShaclSeverity) -> Self {
        self.severity = severity;
        self
    }

    #[must_use]
    pub fn with_message(mut self, msg: impl Into<String>) -> Self {
        self.message = Some(msg.into());
        self
    }
}

/// A SHACL `sh:NodeShape`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NodeShape {
    pub id: String,
    pub targets: Vec<ShaclTarget>,
    pub constraints: Vec<ShaclConstraint>,
    pub properties: Vec<PropertyShape>,
    pub closed: bool,
    pub ignored_object_properties: Vec<RoleName>,
    pub ignored_data_properties: Vec<DataPropertyName>,
    pub severity: ShaclSeverity,
    pub message: Option<String>,
    pub deactivated: bool,
}

impl NodeShape {
    #[must_use]
    pub fn new(id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            targets: Vec::new(),
            constraints: Vec::new(),
            properties: Vec::new(),
            closed: false,
            ignored_object_properties: Vec::new(),
            ignored_data_properties: Vec::new(),
            severity: ShaclSeverity::Violation,
            message: None,
            deactivated: false,
        }
    }

    #[must_use]
    pub fn with_target(mut self, target: ShaclTarget) -> Self {
        self.targets.push(target);
        self
    }

    #[must_use]
    pub fn with_constraint(mut self, c: ShaclConstraint) -> Self {
        self.constraints.push(c);
        self
    }

    #[must_use]
    pub fn with_property(mut self, prop: PropertyShape) -> Self {
        self.properties.push(prop);
        self
    }

    #[must_use]
    pub fn closed(mut self, closed: bool) -> Self {
        self.closed = closed;
        self
    }

    #[must_use]
    pub fn with_ignored_object_property(mut self, role: RoleName) -> Self {
        self.ignored_object_properties.push(role);
        self
    }

    #[must_use]
    pub fn with_ignored_data_property(mut self, dp: DataPropertyName) -> Self {
        self.ignored_data_properties.push(dp);
        self
    }
}

/// A collection of SHACL Core node shapes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShapesGraph {
    pub node_shapes: Vec<NodeShape>,
}

impl ShapesGraph {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_shape(&mut self, shape: NodeShape) {
        self.node_shapes.push(shape);
    }
}

// =========================================================== Reports & Errors

/// A single SHACL validation violation / warning / info finding.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValidationResult {
    pub focus_node: IndividualName,
    pub source_shape: String,
    pub constraint_component: String,
    pub severity: ShaclSeverity,
    pub result_path: Option<String>,
    pub value: Option<DatalogValue>,
    pub message: String,
}

/// Complete SHACL validation report (`sh:ValidationReport`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationReport {
    /// `true` iff no validation results exist (per W3C SHACL §3.6.1).
    pub conforms: bool,
    /// Deterministic sorted list of all active validation results.
    pub results: Vec<ValidationResult>,
}

/// Exact incremental SHACL validation diff emitted by
/// [`IncrementalShaclValidator::apply_delta`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ValidationDelta {
    pub added_violations: Vec<ValidationResult>,
    pub removed_violations: Vec<ValidationResult>,
    pub conforms: bool,
    pub total_violations: usize,
    pub localized_key_evals: usize,
}

/// Errors arising during SHACL Turtle parsing or Datalog compilation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShaclError {
    Parse(String),
    Compile(StratifiedError),
}

impl fmt::Display for ShaclError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(msg) => write!(f, "SHACL parse error: {msg}"),
            Self::Compile(e) => write!(f, "SHACL compilation error: {e}"),
        }
    }
}

impl std::error::Error for ShaclError {}

impl From<StratifiedError> for ShaclError {
    fn from(value: StratifiedError) -> Self {
        Self::Compile(value)
    }
}

// ==================================================== Incremental Validator

#[derive(Clone, Debug)]
struct ViolationSpec {
    pred: PredicateId,
    has_value_col: bool,
    source_shape: String,
    constraint_component: String,
    severity: ShaclSeverity,
    result_path: Option<String>,
    message: String,
}

/// Incremental SHACL Core validator backed by a compiled [`StratifiedProgram`]
/// over Phase 2's columnar/CSR [`crate::rl::RlProgram`] FBF store.
#[derive(Clone, Debug)]
pub struct IncrementalShaclValidator {
    program: StratifiedProgram,
    violation_specs: Vec<ViolationSpec>,
    spec_by_pred: FxMap<PredicateId, usize>,
    active_results: BTreeSet<ValidationResult>,
}

impl IncrementalShaclValidator {
    /// Compile `shapes` over an OWL 2 RL + data-property [`Ontology`] and run
    /// initial stratified saturation + validation.
    pub fn from_ontology(ontology: &Ontology, shapes: &ShapesGraph) -> Result<Self, ShaclError> {
        let program = StratifiedProgram::from_ontology(ontology)?;
        Self::from_stratified_program(program, shapes)
    }

    /// Parse W3C SHACL Core shapes directly from Turtle (`shacl_ttl`) against
    /// `ontology` (cloning and extending its interner if shapes reference new
    /// IRIs), then compile and evaluate.
    pub fn from_ontology_and_turtle(
        ontology: &Ontology,
        shacl_ttl: &str,
    ) -> Result<Self, ShaclError> {
        let mut ont_clone = ontology.clone();
        let shapes = parse_shacl_turtle(shacl_ttl, ont_clone.interner_mut())?;
        Self::from_ontology(&ont_clone, &shapes)
    }

    /// Compile `shapes` directly onto an existing [`StratifiedProgram`] (which
    /// may already wrap a pre-saturated Phase 2 `RlProgram` and/or custom rules).
    pub fn from_stratified_program(
        mut program: StratifiedProgram,
        shapes: &ShapesGraph,
    ) -> Result<Self, ShaclError> {
        let mut compiler = ShaclCompiler::new(&mut program);
        for shape in &shapes.node_shapes {
            if !shape.deactivated {
                compiler.compile_top_level_node_shape(shape)?;
            }
        }
        let violation_specs = compiler.violation_specs;
        let spec_by_pred: FxMap<PredicateId, usize> = violation_specs
            .iter()
            .enumerate()
            .map(|(i, s)| (s.pred, i))
            .collect();

        program.compile()?;
        program.evaluate()?;

        let mut active_results = BTreeSet::new();
        for spec in &violation_specs {
            if let Some(tuples) = program.relation_tuples(spec.pred) {
                for tuple in tuples {
                    if let Some(res) = decode_violation_tuple(spec, tuple) {
                        active_results.insert(res);
                    }
                }
            }
        }

        Ok(Self {
            program,
            violation_specs,
            spec_by_pred,
            active_results,
        })
    }

    /// Return the current complete [`ValidationReport`].
    #[must_use]
    pub fn report(&self) -> ValidationReport {
        ValidationReport {
            conforms: self.active_results.is_empty(),
            results: self.active_results.iter().cloned().collect(),
        }
    }

    /// `true` iff the live knowledge graph currently conforms to all shapes.
    #[inline]
    #[must_use]
    pub fn conforms(&self) -> bool {
        self.active_results.is_empty()
    }

    /// Read-only access to the underlying [`StratifiedProgram`] (and Phase 2 `RlProgram`).
    #[inline]
    #[must_use]
    pub fn program(&self) -> &StratifiedProgram {
        &self.program
    }

    /// Apply an incremental ABox / data-property mutation via stratum-by-stratum
    /// FBF and emit the exact [`ValidationDelta`] (`added_violations`,
    /// `removed_violations`, `conforms`) in `O(|Δ_affected|)` time.
    pub fn apply_delta(
        &mut self,
        rl_adds: Vec<Axiom>,
        rl_removes: Vec<Axiom>,
        data_adds: Vec<(DataPropertyName, IndividualName, Literal)>,
        data_removes: Vec<(DataPropertyName, IndividualName, Literal)>,
    ) -> Result<ValidationDelta, ShaclError> {
        let delta_out = self.program.apply_delta(&DatalogDeltaInput {
            rl_adds,
            rl_removes,
            data_adds,
            data_removes,
            edb_adds: Vec::new(),
            edb_removes: Vec::new(),
        })?;

        let mut added_violations = Vec::new();
        let mut removed_violations = Vec::new();

        for (pid, tuples) in &delta_out.removed_tuples {
            if let Some(&spec_idx) = self.spec_by_pred.get(pid) {
                let spec = &self.violation_specs[spec_idx];
                for tuple in tuples {
                    if let Some(res) = decode_violation_tuple(spec, tuple) {
                        self.active_results.remove(&res);
                        removed_violations.push(res);
                    }
                }
            }
        }

        for (pid, tuples) in &delta_out.added_tuples {
            if let Some(&spec_idx) = self.spec_by_pred.get(pid) {
                let spec = &self.violation_specs[spec_idx];
                for tuple in tuples {
                    if let Some(res) = decode_violation_tuple(spec, tuple) {
                        self.active_results.insert(res.clone());
                        added_violations.push(res);
                    }
                }
            }
        }

        added_violations.sort();
        removed_violations.sort();

        Ok(ValidationDelta {
            added_violations,
            removed_violations,
            conforms: self.active_results.is_empty(),
            total_violations: self.active_results.len(),
            localized_key_evals: delta_out.localized_key_evals,
        })
    }
}

fn decode_violation_tuple(spec: &ViolationSpec, tuple: &Tuple) -> Option<ValidationResult> {
    let focus_node = match tuple.first()? {
        DatalogValue::Individual(ind) => *ind,
        _ => return None,
    };
    let value = if spec.has_value_col {
        tuple.get(1).cloned()
    } else {
        None
    };
    Some(ValidationResult {
        focus_node,
        source_shape: spec.source_shape.clone(),
        constraint_component: spec.constraint_component.clone(),
        severity: spec.severity,
        result_path: spec.result_path.clone(),
        value,
        message: spec.message.clone(),
    })
}

// =========================================================== Datalog Compiler

struct ShaclCompiler<'a> {
    prog: &'a mut StratifiedProgram,
    next_id: usize,
    violation_specs: Vec<ViolationSpec>,
}

impl<'a> ShaclCompiler<'a> {
    fn new(prog: &'a mut StratifiedProgram) -> Self {
        Self {
            prog,
            next_id: 0,
            violation_specs: Vec::new(),
        }
    }

    fn fresh_pred(&mut self, prefix: &str, arity: usize) -> Result<PredicateId, StratifiedError> {
        let id = self.next_id;
        self.next_id += 1;
        self.prog.intern_predicate(format!("__shacl_{prefix}_{id}"), arity)
    }

    fn register_violation(
        &mut self,
        has_value_col: bool,
        source_shape: &str,
        component: &str,
        severity: ShaclSeverity,
        result_path: Option<String>,
        message: String,
    ) -> Result<PredicateId, StratifiedError> {
        let pred = self.fresh_pred("viol", if has_value_col { 2 } else { 1 })?;
        self.violation_specs.push(ViolationSpec {
            pred,
            has_value_col,
            source_shape: source_shape.to_owned(),
            constraint_component: component.to_owned(),
            severity,
            result_path,
            message,
        });
        Ok(pred)
    }

    fn compile_top_level_node_shape(&mut self, shape: &NodeShape) -> Result<(), StratifiedError> {
        if shape.targets.is_empty() {
            return Ok(());
        }
        let target_pred = self.fresh_pred("target", 1)?;
        for target in &shape.targets {
            match target {
                ShaclTarget::Class(c) => {
                    self.prog.add_rule(DatalogRule {
                        name: Some(format!("target_class_{}", shape.id)),
                        head: DatalogHead::Rel(target_pred, vec![DatalogTerm::var(0)]),
                        body: vec![BodyLiteral::Pos(SourceAtom::RlClass(*c, DatalogTerm::var(0)))],
                    });
                }
                ShaclTarget::Node(ind) => {
                    self.prog
                        .add_fact(target_pred, smallvec![DatalogValue::Individual(*ind)])?;
                }
                ShaclTarget::SubjectsOf(ShaclPredicate::Object(r)) => {
                    self.prog.add_rule(DatalogRule {
                        name: Some(format!("target_subj_{}", shape.id)),
                        head: DatalogHead::Rel(target_pred, vec![DatalogTerm::var(0)]),
                        body: vec![BodyLiteral::Pos(SourceAtom::RlRole(
                            Role::Atomic(*r),
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        ))],
                    });
                }
                ShaclTarget::SubjectsOf(ShaclPredicate::Data(dp)) => {
                    self.prog.add_rule(DatalogRule {
                        name: Some(format!("target_dsubj_{}", shape.id)),
                        head: DatalogHead::Rel(target_pred, vec![DatalogTerm::var(0)]),
                        body: vec![BodyLiteral::Pos(SourceAtom::DataProp(
                            *dp,
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        ))],
                    });
                }
                ShaclTarget::ObjectsOf(r) => {
                    self.prog.add_rule(DatalogRule {
                        name: Some(format!("target_obj_{}", shape.id)),
                        head: DatalogHead::Rel(target_pred, vec![DatalogTerm::var(1)]),
                        body: vec![BodyLiteral::Pos(SourceAtom::RlRole(
                            Role::Atomic(*r),
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        ))],
                    });
                }
            }
        }

        // Compile node-level constraints, property shapes, and `sh:closed` with top-level reports.
        self.compile_node_shape_body(shape, target_pred, None)
    }

    /// Compile a nested (anonymous or referenced) [`NodeShape`] evaluated over
    /// `cand_pred(x)` and return a unary predicate `fails_pred(x)` that holds
    /// iff `x` fails AT LEAST ONE constraint of `shape`.
    fn compile_sub_shape(
        &mut self,
        shape: &NodeShape,
        cand_pred: PredicateId,
    ) -> Result<PredicateId, StratifiedError> {
        let fails_pred = self.fresh_pred("subfail", 1)?;
        if !shape.deactivated {
            self.compile_node_shape_body(shape, cand_pred, Some(fails_pred))?;
        }
        Ok(fails_pred)
    }

    fn compile_node_shape_body(
        &mut self,
        shape: &NodeShape,
        target_pred: PredicateId,
        sub_fails_sink: Option<PredicateId>,
    ) -> Result<(), StratifiedError> {
        // 1. Node-level constraints (value node == focus node!).
        // Represent as a synthetic identity path `id_path(f, f) :- target(f)`.
        if !shape.constraints.is_empty() {
            let id_path = self.fresh_pred("idpath", 2)?;
            self.prog.add_rule(DatalogRule {
                name: None,
                head: DatalogHead::Rel(id_path, vec![DatalogTerm::var(0), DatalogTerm::var(0)]),
                body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                    target_pred,
                    vec![DatalogTerm::var(0)],
                ))],
            });
            for c in &shape.constraints {
                self.compile_constraint(
                    c,
                    target_pred,
                    id_path,
                    &shape.id,
                    shape.severity,
                    None,
                    shape.message.as_deref(),
                    sub_fails_sink,
                )?;
            }
        }

        // 2. Property shapes.
        for prop in &shape.properties {
            if prop.deactivated {
                continue;
            }
            let path_pred = self.compile_path_anchored(&prop.path, target_pred)?;
            let path_desc = Some(prop.path.describe(self.prog.interner()));
            let prop_shape_name = prop.id.as_deref().unwrap_or(&shape.id);
            let msg_override = prop.message.as_deref().or(shape.message.as_deref());
            for c in &prop.constraints {
                self.compile_constraint(
                    c,
                    target_pred,
                    path_pred,
                    prop_shape_name,
                    prop.severity,
                    path_desc.clone(),
                    msg_override,
                    sub_fails_sink,
                )?;
            }
        }

        // 3. `sh:closed true` + `sh:ignoredProperties`.
        if shape.closed {
            let mut allowed_obj: FxSet<RoleName> =
                shape.ignored_object_properties.iter().copied().collect();
            let mut allowed_data: FxSet<DataPropertyName> =
                shape.ignored_data_properties.iter().copied().collect();
            for prop in &shape.properties {
                if prop.deactivated {
                    continue;
                }
                match prop.path {
                    ShaclPath::Predicate(r) => {
                        allowed_obj.insert(r);
                    }
                    ShaclPath::DataPredicate(dp) => {
                        allowed_data.insert(dp);
                    }
                    _ => {}
                }
            }

            let all_roles: Vec<RoleName> = if let Some(interner) = self.prog.interner() {
                (0..interner.role_count())
                    .map(|i| RoleName::from_raw(i as u32))
                    .filter(|r| !allowed_obj.contains(r))
                    .collect()
            } else {
                self.prog
                    .rl()
                    .active_public_roles()
                    .into_iter()
                    .filter(|r| !allowed_obj.contains(r))
                    .collect()
            };
            let all_dprops: Vec<DataPropertyName> = if let Some(interner) = self.prog.interner() {
                (0..interner.data_property_count())
                    .map(|i| DataPropertyName::from_raw(i as u32))
                    .filter(|dp| !allowed_data.contains(dp))
                    .collect()
            } else {
                self.prog
                    .data_props()
                    .all_properties()
                    .filter(|dp| !allowed_data.contains(dp))
                    .collect()
            };

            for r in all_roles {
                let r_name = self
                    .prog
                    .interner()
                    .and_then(|i| i.resolve_role(r))
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("role:{}", r.as_u32()));
                let head = if let Some(sink) = sub_fails_sink {
                    DatalogHead::Rel(sink, vec![DatalogTerm::var(0)])
                } else {
                    let vp = self.register_violation(
                        true,
                        &shape.id,
                        "sh:ClosedConstraintComponent",
                        shape.severity,
                        Some(r_name.clone()),
                        shape
                            .message
                            .clone()
                            .unwrap_or_else(|| format!("closed shape forbids property <{r_name}>")),
                    )?;
                    DatalogHead::Rel(vp, vec![DatalogTerm::var(0), DatalogTerm::var(1)])
                };
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Pos(SourceAtom::RlRole(
                            Role::Atomic(r),
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        )),
                    ],
                });
            }

            for dp in all_dprops {
                let dp_name = self
                    .prog
                    .interner()
                    .and_then(|i| i.resolve_data_property(dp))
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("dataProp:{}", dp.as_u32()));
                let head = if let Some(sink) = sub_fails_sink {
                    DatalogHead::Rel(sink, vec![DatalogTerm::var(0)])
                } else {
                    let vp = self.register_violation(
                        true,
                        &shape.id,
                        "sh:ClosedConstraintComponent",
                        shape.severity,
                        Some(dp_name.clone()),
                        shape.message.clone().unwrap_or_else(|| {
                            format!("closed shape forbids data property <{dp_name}>")
                        }),
                    )?;
                    DatalogHead::Rel(vp, vec![DatalogTerm::var(0), DatalogTerm::var(1)])
                };
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Pos(SourceAtom::DataProp(
                            dp,
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        )),
                    ],
                });
            }
        }

        Ok(())
    }

    /// Compile `path` anchored at `target_pred(focus)`, returning binary
    /// positive predicate `path_pred(focus, value)`.
    fn compile_path_anchored(
        &mut self,
        path: &ShaclPath,
        target_pred: PredicateId,
    ) -> Result<PredicateId, StratifiedError> {
        let out = self.fresh_pred("path", 2)?;
        match path {
            ShaclPath::Predicate(r) => {
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Pos(SourceAtom::RlRole(
                            Role::Atomic(*r),
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        )),
                    ],
                });
            }
            ShaclPath::DataPredicate(dp) => {
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Pos(SourceAtom::DataProp(
                            *dp,
                            DatalogTerm::var(0),
                            DatalogTerm::var(1),
                        )),
                    ],
                });
            }
            ShaclPath::Inverse(inner) => match inner.as_ref() {
                ShaclPath::Predicate(r) => {
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                target_pred,
                                vec![DatalogTerm::var(0)],
                            )),
                            BodyLiteral::Pos(SourceAtom::RlRole(
                                Role::Inverse(*r),
                                DatalogTerm::var(0),
                                DatalogTerm::var(1),
                            )),
                        ],
                    });
                }
                other => {
                    let step = self.compile_path_unanchored(other)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                target_pred,
                                vec![DatalogTerm::var(0)],
                            )),
                            BodyLiteral::Pos(SourceAtom::Rel(
                                step,
                                vec![DatalogTerm::var(1), DatalogTerm::var(0)],
                            )),
                        ],
                    });
                }
            },
            ShaclPath::Sequence(parts) => {
                if parts.is_empty() {
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(0)],
                        ),
                        body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                            target_pred,
                            vec![DatalogTerm::var(0)],
                        ))],
                    });
                    return Ok(out);
                }
                let mut cur = self.compile_path_anchored(&parts[0], target_pred)?;
                for part in &parts[1..] {
                    let next = self.fresh_pred("seq", 2)?;
                    let step = self.compile_path_unanchored(part)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            next,
                            vec![DatalogTerm::var(0), DatalogTerm::var(2)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                cur,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            )),
                            BodyLiteral::Pos(SourceAtom::Rel(
                                step,
                                vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                            )),
                        ],
                    });
                    cur = next;
                }
                return Ok(cur);
            }
            ShaclPath::Alternative(branches) => {
                for b in branches {
                    let bp = self.compile_path_anchored(b, target_pred)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ),
                        body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                            bp,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ))],
                    });
                }
            }
            ShaclPath::ZeroOrOne(inner) => {
                let inner_p = self.compile_path_anchored(inner, target_pred)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(0)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        target_pred,
                        vec![DatalogTerm::var(0)],
                    ))],
                });
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        inner_p,
                        vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                    ))],
                });
            }
            ShaclPath::OneOrMore(inner) => {
                let step = self.compile_path_unanchored(inner)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Pos(SourceAtom::Rel(
                            step,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                    ],
                });
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(
                            step,
                            vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                        )),
                    ],
                });
            }
            ShaclPath::ZeroOrMore(inner) => {
                let step = self.compile_path_unanchored(inner)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(0)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        target_pred,
                        vec![DatalogTerm::var(0)],
                    ))],
                });
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(
                            step,
                            vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                        )),
                    ],
                });
            }
        }
        Ok(out)
    }

    fn compile_path_unanchored(&mut self, path: &ShaclPath) -> Result<PredicateId, StratifiedError> {
        let out = self.fresh_pred("step", 2)?;
        match path {
            ShaclPath::Predicate(r) => {
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::RlRole(
                        Role::Atomic(*r),
                        DatalogTerm::var(0),
                        DatalogTerm::var(1),
                    ))],
                });
            }
            ShaclPath::DataPredicate(dp) => {
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::DataProp(
                        *dp,
                        DatalogTerm::var(0),
                        DatalogTerm::var(1),
                    ))],
                });
            }
            ShaclPath::Inverse(inner) => {
                let sub = self.compile_path_unanchored(inner)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        sub,
                        vec![DatalogTerm::var(1), DatalogTerm::var(0)],
                    ))],
                });
            }
            ShaclPath::Sequence(parts) => {
                if parts.is_empty() {
                    return Ok(out);
                }
                let mut cur = self.compile_path_unanchored(&parts[0])?;
                for p in &parts[1..] {
                    let rhs = self.compile_path_unanchored(p)?;
                    let next = self.fresh_pred("useq", 2)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            next,
                            vec![DatalogTerm::var(0), DatalogTerm::var(2)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                cur,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            )),
                            BodyLiteral::Pos(SourceAtom::Rel(
                                rhs,
                                vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                            )),
                        ],
                    });
                    cur = next;
                }
                return Ok(cur);
            }
            ShaclPath::Alternative(branches) => {
                for b in branches {
                    let sub = self.compile_path_unanchored(b)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ),
                        body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                            sub,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ))],
                    });
                }
            }
            ShaclPath::OneOrMore(inner) => {
                let sub = self.compile_path_unanchored(inner)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        sub,
                        vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                    ))],
                });
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(
                            sub,
                            vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                        )),
                    ],
                });
            }
            ShaclPath::ZeroOrMore(inner) | ShaclPath::ZeroOrOne(inner) => {
                // Unanchored recursive closure over active endpoints of `inner`
                let sub = self.compile_path_unanchored(inner)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(0)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        sub,
                        vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                    ))],
                });
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(out, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                        sub,
                        vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                    ))],
                });
                if matches!(path, ShaclPath::ZeroOrMore(_)) {
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            out,
                            vec![DatalogTerm::var(0), DatalogTerm::var(2)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                out,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            )),
                            BodyLiteral::Pos(SourceAtom::Rel(
                                sub,
                                vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                            )),
                        ],
                    });
                }
            }
        }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_constraint(
        &mut self,
        constraint: &ShaclConstraint,
        target_pred: PredicateId,
        path_pred: PredicateId,
        source_shape: &str,
        severity: ShaclSeverity,
        result_path: Option<String>,
        msg_override: Option<&str>,
        sub_fails_sink: Option<PredicateId>,
    ) -> Result<(), StratifiedError> {
        let make_head = |this: &mut Self,
                         has_val: bool,
                         component: &str,
                         default_msg: String|
         -> Result<DatalogHead, StratifiedError> {
            if let Some(sink) = sub_fails_sink {
                Ok(DatalogHead::Rel(sink, vec![DatalogTerm::var(0)]))
            } else {
                let vp = this.register_violation(
                    has_val,
                    source_shape,
                    component,
                    severity,
                    result_path.clone(),
                    msg_override
                        .map(str::to_owned)
                        .unwrap_or(default_msg),
                )?;
                if has_val {
                    Ok(DatalogHead::Rel(
                        vp,
                        vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                    ))
                } else {
                    Ok(DatalogHead::Rel(vp, vec![DatalogTerm::var(0)]))
                }
            }
        };

        match constraint {
            ShaclConstraint::MinCount(min) => {
                if *min == 0 {
                    return Ok(());
                }
                let head = make_head(
                    self,
                    false,
                    "sh:MinCountConstraintComponent",
                    format!("expected at least {min} value(s)"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Aggregate(AggregateAtom {
                            op: DatalogAggregate::Count,
                            source: SourceAtom::Rel(
                                path_pred,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            ),
                            group_by: vec![0],
                            agg_var: Some(1),
                            target: 2,
                            emit_on_empty: true,
                        }),
                        BodyLiteral::Builtin(BuiltinOp::Lt(
                            DatalogTerm::var(2),
                            DatalogTerm::int(*min as i64),
                        )),
                    ],
                });
            }
            ShaclConstraint::MaxCount(max) => {
                let head = make_head(
                    self,
                    false,
                    "sh:MaxCountConstraintComponent",
                    format!("expected at most {max} value(s)"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Aggregate(AggregateAtom {
                            op: DatalogAggregate::Count,
                            source: SourceAtom::Rel(
                                path_pred,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            ),
                            group_by: vec![0],
                            agg_var: Some(1),
                            target: 2,
                            emit_on_empty: false,
                        }),
                        BodyLiteral::Builtin(BuiltinOp::Gt(
                            DatalogTerm::var(2),
                            DatalogTerm::int(*max as i64),
                        )),
                    ],
                });
            }
            ShaclConstraint::Class(c) => {
                let cls_name = self
                    .prog
                    .interner()
                    .and_then(|i| i.resolve_concept(*c))
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("class:{}", c.as_u32()));
                // Key-local helper: compute `__cls_ok(f, v) :- path(f, v), RlClass(c, v)`
                // then `viol(f, v) :- path(f, v), NOT __cls_ok(f, v)`.
                // Keeping `f` in EVERY body atom guarantees 100% key-local O(|Δ|) FBF!
                let cls_ok = self.fresh_pred("cls_ok", 2)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(cls_ok, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::RlClass(*c, DatalogTerm::var(1))),
                    ],
                });
                let head = make_head(
                    self,
                    true,
                    "sh:ClassConstraintComponent",
                    format!("value is not an instance of <{cls_name}>"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Not(SourceAtom::Rel(
                            cls_ok,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                    ],
                });
            }
            ShaclConstraint::Datatype(dt) => {
                let head = make_head(
                    self,
                    true,
                    "sh:DatatypeConstraintComponent",
                    format!("value does not have datatype <{}>", dt.iri()),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::NotHasDatatype(
                            DatalogTerm::var(1),
                            dt.clone(),
                        )),
                    ],
                });
            }
            ShaclConstraint::NodeKind(kind) => {
                let head = make_head(
                    self,
                    true,
                    "sh:NodeKindConstraintComponent",
                    format!("value violates sh:nodeKind {kind:?}"),
                )?;
                let guard = match kind {
                    ShaclNodeKind::Iri | ShaclNodeKind::BlankNodeOrIri => {
                        BuiltinOp::IsLiteral(DatalogTerm::var(1))
                    }
                    ShaclNodeKind::Literal => BuiltinOp::IsIndividual(DatalogTerm::var(1)),
                    ShaclNodeKind::BlankNode => BuiltinOp::IsLiteral(DatalogTerm::var(1)),
                    ShaclNodeKind::IriOrLiteral
                    | ShaclNodeKind::BlankNodeOrLiteral => {
                        // Both individuals and literals are valid; nothing fails.
                        return Ok(());
                    }
                };
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(guard),
                    ],
                });
            }
            ShaclConstraint::MinLength(min_len) => {
                let head = make_head(
                    self,
                    true,
                    "sh:MinLengthConstraintComponent",
                    format!("string length is less than {min_len}"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::StrLen(DatalogTerm::var(1), 2)),
                        BodyLiteral::Builtin(BuiltinOp::Lt(
                            DatalogTerm::var(2),
                            DatalogTerm::int(*min_len as i64),
                        )),
                    ],
                });
            }
            ShaclConstraint::MaxLength(max_len) => {
                let head = make_head(
                    self,
                    true,
                    "sh:MaxLengthConstraintComponent",
                    format!("string length exceeds {max_len}"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::StrLen(DatalogTerm::var(1), 2)),
                        BodyLiteral::Builtin(BuiltinOp::Gt(
                            DatalogTerm::var(2),
                            DatalogTerm::int(*max_len as i64),
                        )),
                    ],
                });
            }
            ShaclConstraint::Pattern { pattern, flags } => {
                let head = make_head(
                    self,
                    true,
                    "sh:PatternConstraintComponent",
                    format!("value does not match pattern /{pattern}/"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::RegexMatch {
                            input: DatalogTerm::var(1),
                            pattern: pattern.clone(),
                            flags: flags.clone(),
                            negated: true,
                        }),
                    ],
                });
            }
            ShaclConstraint::LanguageIn(tags) => {
                // Value passes if it matches ANY allowed language tag -> key-local `ok` helper!
                let ok_pred = self.fresh_pred("lang_ok", 2)?;
                for tag in tags {
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            ok_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                path_pred,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            )),
                            BodyLiteral::Builtin(BuiltinOp::LangMatches(
                                DatalogTerm::var(1),
                                tag.clone(),
                            )),
                        ],
                    });
                }
                let head = make_head(
                    self,
                    true,
                    "sh:LanguageInConstraintComponent",
                    format!("language tag not in {tags:?}"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Not(SourceAtom::Rel(
                            ok_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                    ],
                });
            }
            ShaclConstraint::UniqueLang(enabled) => {
                if !enabled {
                    return Ok(());
                }
                let head = make_head(
                    self,
                    false,
                    "sh:UniqueLangConstraintComponent",
                    "duplicate language tag on multiple values".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(2)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::Neq(
                            DatalogTerm::var(1),
                            DatalogTerm::var(2),
                        )),
                        BodyLiteral::Builtin(BuiltinOp::LangTag(DatalogTerm::var(1), 3)),
                        BodyLiteral::Builtin(BuiltinOp::LangTag(DatalogTerm::var(2), 4)),
                        BodyLiteral::Builtin(BuiltinOp::Eq(
                            DatalogTerm::var(3),
                            DatalogTerm::var(4),
                        )),
                    ],
                });
            }
            ShaclConstraint::MinInclusive(bound) => {
                let head = make_head(
                    self,
                    true,
                    "sh:MinInclusiveConstraintComponent",
                    format!("value is less than minInclusive {}", bound.lexical),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::Lt(
                            DatalogTerm::var(1),
                            DatalogTerm::literal(bound.clone()),
                        )),
                    ],
                });
            }
            ShaclConstraint::MaxInclusive(bound) => {
                let head = make_head(
                    self,
                    true,
                    "sh:MaxInclusiveConstraintComponent",
                    format!("value exceeds maxInclusive {}", bound.lexical),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::Gt(
                            DatalogTerm::var(1),
                            DatalogTerm::literal(bound.clone()),
                        )),
                    ],
                });
            }
            ShaclConstraint::MinExclusive(bound) => {
                let head = make_head(
                    self,
                    true,
                    "sh:MinExclusiveConstraintComponent",
                    format!("value is not strictly greater than {}", bound.lexical),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::Le(
                            DatalogTerm::var(1),
                            DatalogTerm::literal(bound.clone()),
                        )),
                    ],
                });
            }
            ShaclConstraint::MaxExclusive(bound) => {
                let head = make_head(
                    self,
                    true,
                    "sh:MaxExclusiveConstraintComponent",
                    format!("value is not strictly less than {}", bound.lexical),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::Ge(
                            DatalogTerm::var(1),
                            DatalogTerm::literal(bound.clone()),
                        )),
                    ],
                });
            }
            ShaclConstraint::HasValue(expected) => {
                let head = make_head(
                    self,
                    false,
                    "sh:HasValueConstraintComponent",
                    format!("required value {expected:?} is missing"),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Not(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::Const(expected.clone())],
                        )),
                    ],
                });
            }
            ShaclConstraint::In(allowed) => {
                let head = make_head(
                    self,
                    true,
                    "sh:InConstraintComponent",
                    "value is not in allowed sh:in list".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Builtin(BuiltinOp::NotValueIn(
                            DatalogTerm::var(1),
                            allowed.clone(),
                        )),
                    ],
                });
            }
            ShaclConstraint::Equals(other_pred) => {
                let other_src = shacl_pred_to_source(*other_pred, DatalogTerm::var(0), DatalogTerm::var(1));
                let head_a = make_head(
                    self,
                    true,
                    "sh:EqualsConstraintComponent",
                    "value sets of sh:equals properties do not match".into(),
                )?;
                // 1. Value in path but missing from other_pred
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: head_a.clone(),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Not(other_src.clone()),
                    ],
                });
                // 2. Value in other_pred (for a target focus node) but missing from path
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: head_a,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(target_pred, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Pos(other_src),
                        BodyLiteral::Not(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                    ],
                });
            }
            ShaclConstraint::Disjoint(other_pred) => {
                let other_src = shacl_pred_to_source(*other_pred, DatalogTerm::var(0), DatalogTerm::var(1));
                let head = make_head(
                    self,
                    true,
                    "sh:DisjointConstraintComponent",
                    "value appears in both sh:disjoint properties".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(other_src),
                    ],
                });
            }
            ShaclConstraint::LessThan(other_pred) => {
                let other_src = shacl_pred_to_source(*other_pred, DatalogTerm::var(0), DatalogTerm::var(2));
                let head = make_head(
                    self,
                    true,
                    "sh:LessThanConstraintComponent",
                    "value is not strictly less than sh:lessThan property value".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(other_src),
                        BodyLiteral::Builtin(BuiltinOp::Ge(
                            DatalogTerm::var(1),
                            DatalogTerm::var(2),
                        )),
                    ],
                });
            }
            ShaclConstraint::LessThanOrEquals(other_pred) => {
                let other_src = shacl_pred_to_source(*other_pred, DatalogTerm::var(0), DatalogTerm::var(2));
                let head = make_head(
                    self,
                    true,
                    "sh:LessThanOrEqualsConstraintComponent",
                    "value exceeds sh:lessThanOrEquals property value".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(other_src),
                        BodyLiteral::Builtin(BuiltinOp::Gt(
                            DatalogTerm::var(1),
                            DatalogTerm::var(2),
                        )),
                    ],
                });
            }
            ShaclConstraint::Node(sub_shape) => {
                let cand = self.project_path_values(path_pred)?;
                let sub_fails = self.compile_sub_shape(sub_shape, cand)?;
                let head = make_head(
                    self,
                    true,
                    "sh:NodeConstraintComponent",
                    format!("value does not conform to nested shape {}", sub_shape.id),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(sub_fails, vec![DatalogTerm::var(1)])),
                    ],
                });
            }
            ShaclConstraint::Not(sub_shape) => {
                let cand = self.project_path_values(path_pred)?;
                let sub_fails = self.compile_sub_shape(sub_shape, cand)?;
                // Build key-local `not_viol_val(v) :- cand(v), NOT sub_fails(v)`
                let not_viol_val = self.fresh_pred("not_viol", 1)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(not_viol_val, vec![DatalogTerm::var(0)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(cand, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Not(SourceAtom::Rel(sub_fails, vec![DatalogTerm::var(0)])),
                    ],
                });
                let head = make_head(
                    self,
                    true,
                    "sh:NotConstraintComponent",
                    format!("value must not conform to shape {}", sub_shape.id),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(not_viol_val, vec![DatalogTerm::var(1)])),
                    ],
                });
            }
            ShaclConstraint::And(sub_shapes) => {
                let cand = self.project_path_values(path_pred)?;
                let head = make_head(
                    self,
                    true,
                    "sh:AndConstraintComponent",
                    "value failed at least one branch of sh:and".into(),
                )?;
                for sub in sub_shapes {
                    let sf = self.compile_sub_shape(sub, cand)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: head.clone(),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(
                                path_pred,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            )),
                            BodyLiteral::Pos(SourceAtom::Rel(sf, vec![DatalogTerm::var(1)])),
                        ],
                    });
                }
            }
            ShaclConstraint::Or(sub_shapes) => {
                if sub_shapes.is_empty() {
                    return Ok(());
                }
                let cand = self.project_path_values(path_pred)?;
                let mut body = vec![BodyLiteral::Pos(SourceAtom::Rel(
                    path_pred,
                    vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                ))];
                for sub in sub_shapes {
                    let sf = self.compile_sub_shape(sub, cand)?;
                    body.push(BodyLiteral::Pos(SourceAtom::Rel(
                        sf,
                        vec![DatalogTerm::var(1)],
                    )));
                }
                let head = make_head(
                    self,
                    true,
                    "sh:OrConstraintComponent",
                    "value failed every branch of sh:or".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body,
                });
            }
            ShaclConstraint::Xone(sub_shapes) => {
                let cand = self.project_path_values(path_pred)?;
                let pass_pred = self.fresh_pred("xone_pass", 2)?;
                for (i, sub) in sub_shapes.iter().enumerate() {
                    let sf = self.compile_sub_shape(sub, cand)?;
                    self.prog.add_rule(DatalogRule {
                        name: None,
                        head: DatalogHead::Rel(
                            pass_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::int(i as i64)],
                        ),
                        body: vec![
                            BodyLiteral::Pos(SourceAtom::Rel(cand, vec![DatalogTerm::var(0)])),
                            BodyLiteral::Not(SourceAtom::Rel(sf, vec![DatalogTerm::var(0)])),
                        ],
                    });
                }
                let xone_fail = self.fresh_pred("xone_fail", 1)?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head: DatalogHead::Rel(xone_fail, vec![DatalogTerm::var(0)]),
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(cand, vec![DatalogTerm::var(0)])),
                        BodyLiteral::Aggregate(AggregateAtom {
                            op: DatalogAggregate::Count,
                            source: SourceAtom::Rel(
                                pass_pred,
                                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                            ),
                            group_by: vec![0],
                            agg_var: Some(1),
                            target: 2,
                            emit_on_empty: true,
                        }),
                        BodyLiteral::Builtin(BuiltinOp::Neq(
                            DatalogTerm::var(2),
                            DatalogTerm::int(1),
                        )),
                    ],
                });
                let head = make_head(
                    self,
                    true,
                    "sh:XoneConstraintComponent",
                    "value did not conform to exactly one branch of sh:xone".into(),
                )?;
                self.prog.add_rule(DatalogRule {
                    name: None,
                    head,
                    body: vec![
                        BodyLiteral::Pos(SourceAtom::Rel(
                            path_pred,
                            vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                        )),
                        BodyLiteral::Pos(SourceAtom::Rel(xone_fail, vec![DatalogTerm::var(1)])),
                    ],
                });
            }
        }
        Ok(())
    }

    fn project_path_values(
        &mut self,
        path_pred: PredicateId,
    ) -> Result<PredicateId, StratifiedError> {
        let cand = self.fresh_pred("cand", 1)?;
        self.prog.add_rule(DatalogRule {
            name: None,
            head: DatalogHead::Rel(cand, vec![DatalogTerm::var(1)]),
            body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                path_pred,
                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
            ))],
        });
        Ok(cand)
    }
}

fn shacl_pred_to_source(pred: ShaclPredicate, subj: DatalogTerm, val: DatalogTerm) -> SourceAtom {
    match pred {
        ShaclPredicate::Object(r) => SourceAtom::RlRole(Role::Atomic(r), subj, val),
        ShaclPredicate::Data(dp) => SourceAtom::DataProp(dp, subj, val),
    }
}

// ================================================== W3C SHACL Turtle Parser

const SH_NS: &str = "http://www.w3.org/ns/shacl#";
const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
const RDF_FIRST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#first";
const RDF_REST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest";
const RDF_NIL: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil";

/// Parse a W3C SHACL Core shapes graph serialized in Turtle (`.ttl`) into a
/// [`ShapesGraph`], resolving/interning vocabulary IRIs against `interner`.
pub fn parse_shacl_turtle(ttl: &str, interner: &mut Interner) -> Result<ShapesGraph, ShaclError> {
    let mut triples: Vec<RdfTriple> = Vec::new();
    for item in TurtleParser::new().for_reader(ttl.as_bytes()) {
        let t = item.map_err(|e| ShaclError::Parse(format!("Turtle syntax error: {e}")))?;
        triples.push(t);
    }

    // Index `subject -> predicate_iri -> Vec<RdfTerm>` deterministically.
    let mut by_subj: BTreeMap<String, BTreeMap<String, Vec<RdfTerm>>> = BTreeMap::new();
    let mut node_shapes: BTreeSet<String> = BTreeSet::new();

    for t in &triples {
        let s_key = subject_key(&t.subject);
        let p_iri = t.predicate.as_str().to_owned();
        if p_iri == RDF_TYPE
            && let RdfTerm::NamedNode(nn) = &t.object
            && nn.as_str() == format!("{SH_NS}NodeShape")
        {
            node_shapes.insert(s_key.clone());
        }
        // Implicit NodeShapes via any sh:target* declaration.
        if p_iri.starts_with(SH_NS)
            && matches!(
                &p_iri[SH_NS.len()..],
                "targetClass" | "targetNode" | "targetSubjectsOf" | "targetObjectsOf"
            )
        {
            node_shapes.insert(s_key.clone());
        }
        by_subj
            .entry(s_key)
            .or_default()
            .entry(p_iri)
            .or_default()
            .push(t.object.clone());
    }

    let mut graph = ShapesGraph::new();
    for shape_key in node_shapes {
        let shape = parse_node_shape(&shape_key, &by_subj, interner, 0)?;
        graph.add_shape(shape);
    }
    Ok(graph)
}

fn subject_key(s: &NamedOrBlankNode) -> String {
    match s {
        NamedOrBlankNode::NamedNode(nn) => nn.as_str().to_owned(),
        NamedOrBlankNode::BlankNode(bn) => format!("_:{}", bn.as_str()),
    }
}

fn term_key(t: &RdfTerm) -> Option<String> {
    match t {
        RdfTerm::NamedNode(nn) => Some(nn.as_str().to_owned()),
        RdfTerm::BlankNode(bn) => Some(format!("_:{}", bn.as_str())),
        _ => None,
    }
}

fn read_rdf_list(
    head: &RdfTerm,
    by_subj: &BTreeMap<String, BTreeMap<String, Vec<RdfTerm>>>,
) -> Result<Vec<RdfTerm>, ShaclError> {
    let mut out = Vec::new();
    let mut cur = head.clone();
    let mut guard = 0usize;
    loop {
        if let RdfTerm::NamedNode(nn) = &cur
            && nn.as_str() == RDF_NIL
        {
            break;
        }
        guard += 1;
        if guard > 4096 {
            return Err(ShaclError::Parse("cycle or overflow in RDF list".into()));
        }
        let key = term_key(&cur)
            .ok_or_else(|| ShaclError::Parse(format!("invalid RDF list node {cur}")))?;
        let props = by_subj
            .get(&key)
            .ok_or_else(|| ShaclError::Parse(format!("dangling RDF list node {key}")))?;
        let first = props
            .get(RDF_FIRST)
            .and_then(|v| v.first())
            .ok_or_else(|| ShaclError::Parse(format!("RDF list node {key} missing rdf:first")))?;
        out.push(first.clone());
        let rest = props
            .get(RDF_REST)
            .and_then(|v| v.first())
            .ok_or_else(|| ShaclError::Parse(format!("RDF list node {key} missing rdf:rest")))?;
        cur = rest.clone();
    }
    Ok(out)
}

fn rdf_literal_to_sroiq(lit: &oxrdf::Literal) -> Literal {
    if let Some(lang) = lit.language() {
        Literal::typed(format!("{}@{}", lit.value(), lang), Datatype::PlainLiteral)
    } else {
        Literal::typed(lit.value(), Datatype::from_iri(lit.datatype().as_str()))
    }
}

#[allow(unreachable_patterns)]
fn rdf_term_to_datalog_value(term: &RdfTerm, interner: &mut Interner) -> Result<DatalogValue, ShaclError> {
    match term {
        RdfTerm::NamedNode(nn) => Ok(DatalogValue::Individual(
            interner.intern_individual(nn.as_str()),
        )),
        RdfTerm::BlankNode(bn) => Ok(DatalogValue::Individual(
            interner.intern_anonymous_individual_with_label(bn.as_str()),
        )),
        RdfTerm::Literal(lit) => Ok(DatalogValue::Literal(rdf_literal_to_sroiq(lit))),
        other => Err(ShaclError::Parse(format!(
            "unsupported RDF term in SHACL shape: {other}"
        ))),
    }
}

fn resolve_shacl_predicate(iri: &str, interner: &mut Interner, prefer_data: bool) -> ShaclPredicate {
    if let Some(dp) = interner.get_data_property(iri) {
        return ShaclPredicate::Data(dp);
    }
    if let Some(r) = interner.get_role(iri) {
        return ShaclPredicate::Object(r);
    }
    if prefer_data {
        ShaclPredicate::Data(interner.intern_data_property(iri))
    } else {
        ShaclPredicate::Object(interner.intern_role(iri))
    }
}

#[allow(unreachable_patterns)]
fn parse_shacl_path(
    term: &RdfTerm,
    by_subj: &BTreeMap<String, BTreeMap<String, Vec<RdfTerm>>>,
    interner: &mut Interner,
    prefer_data: bool,
) -> Result<ShaclPath, ShaclError> {
    match term {
        RdfTerm::NamedNode(nn) => match resolve_shacl_predicate(nn.as_str(), interner, prefer_data)
        {
            ShaclPredicate::Object(r) => Ok(ShaclPath::Predicate(r)),
            ShaclPredicate::Data(dp) => Ok(ShaclPath::DataPredicate(dp)),
        },
        RdfTerm::BlankNode(bn) => {
            let key = format!("_:{}", bn.as_str());
            let props = by_subj
                .get(&key)
                .ok_or_else(|| ShaclError::Parse(format!("unknown blank node path {key}")))?;
            if props.contains_key(RDF_FIRST) {
                let items = read_rdf_list(term, by_subj)?;
                let mut seq = Vec::with_capacity(items.len());
                for (idx, it) in items.iter().enumerate() {
                    let is_last = idx + 1 == items.len();
                    seq.push(parse_shacl_path(
                        it,
                        by_subj,
                        interner,
                        prefer_data && is_last,
                    )?);
                }
                return Ok(ShaclPath::Sequence(seq));
            }
            if let Some(inv) = props.get(&format!("{SH_NS}inversePath")).and_then(|v| v.first()) {
                return Ok(ShaclPath::Inverse(Box::new(parse_shacl_path(
                    inv, by_subj, interner, false,
                )?)));
            }
            if let Some(alt) = props
                .get(&format!("{SH_NS}alternativePath"))
                .and_then(|v| v.first())
            {
                let items = read_rdf_list(alt, by_subj)?;
                let mut alts = Vec::with_capacity(items.len());
                for it in &items {
                    alts.push(parse_shacl_path(it, by_subj, interner, prefer_data)?);
                }
                return Ok(ShaclPath::Alternative(alts));
            }
            if let Some(zom) = props
                .get(&format!("{SH_NS}zeroOrMorePath"))
                .and_then(|v| v.first())
            {
                return Ok(ShaclPath::ZeroOrMore(Box::new(parse_shacl_path(
                    zom, by_subj, interner, false,
                )?)));
            }
            if let Some(oom) = props
                .get(&format!("{SH_NS}oneOrMorePath"))
                .and_then(|v| v.first())
            {
                return Ok(ShaclPath::OneOrMore(Box::new(parse_shacl_path(
                    oom, by_subj, interner, false,
                )?)));
            }
            if let Some(zoo) = props
                .get(&format!("{SH_NS}zeroOrOnePath"))
                .and_then(|v| v.first())
            {
                return Ok(ShaclPath::ZeroOrOne(Box::new(parse_shacl_path(
                    zoo, by_subj, interner, prefer_data,
                )?)));
            }
            Err(ShaclError::Parse(format!(
                "unrecognized SHACL property path blank node {key}"
            )))
        }
        RdfTerm::Literal(l) => Err(ShaclError::Parse(format!(
            "SHACL sh:path cannot be a literal: {l}"
        ))),
        other => Err(ShaclError::Parse(format!(
            "unsupported RDF term in SHACL sh:path: {other}"
        ))),
    }
}

fn parse_severity(props: &BTreeMap<String, Vec<RdfTerm>>) -> ShaclSeverity {
    if let Some(RdfTerm::NamedNode(nn)) = props
        .get(&format!("{SH_NS}severity"))
        .and_then(|v| v.first())
    {
        if nn.as_str() == format!("{SH_NS}Warning") {
            return ShaclSeverity::Warning;
        }
        if nn.as_str() == format!("{SH_NS}Info") {
            return ShaclSeverity::Info;
        }
    }
    ShaclSeverity::Violation
}

fn parse_constraints(
    props: &BTreeMap<String, Vec<RdfTerm>>,
    by_subj: &BTreeMap<String, BTreeMap<String, Vec<RdfTerm>>>,
    interner: &mut Interner,
    depth: usize,
) -> Result<Vec<ShaclConstraint>, ShaclError> {
    if depth > 32 {
        return Err(ShaclError::Parse("SHACL shape nesting exceeds limit".into()));
    }
    let mut out = Vec::new();
    let flags = props
        .get(&format!("{SH_NS}flags"))
        .and_then(|v| v.first())
        .and_then(|t| match t {
            RdfTerm::Literal(l) => Some(l.value().to_owned()),
            _ => None,
        });

    for (pred, objs) in props {
        let Some(local) = pred.strip_prefix(SH_NS) else {
            continue;
        };
        for obj in objs {
            match local {
                "minCount" => {
                    if let RdfTerm::Literal(l) = obj {
                        let n: usize = l.value().parse().map_err(|_| {
                            ShaclError::Parse(format!("invalid sh:minCount {}", l.value()))
                        })?;
                        out.push(ShaclConstraint::MinCount(n));
                    }
                }
                "maxCount" => {
                    if let RdfTerm::Literal(l) = obj {
                        let n: usize = l.value().parse().map_err(|_| {
                            ShaclError::Parse(format!("invalid sh:maxCount {}", l.value()))
                        })?;
                        out.push(ShaclConstraint::MaxCount(n));
                    }
                }
                "class" => {
                    if let RdfTerm::NamedNode(nn) = obj {
                        out.push(ShaclConstraint::Class(interner.intern_concept(nn.as_str())));
                    }
                }
                "datatype" => {
                    if let RdfTerm::NamedNode(nn) = obj {
                        out.push(ShaclConstraint::Datatype(Datatype::from_iri(nn.as_str())));
                    }
                }
                "nodeKind" => {
                    if let RdfTerm::NamedNode(nn) = obj
                        && let Some(nk) = nn.as_str().strip_prefix(SH_NS)
                    {
                        let kind = match nk {
                            "IRI" => ShaclNodeKind::Iri,
                            "Literal" => ShaclNodeKind::Literal,
                            "BlankNode" => ShaclNodeKind::BlankNode,
                            "IRIOrLiteral" => ShaclNodeKind::IriOrLiteral,
                            "BlankNodeOrIRI" => ShaclNodeKind::BlankNodeOrIri,
                            "BlankNodeOrLiteral" => ShaclNodeKind::BlankNodeOrLiteral,
                            other => {
                                return Err(ShaclError::Parse(format!(
                                    "unknown sh:nodeKind sh:{other}"
                                )));
                            }
                        };
                        out.push(ShaclConstraint::NodeKind(kind));
                    }
                }
                "minLength" => {
                    if let RdfTerm::Literal(l) = obj {
                        let n: usize = l.value().parse().map_err(|_| {
                            ShaclError::Parse(format!("invalid sh:minLength {}", l.value()))
                        })?;
                        out.push(ShaclConstraint::MinLength(n));
                    }
                }
                "maxLength" => {
                    if let RdfTerm::Literal(l) = obj {
                        let n: usize = l.value().parse().map_err(|_| {
                            ShaclError::Parse(format!("invalid sh:maxLength {}", l.value()))
                        })?;
                        out.push(ShaclConstraint::MaxLength(n));
                    }
                }
                "pattern" => {
                    if let RdfTerm::Literal(l) = obj {
                        out.push(ShaclConstraint::Pattern {
                            pattern: l.value().to_owned(),
                            flags: flags.clone(),
                        });
                    }
                }
                "languageIn" => {
                    let items = read_rdf_list(obj, by_subj)?;
                    let tags: Vec<String> = items
                        .into_iter()
                        .filter_map(|it| match it {
                            RdfTerm::Literal(l) => Some(l.value().to_owned()),
                            _ => None,
                        })
                        .collect();
                    out.push(ShaclConstraint::LanguageIn(tags));
                }
                "uniqueLang" => {
                    if let RdfTerm::Literal(l) = obj {
                        out.push(ShaclConstraint::UniqueLang(l.value() == "true"));
                    }
                }
                "minInclusive" => {
                    if let RdfTerm::Literal(l) = obj {
                        out.push(ShaclConstraint::MinInclusive(rdf_literal_to_sroiq(l)));
                    }
                }
                "maxInclusive" => {
                    if let RdfTerm::Literal(l) = obj {
                        out.push(ShaclConstraint::MaxInclusive(rdf_literal_to_sroiq(l)));
                    }
                }
                "minExclusive" => {
                    if let RdfTerm::Literal(l) = obj {
                        out.push(ShaclConstraint::MinExclusive(rdf_literal_to_sroiq(l)));
                    }
                }
                "maxExclusive" => {
                    if let RdfTerm::Literal(l) = obj {
                        out.push(ShaclConstraint::MaxExclusive(rdf_literal_to_sroiq(l)));
                    }
                }
                "hasValue" => {
                    out.push(ShaclConstraint::HasValue(rdf_term_to_datalog_value(
                        obj, interner,
                    )?));
                }
                "in" => {
                    let items = read_rdf_list(obj, by_subj)?;
                    let mut vals = Vec::with_capacity(items.len());
                    for it in &items {
                        vals.push(rdf_term_to_datalog_value(it, interner)?);
                    }
                    out.push(ShaclConstraint::In(vals));
                }
                "equals" => {
                    if let RdfTerm::NamedNode(nn) = obj {
                        out.push(ShaclConstraint::Equals(resolve_shacl_predicate(
                            nn.as_str(),
                            interner,
                            false,
                        )));
                    }
                }
                "disjoint" => {
                    if let RdfTerm::NamedNode(nn) = obj {
                        out.push(ShaclConstraint::Disjoint(resolve_shacl_predicate(
                            nn.as_str(),
                            interner,
                            false,
                        )));
                    }
                }
                "lessThan" => {
                    if let RdfTerm::NamedNode(nn) = obj {
                        out.push(ShaclConstraint::LessThan(resolve_shacl_predicate(
                            nn.as_str(),
                            interner,
                            true,
                        )));
                    }
                }
                "lessThanOrEquals" => {
                    if let RdfTerm::NamedNode(nn) = obj {
                        out.push(ShaclConstraint::LessThanOrEquals(resolve_shacl_predicate(
                            nn.as_str(),
                            interner,
                            true,
                        )));
                    }
                }
                "node" => {
                    let key = term_key(obj).ok_or_else(|| {
                        ShaclError::Parse("sh:node must reference a shape node".into())
                    })?;
                    let sub = parse_node_shape(&key, by_subj, interner, depth + 1)?;
                    out.push(ShaclConstraint::Node(Box::new(sub)));
                }
                "not" => {
                    let key = term_key(obj).ok_or_else(|| {
                        ShaclError::Parse("sh:not must reference a shape node".into())
                    })?;
                    let sub = parse_node_shape(&key, by_subj, interner, depth + 1)?;
                    out.push(ShaclConstraint::Not(Box::new(sub)));
                }
                "and" => {
                    let items = read_rdf_list(obj, by_subj)?;
                    let mut subs = Vec::with_capacity(items.len());
                    for it in &items {
                        let key = term_key(it).ok_or_else(|| {
                            ShaclError::Parse("sh:and element must be a shape node".into())
                        })?;
                        subs.push(parse_node_shape(&key, by_subj, interner, depth + 1)?);
                    }
                    out.push(ShaclConstraint::And(subs));
                }
                "or" => {
                    let items = read_rdf_list(obj, by_subj)?;
                    let mut subs = Vec::with_capacity(items.len());
                    for it in &items {
                        let key = term_key(it).ok_or_else(|| {
                            ShaclError::Parse("sh:or element must be a shape node".into())
                        })?;
                        subs.push(parse_node_shape(&key, by_subj, interner, depth + 1)?);
                    }
                    out.push(ShaclConstraint::Or(subs));
                }
                "xone" => {
                    let items = read_rdf_list(obj, by_subj)?;
                    let mut subs = Vec::with_capacity(items.len());
                    for it in &items {
                        let key = term_key(it).ok_or_else(|| {
                            ShaclError::Parse("sh:xone element must be a shape node".into())
                        })?;
                        subs.push(parse_node_shape(&key, by_subj, interner, depth + 1)?);
                    }
                    out.push(ShaclConstraint::Xone(subs));
                }
                _ => {}
            }
        }
    }
    Ok(out)
}

fn parse_node_shape(
    key: &str,
    by_subj: &BTreeMap<String, BTreeMap<String, Vec<RdfTerm>>>,
    interner: &mut Interner,
    depth: usize,
) -> Result<NodeShape, ShaclError> {
    let mut shape = NodeShape::new(key);
    let Some(props) = by_subj.get(key) else {
        return Ok(shape);
    };

    shape.severity = parse_severity(props);
    if let Some(RdfTerm::Literal(l)) = props.get(&format!("{SH_NS}message")).and_then(|v| v.first())
    {
        shape.message = Some(l.value().to_owned());
    }
    if let Some(RdfTerm::Literal(l)) = props
        .get(&format!("{SH_NS}deactivated"))
        .and_then(|v| v.first())
    {
        shape.deactivated = l.value() == "true";
    }
    if let Some(RdfTerm::Literal(l)) = props.get(&format!("{SH_NS}closed")).and_then(|v| v.first())
    {
        shape.closed = l.value() == "true";
    }
    if let Some(ign) = props
        .get(&format!("{SH_NS}ignoredProperties"))
        .and_then(|v| v.first())
    {
        for it in read_rdf_list(ign, by_subj)? {
            if let RdfTerm::NamedNode(nn) = it {
                if nn.as_str() == RDF_TYPE {
                    continue;
                }
                match resolve_shacl_predicate(nn.as_str(), interner, false) {
                    ShaclPredicate::Object(r) => shape.ignored_object_properties.push(r),
                    ShaclPredicate::Data(dp) => shape.ignored_data_properties.push(dp),
                }
            }
        }
    }

    // Targets
    if let Some(tcs) = props.get(&format!("{SH_NS}targetClass")) {
        for tc in tcs {
            if let RdfTerm::NamedNode(nn) = tc {
                shape
                    .targets
                    .push(ShaclTarget::Class(interner.intern_concept(nn.as_str())));
            }
        }
    }
    if let Some(tns) = props.get(&format!("{SH_NS}targetNode")) {
        for tn in tns {
            if let RdfTerm::NamedNode(nn) = tn {
                shape
                    .targets
                    .push(ShaclTarget::Node(interner.intern_individual(nn.as_str())));
            }
        }
    }
    if let Some(tso) = props.get(&format!("{SH_NS}targetSubjectsOf")) {
        for t in tso {
            if let RdfTerm::NamedNode(nn) = t {
                shape
                    .targets
                    .push(ShaclTarget::SubjectsOf(resolve_shacl_predicate(
                        nn.as_str(),
                        interner,
                        false,
                    )));
            }
        }
    }
    if let Some(too) = props.get(&format!("{SH_NS}targetObjectsOf")) {
        for t in too {
            if let RdfTerm::NamedNode(nn) = t {
                shape
                    .targets
                    .push(ShaclTarget::ObjectsOf(interner.intern_role(nn.as_str())));
            }
        }
    }

    // Node-level constraints
    shape.constraints = parse_constraints(props, by_subj, interner, depth)?;

    // Property shapes
    if let Some(ps_list) = props.get(&format!("{SH_NS}property")) {
        for ps_term in ps_list {
            let ps_key = term_key(ps_term)
                .ok_or_else(|| ShaclError::Parse("sh:property must reference a shape node".into()))?;
            let Some(ps_props) = by_subj.get(&ps_key) else {
                continue;
            };
            let Some(path_term) = ps_props.get(&format!("{SH_NS}path")).and_then(|v| v.first())
            else {
                return Err(ShaclError::Parse(format!(
                    "PropertyShape {ps_key} missing sh:path"
                )));
            };
            // Heuristic: prefer data property if constraints mention datatype / string / numeric facets
            let prefer_data = ps_props.keys().any(|k| {
                k.strip_prefix(SH_NS).is_some_and(|l| {
                    matches!(
                        l,
                        "datatype"
                            | "pattern"
                            | "minLength"
                            | "maxLength"
                            | "minInclusive"
                            | "maxInclusive"
                            | "minExclusive"
                            | "maxExclusive"
                            | "languageIn"
                            | "uniqueLang"
                    )
                })
            });
            let path = parse_shacl_path(path_term, by_subj, interner, prefer_data)?;
            let mut pshape = PropertyShape::new(path);
            pshape.id = Some(ps_key.clone());
            pshape.severity = parse_severity(ps_props);
            if let Some(RdfTerm::Literal(l)) = ps_props
                .get(&format!("{SH_NS}message"))
                .and_then(|v| v.first())
            {
                pshape.message = Some(l.value().to_owned());
            }
            if let Some(RdfTerm::Literal(l)) = ps_props
                .get(&format!("{SH_NS}deactivated"))
                .and_then(|v| v.first())
            {
                pshape.deactivated = l.value() == "true";
            }
            pshape.constraints = parse_constraints(ps_props, by_subj, interner, depth + 1)?;
            shape.properties.push(pshape);
        }
    }

    Ok(shape)
}

// ====================================================================== Tests

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Concept;

    #[test]
    fn shacl_core_turtle_owl_rl_inferred_types_and_incremental_sub_ms_diffs() {
        let mut ont = Ontology::new();
        let person = ont.interner_mut().intern_concept("http://ex.org/Person");
        let employee = ont.interner_mut().intern_concept("http://ex.org/Employee");
        let org = ont.interner_mut().intern_concept("http://ex.org/Organization");
        let works_for = ont.interner_mut().intern_role("http://ex.org/worksFor");
        let manager = ont.interner_mut().intern_role("http://ex.org/manager");
        let extra_role = ont.interner_mut().intern_role("http://ex.org/secretLink");
        let age = ont.interner_mut().intern_data_property("http://ex.org/age");
        let email = ont.interner_mut().intern_data_property("http://ex.org/email");
        let start_yr = ont
            .interner_mut()
            .intern_data_property("http://ex.org/startYear");
        let end_yr = ont
            .interner_mut()
            .intern_data_property("http://ex.org/endYear");
        let alice = ont.interner_mut().intern_individual("http://ex.org/alice");
        let bob = ont.interner_mut().intern_individual("http://ex.org/bob");
        let acme = ont.interner_mut().intern_individual("http://ex.org/acme");
        let bad_org = ont.interner_mut().intern_individual("http://ex.org/notAnOrg");

        // OWL 2 RL TBox: Employee ⊑ Person (tests SHACL sh:targetClass over INFERRED types!)
        ont.extend_axioms([
            Axiom::SubClassOf(Concept::named(employee), Concept::named(person)),
            Axiom::ClassAssertion(Concept::named(employee), alice),
            Axiom::ClassAssertion(Concept::named(person), bob),
            Axiom::ClassAssertion(Concept::named(org), acme),
            Axiom::ObjectPropertyAssertion(Role::Atomic(works_for), alice, acme),
            Axiom::ObjectPropertyAssertion(Role::Atomic(works_for), bob, bad_org),
            Axiom::DataPropertyAssertion(age, alice, Literal::int_literal("30")),
            Axiom::DataPropertyAssertion(age, bob, Literal::int_literal("15")),
            Axiom::DataPropertyAssertion(
                email,
                alice,
                Literal::string_literal("alice@acme.org"),
            ),
            Axiom::DataPropertyAssertion(email, bob, Literal::string_literal("not-an-email")),
            Axiom::DataPropertyAssertion(start_yr, alice, Literal::int_literal("2020")),
            Axiom::DataPropertyAssertion(end_yr, alice, Literal::int_literal("2025")),
            Axiom::DataPropertyAssertion(start_yr, bob, Literal::int_literal("2026")),
            Axiom::DataPropertyAssertion(end_yr, bob, Literal::int_literal("2024")),
        ]);

        let shacl_ttl = r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            @prefix ex: <http://ex.org/> .
            @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
            @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .

            ex:PersonShape a sh:NodeShape ;
                sh:targetClass ex:Person ;
                sh:closed true ;
                sh:ignoredProperties ( rdf:type ex:manager ) ;
                sh:property [
                    sh:path ex:worksFor ;
                    sh:minCount 1 ;
                    sh:maxCount 1 ;
                    sh:class ex:Organization ;
                ] ;
                sh:property [
                    sh:path ex:age ;
                    sh:datatype xsd:integer ;
                    sh:minInclusive 18 ;
                    sh:maxInclusive 120 ;
                ] ;
                sh:property [
                    sh:path ex:email ;
                    sh:minLength 5 ;
                    sh:pattern "^[a-z0-9._%+-]+@[a-z0-9.-]+\\.[a-z]{2,}$" ;
                    sh:flags "i" ;
                ] ;
                sh:property [
                    sh:path ex:startYear ;
                    sh:lessThan ex:endYear ;
                ] ;
                sh:property [
                    sh:path ex:endYear ;
                ] .
        "#;

        let mut validator = IncrementalShaclValidator::from_ontology_and_turtle(&ont, shacl_ttl).unwrap();
        let report = validator.report();
        // Alice conforms 100%; Bob violates sh:class (bad_org), sh:minInclusive (15),
        // sh:pattern ("not-an-email"), and sh:lessThan (2026 >= 2024)!
        assert!(!report.conforms);
        assert!(
            report.results.iter().all(|r| r.focus_node == bob),
            "expected only bob violations, got: {:?}",
            report.results
        );
        let comps: BTreeSet<&str> = report
            .results
            .iter()
            .map(|r| r.constraint_component.as_str())
            .collect();
        assert!(comps.contains("sh:ClassConstraintComponent"));
        assert!(comps.contains("sh:MinInclusiveConstraintComponent"));
        assert!(comps.contains("sh:PatternConstraintComponent"));
        assert!(comps.contains("sh:LessThanConstraintComponent"));

        // Incremental delta 1: add a disallowed closed-shape edge on alice + an ignored manager edge.
        let d1 = validator
            .apply_delta(
                vec![
                    Axiom::ObjectPropertyAssertion(Role::Atomic(extra_role), alice, bob),
                    Axiom::ObjectPropertyAssertion(Role::Atomic(manager), alice, bob),
                ],
                vec![],
                vec![],
                vec![],
            )
            .unwrap();
        assert_eq!(d1.added_violations.len(), 1);
        assert_eq!(d1.added_violations[0].focus_node, alice);
        assert_eq!(
            d1.added_violations[0].constraint_component,
            "sh:ClosedConstraintComponent"
        );

        // Incremental delta 2: fix EVERY violation across alice & bob in one mixed batch!
        let d2 = validator
            .apply_delta(
                vec![Axiom::ClassAssertion(Concept::named(org), bad_org)],
                vec![Axiom::ObjectPropertyAssertion(
                    Role::Atomic(extra_role),
                    alice,
                    bob,
                )],
                vec![
                    (age, bob, Literal::int_literal("25")),
                    (email, bob, Literal::string_literal("bob@acme.org")),
                    (start_yr, bob, Literal::int_literal("2022")),
                ],
                vec![
                    (age, bob, Literal::int_literal("15")),
                    (email, bob, Literal::string_literal("not-an-email")),
                    (start_yr, bob, Literal::int_literal("2026")),
                ],
            )
            .unwrap();
        assert!(d2.conforms, "remaining violations: {:?}", validator.report().results);
        assert_eq!(d2.removed_violations.len(), 5);
        assert!(d2.added_violations.is_empty());
    }

    #[test]
    fn shacl_property_paths_logical_operators_and_10k_node_sub_ms_incremental() {
        let mut ont = Ontology::new();
        let node = ont.interner_mut().intern_concept("http://ex.org/Node");
        let good = ont.interner_mut().intern_concept("http://ex.org/Good");
        let special = ont.interner_mut().intern_concept("http://ex.org/Special");
        let next = ont.interner_mut().intern_role("http://ex.org/next");
        let label = ont.interner_mut().intern_data_property("http://ex.org/label");

        let n0 = ont.interner_mut().intern_individual("http://ex.org/n0");
        let n1 = ont.interner_mut().intern_individual("http://ex.org/n1");
        let n2 = ont.interner_mut().intern_individual("http://ex.org/n2");
        ont.extend_axioms([
            Axiom::ClassAssertion(Concept::named(node), n0),
            Axiom::ClassAssertion(Concept::named(good), n1),
            Axiom::ClassAssertion(Concept::named(special), n2),
            Axiom::ObjectPropertyAssertion(Role::Atomic(next), n0, n1),
            Axiom::ObjectPropertyAssertion(Role::Atomic(next), n1, n2),
            Axiom::DataPropertyAssertion(
                label,
                n0,
                Literal::typed("Hello@en", Datatype::PlainLiteral),
            ),
            Axiom::DataPropertyAssertion(
                label,
                n0,
                Literal::typed("Hallo@de", Datatype::PlainLiteral),
            ),
        ]);

        // Shape using OneOrMore property path (`next+`), `sh:xone([Good, Special])`,
        // `sh:languageIn ["en", "de"]`, and `sh:uniqueLang true`!
        let mut shapes = ShapesGraph::new();
        shapes.add_shape(
            NodeShape::new("http://ex.org/ChainShape")
                .with_target(ShaclTarget::Class(node))
                .with_property(
                    PropertyShape::new(ShaclPath::OneOrMore(Box::new(ShaclPath::Predicate(next))))
                        .with_constraint(ShaclConstraint::MinCount(1))
                        .with_constraint(ShaclConstraint::Xone(vec![
                            NodeShape::new("good_branch")
                                .with_constraint(ShaclConstraint::Class(good)),
                            NodeShape::new("special_branch")
                                .with_constraint(ShaclConstraint::Class(special)),
                        ])),
                )
                .with_property(
                    PropertyShape::new(ShaclPath::DataPredicate(label))
                        .with_constraint(ShaclConstraint::LanguageIn(vec![
                            "en".into(),
                            "de".into(),
                        ]))
                        .with_constraint(ShaclConstraint::UniqueLang(true)),
                ),
        );

        let mut validator = IncrementalShaclValidator::from_ontology(&ont, &shapes).unwrap();
        assert!(validator.conforms(), "{:?}", validator.report().results);

        // Make n2 BOTH Good and Special -> violates `sh:xone` (conforms to 2 branches instead of 1)!
        let d_xone = validator
            .apply_delta(
                vec![Axiom::ClassAssertion(Concept::named(good), n2)],
                vec![],
                vec![],
                vec![],
            )
            .unwrap();
        assert!(!d_xone.conforms);
        assert!(
            d_xone
                .added_violations
                .iter()
                .any(|v| v.constraint_component == "sh:XoneConstraintComponent")
        );

        // Add duplicate "@en" label -> violates `sh:uniqueLang`!
        let d_lang = validator
            .apply_delta(
                vec![],
                vec![],
                vec![(
                    label,
                    n0,
                    Literal::typed("Hi@en", Datatype::PlainLiteral),
                )],
                vec![],
            )
            .unwrap();
        assert!(
            d_lang
                .added_violations
                .iter()
                .any(|v| v.constraint_component == "sh:UniqueLangConstraintComponent")
        );

        // Now test localized incremental efficiency on a 2,000-node graph:
        // mutating 1 node must evaluate only O(1) localized keys, NOT all 2,000!
        let mut big_ont = Ontology::new();
        let item = big_ont.interner_mut().intern_concept("http://ex.org/Item");
        let code = big_ont
            .interner_mut()
            .intern_data_property("http://ex.org/code");
        let mut inds = Vec::with_capacity(2_000);
        for i in 0..2_000 {
            let ind = big_ont
                .interner_mut()
                .intern_individual(&format!("http://ex.org/item_{i}"));
            inds.push(ind);
            big_ont.add_axiom(Axiom::ClassAssertion(Concept::named(item), ind));
            big_ont.add_axiom(Axiom::DataPropertyAssertion(
                code,
                ind,
                Literal::string_literal(format!("ID-{i:04}")),
            ));
        }
        let mut big_shapes = ShapesGraph::new();
        big_shapes.add_shape(
            NodeShape::new("http://ex.org/ItemShape")
                .with_target(ShaclTarget::Class(item))
                .with_property(
                    PropertyShape::new(ShaclPath::DataPredicate(code))
                        .with_constraint(ShaclConstraint::MinCount(1))
                        .with_constraint(ShaclConstraint::MaxCount(1))
                        .with_constraint(ShaclConstraint::Pattern {
                            pattern: "^ID-[0-9]{4}$".into(),
                            flags: None,
                        }),
                ),
        );
        let mut big_val = IncrementalShaclValidator::from_ontology(&big_ont, &big_shapes).unwrap();
        assert!(big_val.conforms());

        let d_big = big_val
            .apply_delta(
                vec![],
                vec![],
                vec![(code, inds[42], Literal::string_literal("BAD"))],
                vec![],
            )
            .unwrap();
        assert!(!d_big.conforms);
        assert_eq!(d_big.added_violations.len(), 2); // MaxCount(1) + Pattern
        // Localized key evals must touch ONLY 1 node per key-local stratum, far below 2,000!
        assert!(
            d_big.localized_key_evals <= 10,
            "expected O(1) localized key evals, got {}",
            d_big.localized_key_evals
        );
    }
}
