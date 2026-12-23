//! RDF/XML and Turtle loader for OWL ontologies (Phase 9).
//!
//! Wires the `oxrdfxml` and `oxttl` crates
//! into selected OWL 2 RDF graph mappings, including class expressions
//! represented by blank-node restrictions, Boolean expressions and lists.
//! The mappings below are implemented; this is not a complete RDF-to-OWL
//! structural mapping.
//!
//! # Recognised patterns
//!
//! Declarations:
//! - `s rdf:type owl:Class` — declare named class.
//! - `s rdf:type owl:ObjectProperty` — declare object property.
//! - `s rdf:type owl:DatatypeProperty` — declare data property.
//! - `s rdf:type owl:NamedIndividual` — declare individual.
//!
//! Class axioms:
//! - `C rdfs:subClassOf D` — `SubClassOf(C, D)`, resolving both
//!   named/built-in operands and anonymous class expressions.
//! - `C owl:equivalentClass D` — `EquivalentClasses([C, D])`.
//! - `C owl:disjointWith D` — `DisjointClasses([C, D])`.
//!
//! Property axioms:
//! - `R rdfs:subPropertyOf S` — `SubObjectPropertyOf(R, S)` when
//!   both are object properties; `SubDataPropertyOf` for data.
//! - `R rdfs:domain C` — `ObjectPropertyDomain(R, C)`
//!   / `DataPropertyDomain(R, C)`.
//! - `R rdfs:range C` — same shape, range bucket.
//! - `R owl:inverseOf S` — `InverseObjectProperties(R, S)`.
//! - `R owl:equivalentProperty S` — `EquivalentObjectProperties` /
//!   `EquivalentDataProperties`.
//!
//! Role characteristics (subject is the role):
//! - `rdf:type owl:TransitiveProperty` → TransitiveObjectProperty.
//! - `owl:SymmetricProperty`, `owl:AsymmetricProperty`,
//!   `owl:ReflexiveProperty`, `owl:IrreflexiveProperty`,
//!   `owl:FunctionalProperty`, `owl:InverseFunctionalProperty`.
//!
//! ABox:
//! - `s P o` (P known object property, s/o named) →
//!   `ObjectPropertyAssertion`.
//! - `s P "lit"^^<dt>` (P known data property) →
//!   `DataPropertyAssertion`.
//! - `s rdf:type C` → `ClassAssertion`, including named/blank subjects,
//!   Top/Bottom and resolved anonymous class expressions. Blank subjects
//!   retain their document-local labels and anonymous identity, including
//!   for OWL keys.
//!
//! # Remaining mapping limits
//!
//! Blank individuals in property/equality assertions and anonymous subjects
//! of other schema axioms are not fully mapped. Class assertions with unresolved
//! expressions return `UnsupportedShape`; other unsupported RDF shapes can
//! still be ignored by the older mapping paths. Full source preservation
//! must be established by the official conformance corpus, not inferred from
//! successful parsing. Annotations are not emitted as logical axioms.

use oxrdf::{NamedNode, NamedOrBlankNode, Term, Triple};
use oxrdfxml::RdfXmlParser;
use oxttl::TurtleParser;
use sroiq_syntax::{
    Axiom, Concept, IndividualName, Ontology, Role,
    datatype::{Datatype, Literal as DataLiteral},
};
use sroiq_syntax::{FxMap as HashMap, FxSet as HashSet};
use std::fmt;

const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
const RDFS_SUBCLASSOF: &str = "http://www.w3.org/2000/01/rdf-schema#subClassOf";
const RDFS_SUBPROPERTYOF: &str = "http://www.w3.org/2000/01/rdf-schema#subPropertyOf";
const RDFS_DOMAIN: &str = "http://www.w3.org/2000/01/rdf-schema#domain";
const RDFS_RANGE: &str = "http://www.w3.org/2000/01/rdf-schema#range";
const RDFS_LABEL: &str = "http://www.w3.org/2000/01/rdf-schema#label";
const RDFS_COMMENT: &str = "http://www.w3.org/2000/01/rdf-schema#comment";
const RDFS_SEE_ALSO: &str = "http://www.w3.org/2000/01/rdf-schema#seeAlso";
const RDFS_IS_DEFINED_BY: &str = "http://www.w3.org/2000/01/rdf-schema#isDefinedBy";

const OWL_CLASS: &str = "http://www.w3.org/2002/07/owl#Class";
const OWL_OBJECT_PROPERTY: &str = "http://www.w3.org/2002/07/owl#ObjectProperty";
const OWL_DATATYPE_PROPERTY: &str = "http://www.w3.org/2002/07/owl#DatatypeProperty";
const OWL_ANNOTATION_PROPERTY: &str = "http://www.w3.org/2002/07/owl#AnnotationProperty";
const OWL_NAMED_INDIVIDUAL: &str = "http://www.w3.org/2002/07/owl#NamedIndividual";
const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

const OWL_EQUIVALENT_CLASS: &str = "http://www.w3.org/2002/07/owl#equivalentClass";
const OWL_DISJOINT_WITH: &str = "http://www.w3.org/2002/07/owl#disjointWith";
const OWL_EQUIVALENT_PROPERTY: &str = "http://www.w3.org/2002/07/owl#equivalentProperty";
const OWL_INVERSE_OF: &str = "http://www.w3.org/2002/07/owl#inverseOf";
const OWL_SAME_AS: &str = "http://www.w3.org/2002/07/owl#sameAs";
const OWL_DIFFERENT_FROM: &str = "http://www.w3.org/2002/07/owl#differentFrom";
const OWL_VERSION_INFO: &str = "http://www.w3.org/2002/07/owl#versionInfo";
const OWL_PRIOR_VERSION: &str = "http://www.w3.org/2002/07/owl#priorVersion";
const OWL_BACKWARD_COMPATIBLE_WITH: &str = "http://www.w3.org/2002/07/owl#backwardCompatibleWith";
const OWL_INCOMPATIBLE_WITH: &str = "http://www.w3.org/2002/07/owl#incompatibleWith";
const OWL_DEPRECATED: &str = "http://www.w3.org/2002/07/owl#deprecated";

const OWL_TRANSITIVE: &str = "http://www.w3.org/2002/07/owl#TransitiveProperty";
const OWL_SYMMETRIC: &str = "http://www.w3.org/2002/07/owl#SymmetricProperty";
const OWL_ASYMMETRIC: &str = "http://www.w3.org/2002/07/owl#AsymmetricProperty";
const OWL_REFLEXIVE: &str = "http://www.w3.org/2002/07/owl#ReflexiveProperty";
const OWL_IRREFLEXIVE: &str = "http://www.w3.org/2002/07/owl#IrreflexiveProperty";
const OWL_FUNCTIONAL: &str = "http://www.w3.org/2002/07/owl#FunctionalProperty";
const OWL_INVERSE_FUNCTIONAL: &str = "http://www.w3.org/2002/07/owl#InverseFunctionalProperty";

// Blank-node anonymous class expressions (Phase 9 follow-up).
const OWL_RESTRICTION: &str = "http://www.w3.org/2002/07/owl#Restriction";
const OWL_ON_PROPERTY: &str = "http://www.w3.org/2002/07/owl#onProperty";
const OWL_ON_CLASS: &str = "http://www.w3.org/2002/07/owl#onClass";
const OWL_SOME_VALUES_FROM: &str = "http://www.w3.org/2002/07/owl#someValuesFrom";
const OWL_ALL_VALUES_FROM: &str = "http://www.w3.org/2002/07/owl#allValuesFrom";
const OWL_HAS_VALUE: &str = "http://www.w3.org/2002/07/owl#hasValue";
const OWL_MIN_CARDINALITY: &str = "http://www.w3.org/2002/07/owl#minCardinality";
const OWL_MAX_CARDINALITY: &str = "http://www.w3.org/2002/07/owl#maxCardinality";
const OWL_CARDINALITY: &str = "http://www.w3.org/2002/07/owl#cardinality";
const OWL_MIN_QUALIFIED_CARDINALITY: &str = "http://www.w3.org/2002/07/owl#minQualifiedCardinality";
const OWL_MAX_QUALIFIED_CARDINALITY: &str = "http://www.w3.org/2002/07/owl#maxQualifiedCardinality";
const OWL_QUALIFIED_CARDINALITY: &str = "http://www.w3.org/2002/07/owl#qualifiedCardinality";
const OWL_INTERSECTION_OF: &str = "http://www.w3.org/2002/07/owl#intersectionOf";
const OWL_UNION_OF: &str = "http://www.w3.org/2002/07/owl#unionOf";
const OWL_COMPLEMENT_OF: &str = "http://www.w3.org/2002/07/owl#complementOf";
const OWL_ONE_OF: &str = "http://www.w3.org/2002/07/owl#oneOf";
const OWL_HAS_SELF: &str = "http://www.w3.org/2002/07/owl#hasSelf";
const OWL_PROPERTY_CHAIN_AXIOM: &str = "http://www.w3.org/2002/07/owl#propertyChainAxiom";
const OWL_HAS_KEY: &str = "http://www.w3.org/2002/07/owl#hasKey";
const OWL_IMPORTS: &str = "http://www.w3.org/2002/07/owl#imports";
const OWL_NEGATIVE_PROPERTY_ASSERTION: &str =
    "http://www.w3.org/2002/07/owl#NegativePropertyAssertion";
const OWL_SOURCE_INDIVIDUAL: &str = "http://www.w3.org/2002/07/owl#sourceIndividual";
const OWL_ASSERTION_PROPERTY: &str = "http://www.w3.org/2002/07/owl#assertionProperty";
const OWL_TARGET_INDIVIDUAL: &str = "http://www.w3.org/2002/07/owl#targetIndividual";
const OWL_TARGET_VALUE: &str = "http://www.w3.org/2002/07/owl#targetValue";
const OWL_ALL_DISJOINT_CLASSES: &str = "http://www.w3.org/2002/07/owl#AllDisjointClasses";
const OWL_ALL_DIFFERENT: &str = "http://www.w3.org/2002/07/owl#AllDifferent";
const OWL_MEMBERS: &str = "http://www.w3.org/2002/07/owl#members";
const OWL_DISTINCT_MEMBERS: &str = "http://www.w3.org/2002/07/owl#distinctMembers";
const RDF_FIRST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#first";
const RDF_REST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest";
const RDF_NIL: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil";

#[derive(Debug)]
pub enum RdfLoadError {
    Parse(String),
    UnsupportedShape(String),
}

impl fmt::Display for RdfLoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(s) => write!(f, "RDF parse error: {s}"),
            Self::UnsupportedShape(s) => write!(f, "unsupported RDF shape: {s}"),
        }
    }
}

impl std::error::Error for RdfLoadError {}

/// Parse an OWL ontology from RDF/XML bytes.
pub fn parse_rdfxml(bytes: &[u8]) -> Result<Ontology, RdfLoadError> {
    parse_rdfxml_reader(std::io::Cursor::new(bytes))
}

/// Stream-parse an OWL ontology from an RDF/XML [`std::io::BufRead`] reader
/// without loading the raw XML file into memory.
pub fn parse_rdfxml_reader<R: std::io::BufRead>(reader: R) -> Result<Ontology, RdfLoadError> {
    let mut triples: Vec<Triple> = Vec::new();
    for triple in RdfXmlParser::new().for_reader(reader) {
        let triple = triple.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        triples.push(triple);
    }
    triples_to_ontology(triples)
}

/// Parse an OWL ontology from Turtle bytes.
pub fn parse_turtle(bytes: &[u8]) -> Result<Ontology, RdfLoadError> {
    parse_turtle_reader(std::io::Cursor::new(bytes))
}

/// Stream-parse an OWL ontology from a Turtle [`std::io::BufRead`] reader
/// without loading the raw Turtle file into memory.
pub fn parse_turtle_reader<R: std::io::BufRead>(reader: R) -> Result<Ontology, RdfLoadError> {
    let mut triples: Vec<Triple> = Vec::new();
    for quad in TurtleParser::new().for_reader(reader) {
        let triple = quad.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        triples.push(triple);
    }
    triples_to_ontology(triples)
}

/// Convenience entry: detect format from a file extension and dispatch via
/// streaming [`std::io::BufReader`].
/// `.rdf` / `.owl` / `.xml` route to RDF/XML; `.ttl` to Turtle.
/// Anything else returns an error.
pub fn load_path(path: &std::path::Path) -> Result<Ontology, RdfLoadError> {
    let file =
        std::fs::File::open(path).map_err(|e| RdfLoadError::Parse(format!("read failed: {e}")))?;
    let reader = std::io::BufReader::with_capacity(256 * 1024, file);
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    match ext.as_str() {
        "rdf" | "owl" | "xml" => parse_rdfxml_reader(reader),
        "ttl" | "turtle" => parse_turtle_reader(reader),
        other => Err(RdfLoadError::Parse(format!(
            "unrecognised extension: {other}"
        ))),
    }
}

/// Map a vector of triples to an `Ontology`. Three indexes are
/// built up front: entity classifications (which IRIs are classes
/// vs properties vs individuals), per-blank-node triples (so we can
/// walk anonymous class expressions), and the named-individual flag
/// for ABox disambiguation.
fn triples_to_ontology(triples: Vec<Triple>) -> Result<Ontology, RdfLoadError> {
    let state = RdfState::from_triples(&triples);
    let mut o = Ontology::new();
    let mut blank_individuals = HashMap::default();
    for triple in &triples {
        if !state.emit_class_assertion(triple, &mut o, &mut blank_individuals)?
            && !state.emit_binary_class_axiom(triple, &mut o)?
            && !state.emit_named_class_definition(triple, &mut o)?
        {
            state.emit_axiom(triple, &mut o, &mut blank_individuals);
        }
    }
    state.emit_blank_node_axioms(&mut o);
    Ok(o)
}

/// Indexed view over a triple set. Holds entity classifications
/// (Pass 1) and a per-blank-node triple bucket so the class-
/// expression resolver can walk anonymous restrictions /
/// intersections / unions / oneOf without re-scanning the full
/// triple list.
struct RdfState<'a> {
    #[allow(dead_code)]
    is_class: HashMap<String, bool>,
    is_object_property: HashMap<String, bool>,
    is_data_property: HashMap<String, bool>,
    is_annotation_property: HashMap<String, bool>,
    #[allow(dead_code)]
    is_individual: HashMap<String, bool>,
    /// Blank-node triple buckets: `bn_triples[id]` is every triple
    /// whose subject is the blank node `id`.
    bn_triples: HashMap<String, Vec<&'a Triple>>,
}

impl<'a> RdfState<'a> {
    /// RDF class constructors may define a named class directly, for example
    /// `:C owl:intersectionOf (...)`. A named reference to `:C` still resolves
    /// to the atomic class; this pass emits the missing equivalence between
    /// that name and its constructor expression.
    fn emit_named_class_definition(
        &self,
        triple: &Triple,
        o: &mut Ontology,
    ) -> Result<bool, RdfLoadError> {
        let NamedOrBlankNode::NamedNode(subject) = &triple.subject else {
            return Ok(false);
        };
        let definition = match triple.predicate.as_str() {
            OWL_INTERSECTION_OF => self.resolve_class_list(&triple.object, o).map(Concept::and),
            OWL_UNION_OF => self.resolve_class_list(&triple.object, o).map(Concept::or),
            OWL_COMPLEMENT_OF => self.resolve_class(&triple.object, o).map(Concept::not),
            OWL_ONE_OF => self
                .resolve_individual_list(&triple.object, o)
                .map(Concept::one_of),
            _ => return Ok(false),
        }
        .ok_or_else(|| {
            RdfLoadError::UnsupportedShape(format!(
                "cannot resolve named class definition {} {} {}",
                subject, triple.predicate, triple.object
            ))
        })?;
        let named = Concept::named(o.interner_mut().intern_concept(subject.as_str()));
        o.add_axiom(Axiom::EquivalentClasses(vec![named, definition]));
        Ok(true)
    }

    /// Both operands denote class expressions. In particular, an anonymous
    /// left-hand side is a logical axiom and owl:Thing is not an ordinary
    /// user-defined class that happens to have the same IRI.
    fn emit_binary_class_axiom(
        &self,
        triple: &Triple,
        o: &mut Ontology,
    ) -> Result<bool, RdfLoadError> {
        let predicate = triple.predicate.as_str();
        if !matches!(
            predicate,
            RDFS_SUBCLASSOF | OWL_EQUIVALENT_CLASS | OWL_DISJOINT_WITH
        ) {
            return Ok(false);
        }
        let subject: Term = triple.subject.clone().into();
        let left = self.resolve_class(&subject, o).ok_or_else(|| {
            RdfLoadError::UnsupportedShape(format!("cannot resolve class axiom subject {subject}"))
        })?;
        let right = self.resolve_class(&triple.object, o).ok_or_else(|| {
            RdfLoadError::UnsupportedShape(format!(
                "cannot resolve class axiom object {}",
                triple.object
            ))
        })?;
        o.add_axiom(match predicate {
            RDFS_SUBCLASSOF => Axiom::SubClassOf(left, right),
            OWL_EQUIVALENT_CLASS => Axiom::EquivalentClasses(vec![left, right]),
            OWL_DISJOINT_WITH => Axiom::DisjointClasses(vec![left, right]),
            _ => unreachable!(),
        });
        Ok(true)
    }

    fn from_triples(triples: &'a [Triple]) -> Self {
        let mut is_class = HashMap::default();
        let mut is_object_property = HashMap::default();
        let mut is_data_property = HashMap::default();
        let mut is_annotation_property = HashMap::default();
        let mut is_individual = HashMap::default();
        let mut bn_triples: HashMap<String, Vec<&Triple>> = HashMap::default();

        for triple in triples {
            // Index by blank-node subject.
            if let NamedOrBlankNode::BlankNode(b) = &triple.subject {
                bn_triples
                    .entry(b.as_str().to_string())
                    .or_default()
                    .push(triple);
            }
            // Pass-1 classifications (named-subject `rdf:type` triples
            // only).
            if triple.predicate.as_str() != RDF_TYPE {
                continue;
            }
            let NamedOrBlankNode::NamedNode(s) = &triple.subject else {
                continue;
            };
            let Term::NamedNode(o) = &triple.object else {
                continue;
            };
            match o.as_str() {
                OWL_CLASS => {
                    is_class.insert(s.as_str().to_string(), true);
                }
                OWL_OBJECT_PROPERTY => {
                    is_object_property.insert(s.as_str().to_string(), true);
                }
                OWL_DATATYPE_PROPERTY => {
                    is_data_property.insert(s.as_str().to_string(), true);
                }
                OWL_ANNOTATION_PROPERTY => {
                    is_annotation_property.insert(s.as_str().to_string(), true);
                }
                OWL_NAMED_INDIVIDUAL => {
                    is_individual.insert(s.as_str().to_string(), true);
                }
                _ => {}
            }
        }
        Self {
            is_class,
            is_object_property,
            is_data_property,
            is_annotation_property,
            is_individual,
            bn_triples,
        }
    }

    /// Resolve a Term to a `Concept`. NamedNode → Named/Top/Bottom;
    /// blank-node → walk its triples to find owl:Restriction /
    /// intersectionOf / unionOf / complementOf / oneOf shapes.
    fn resolve_class(&self, term: &Term, o: &mut Ontology) -> Option<Concept> {
        match term {
            Term::NamedNode(n) => {
                let iri = n.as_str();
                Some(match iri {
                    OWL_THING => Concept::Top,
                    OWL_NOTHING => Concept::Bottom,
                    _ => Concept::named(o.interner_mut().intern_concept(iri)),
                })
            }
            Term::BlankNode(b) => self.resolve_blank_class(b.as_str(), o),
            // Literal (and RDF 1.2 quoted Triple when `oxrdf/rdf-12` is unified).
            _ => None,
        }
    }

    /// Walk a blank-node anonymous class expression by inspecting
    /// its triple bucket.
    fn resolve_blank_class(&self, id: &str, o: &mut Ontology) -> Option<Concept> {
        let triples = self.bn_triples.get(id)?;
        // Detect what kind of anonymous class this is.
        let mut on_property: Option<&Term> = None;
        let mut some_values_from: Option<&Term> = None;
        let mut all_values_from: Option<&Term> = None;
        let mut has_value: Option<&Term> = None;
        let mut on_class: Option<&Term> = None;
        let mut min_card: Option<&Term> = None;
        let mut max_card: Option<&Term> = None;
        let mut exact_card: Option<&Term> = None;
        let mut min_qcard: Option<&Term> = None;
        let mut max_qcard: Option<&Term> = None;
        let mut exact_qcard: Option<&Term> = None;
        let mut intersection_of: Option<&Term> = None;
        let mut union_of: Option<&Term> = None;
        let mut complement_of: Option<&Term> = None;
        let mut one_of: Option<&Term> = None;
        let mut has_self: Option<&Term> = None;
        for t in triples {
            match t.predicate.as_str() {
                OWL_ON_PROPERTY => on_property = Some(&t.object),
                OWL_SOME_VALUES_FROM => some_values_from = Some(&t.object),
                OWL_ALL_VALUES_FROM => all_values_from = Some(&t.object),
                OWL_HAS_VALUE => has_value = Some(&t.object),
                OWL_ON_CLASS => on_class = Some(&t.object),
                OWL_MIN_CARDINALITY => min_card = Some(&t.object),
                OWL_MAX_CARDINALITY => max_card = Some(&t.object),
                OWL_CARDINALITY => exact_card = Some(&t.object),
                OWL_MIN_QUALIFIED_CARDINALITY => min_qcard = Some(&t.object),
                OWL_MAX_QUALIFIED_CARDINALITY => max_qcard = Some(&t.object),
                OWL_QUALIFIED_CARDINALITY => exact_qcard = Some(&t.object),
                OWL_INTERSECTION_OF => intersection_of = Some(&t.object),
                OWL_UNION_OF => union_of = Some(&t.object),
                OWL_COMPLEMENT_OF => complement_of = Some(&t.object),
                OWL_ONE_OF => one_of = Some(&t.object),
                OWL_HAS_SELF => has_self = Some(&t.object),
                _ => {}
            }
        }
        // Data-property restrictions: dispatch when onProperty is a
        // declared data property. The restriction maps to
        // `Concept::DataSomeValuesFrom` / `DataAllValuesFrom` /
        // `DataHasValue` / `DataMinCardinality` / etc.
        if let Some(Term::NamedNode(prop_node)) = on_property
            && self.is_data_property.contains_key(prop_node.as_str())
        {
            let p_id = o.interner_mut().intern_data_property(prop_node.as_str());
            if let Some(target) = some_values_from {
                let dr = self.resolve_data_range(target, o)?;
                return Some(Concept::data_exists(p_id, dr));
            }
            if let Some(target) = all_values_from {
                let dr = self.resolve_data_range(target, o)?;
                return Some(Concept::data_forall(p_id, dr));
            }
            if let Some(Term::Literal(lit)) = has_value {
                return Some(Concept::data_has_value(p_id, literal_from_oxrdf(lit)));
            }
            if let Some(n_term) = min_qcard.or(min_card) {
                let n = literal_as_u32(n_term)?;
                let dr = some_values_from
                    .and_then(|t| self.resolve_data_range(t, o))
                    .unwrap_or(sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    ));
                return Some(Concept::data_at_least(n, p_id, dr));
            }
            if let Some(n_term) = max_qcard.or(max_card) {
                let n = literal_as_u32(n_term)?;
                let dr = some_values_from
                    .and_then(|t| self.resolve_data_range(t, o))
                    .unwrap_or(sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    ));
                return Some(Concept::data_at_most(n, p_id, dr));
            }
            if let Some(n_term) = exact_qcard.or(exact_card) {
                let n = literal_as_u32(n_term)?;
                let dr = some_values_from
                    .and_then(|t| self.resolve_data_range(t, o))
                    .unwrap_or(sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::RdfsLiteral,
                    ));
                return Some(Concept::data_exactly(n, p_id, dr));
            }
        }
        // Restriction shape: needs onProperty + one of the value
        // restrictions.
        if let Some(prop_term) = on_property {
            let role = self.resolve_role(prop_term, o)?;
            if let Some(target) = some_values_from {
                let inner = self.resolve_class(target, o)?;
                return Some(Concept::exists(role, inner));
            }
            if let Some(target) = all_values_from {
                let inner = self.resolve_class(target, o)?;
                return Some(Concept::forall(role, inner));
            }
            if let Some(value) = has_value
                && let Term::NamedNode(ind_node) = value
            {
                // ObjectHasValue(R, a) = ∃R.{a}.
                let ind = o.interner_mut().intern_individual(ind_node.as_str());
                return Some(Concept::exists(role, Concept::nominal(ind)));
            }
            // owl:hasSelf "true"^^xsd:boolean → ∃R.Self.
            if let Some(value) = has_self
                && let Term::Literal(lit) = value
                && lit.value() == "true"
            {
                return Some(Concept::has_self(role));
            }
            // Cardinality restrictions.
            if let Some(n_term) = min_qcard.or(min_card) {
                let n = literal_as_u32(n_term)?;
                let inner = on_class
                    .and_then(|c| self.resolve_class(c, o))
                    .unwrap_or(Concept::Top);
                return Some(Concept::at_least(n, role, inner));
            }
            if let Some(n_term) = max_qcard.or(max_card) {
                let n = literal_as_u32(n_term)?;
                let inner = on_class
                    .and_then(|c| self.resolve_class(c, o))
                    .unwrap_or(Concept::Top);
                return Some(Concept::at_most(n, role, inner));
            }
            if let Some(n_term) = exact_qcard.or(exact_card) {
                let n = literal_as_u32(n_term)?;
                let inner = on_class
                    .and_then(|c| self.resolve_class(c, o))
                    .unwrap_or(Concept::Top);
                return Some(Concept::exactly(n, role, inner));
            }
        }
        // Boolean class expressions.
        if let Some(list_term) = intersection_of
            && let Some(parts) = self.resolve_class_list(list_term, o)
        {
            return Some(Concept::and(parts));
        }
        if let Some(list_term) = union_of
            && let Some(parts) = self.resolve_class_list(list_term, o)
        {
            return Some(Concept::or(parts));
        }
        if let Some(target) = complement_of
            && let Some(inner) = self.resolve_class(target, o)
        {
            return Some(Concept::not(inner));
        }
        if let Some(list_term) = one_of
            && let Some(inds) = self.resolve_individual_list(list_term, o)
        {
            return Some(Concept::one_of(inds));
        }
        None
    }

    /// Resolve a Term to a `DataRange`. NamedNode → bare datatype
    /// via [`Datatype::from_iri`]; blank-node datatype expressions
    /// (`owl:onDatatype` + `owl:withRestrictions`, intersection /
    /// union / complement of data ranges, oneOf of literals) walk
    /// the blank node's triple bucket.
    fn resolve_data_range(
        &self,
        term: &Term,
        o: &mut Ontology,
    ) -> Option<sroiq_syntax::datatype::DataRange> {
        use sroiq_syntax::datatype::{DataRange, Datatype};
        match term {
            Term::NamedNode(n) => Some(DataRange::Datatype(Datatype::from_iri(n.as_str()))),
            Term::BlankNode(b) => self.resolve_blank_data_range(b.as_str(), o),
            // Literal (and RDF 1.2 quoted Triple when `oxrdf/rdf-12` is unified).
            _ => None,
        }
    }

    fn resolve_blank_data_range(
        &self,
        id: &str,
        o: &mut Ontology,
    ) -> Option<sroiq_syntax::datatype::DataRange> {
        use sroiq_syntax::datatype::{DataRange, Datatype, Facet};
        let triples = self.bn_triples.get(id)?;
        let mut on_datatype: Option<&Term> = None;
        let mut with_restrictions: Option<&Term> = None;
        let mut intersection_of: Option<&Term> = None;
        let mut union_of: Option<&Term> = None;
        let mut complement_of: Option<&Term> = None;
        let mut one_of: Option<&Term> = None;
        for t in triples {
            match t.predicate.as_str() {
                "http://www.w3.org/2002/07/owl#onDatatype" => on_datatype = Some(&t.object),
                "http://www.w3.org/2002/07/owl#withRestrictions" => {
                    with_restrictions = Some(&t.object)
                }
                OWL_INTERSECTION_OF => intersection_of = Some(&t.object),
                OWL_UNION_OF => union_of = Some(&t.object),
                OWL_COMPLEMENT_OF => complement_of = Some(&t.object),
                OWL_ONE_OF => one_of = Some(&t.object),
                _ => {}
            }
        }
        // Facet-restricted datatype.
        if let Some(Term::NamedNode(base_node)) = on_datatype
            && let Some(restrictions_list) = with_restrictions
            && let Some(restriction_terms) = self.resolve_list(restrictions_list)
        {
            let base = Datatype::from_iri(base_node.as_str());
            let mut facets: Vec<(Facet, sroiq_syntax::datatype::Literal)> = Vec::new();
            for restriction_term in restriction_terms {
                let Term::BlankNode(bn) = restriction_term else {
                    continue;
                };
                let Some(facet_triples) = self.bn_triples.get(bn.as_str()) else {
                    continue;
                };
                for ft in facet_triples {
                    if let Some(facet) = Facet::from_iri(ft.predicate.as_str())
                        && let Term::Literal(lit) = &ft.object
                    {
                        facets.push((facet, literal_from_oxrdf(lit)));
                    }
                }
            }
            return Some(DataRange::Restriction { base, facets });
        }
        // Set operations.
        if let Some(list_term) = intersection_of {
            let elems = self.resolve_list(list_term)?;
            let mut parts = Vec::with_capacity(elems.len());
            for e in elems {
                parts.push(self.resolve_data_range(e, o)?);
            }
            return Some(DataRange::Intersection(parts));
        }
        if let Some(list_term) = union_of {
            let elems = self.resolve_list(list_term)?;
            let mut parts = Vec::with_capacity(elems.len());
            for e in elems {
                parts.push(self.resolve_data_range(e, o)?);
            }
            return Some(DataRange::Union(parts));
        }
        if let Some(target) = complement_of {
            let inner = self.resolve_data_range(target, o)?;
            return Some(DataRange::Complement(Box::new(inner)));
        }
        if let Some(list_term) = one_of {
            let elems = self.resolve_list(list_term)?;
            let mut lits = Vec::with_capacity(elems.len());
            for e in elems {
                let Term::Literal(lit) = e else {
                    return None;
                };
                lits.push(literal_from_oxrdf(lit));
            }
            return Some(DataRange::OneOf(lits));
        }
        None
    }

    /// Resolve a property-expression term to a `Role`. NamedNode →
    /// Atomic; blank node with `owl:inverseOf <P>` → Inverse.
    fn resolve_role(&self, term: &Term, o: &mut Ontology) -> Option<Role> {
        match term {
            Term::NamedNode(n) => Some(Role::Atomic(o.interner_mut().intern_role(n.as_str()))),
            Term::BlankNode(b) => {
                let triples = self.bn_triples.get(b.as_str())?;
                for t in triples {
                    if t.predicate.as_str() == OWL_INVERSE_OF
                        && let Term::NamedNode(inner) = &t.object
                    {
                        return Some(Role::Inverse(o.interner_mut().intern_role(inner.as_str())));
                    }
                }
                None
            }
            // Literal (and RDF 1.2 quoted Triple when `oxrdf/rdf-12` is unified).
            _ => None,
        }
    }

    /// Walk an RDF list (rdf:first / rdf:rest / rdf:nil) and resolve
    /// each element to a class expression.
    fn resolve_class_list(&self, head: &Term, o: &mut Ontology) -> Option<Vec<Concept>> {
        let elems = self.resolve_list(head)?;
        let mut out = Vec::with_capacity(elems.len());
        for e in elems {
            out.push(self.resolve_class(e, o)?);
        }
        Some(out)
    }

    /// Walk an RDF list and resolve each element as an individual.
    fn resolve_individual_list(
        &self,
        head: &Term,
        o: &mut Ontology,
    ) -> Option<Vec<sroiq_syntax::IndividualName>> {
        let elems = self.resolve_list(head)?;
        let mut out = Vec::with_capacity(elems.len());
        for e in elems {
            let Term::NamedNode(n) = e else {
                return None;
            };
            out.push(o.interner_mut().intern_individual(n.as_str()));
        }
        Some(out)
    }

    /// Walk an RDF list given its head Term. Returns the sequence
    /// of element Terms.
    fn resolve_list<'b>(&'b self, head: &'b Term) -> Option<Vec<&'b Term>> {
        let mut out = Vec::new();
        let mut current: &Term = head;
        let mut visited = HashSet::default();
        loop {
            match current {
                Term::NamedNode(n) if n.as_str() == RDF_NIL => break,
                Term::BlankNode(b) => {
                    if !visited.insert(b.as_str()) {
                        return None;
                    }
                    let triples = self.bn_triples.get(b.as_str())?;
                    let mut first: Option<&Term> = None;
                    let mut rest: Option<&Term> = None;
                    for t in triples {
                        match t.predicate.as_str() {
                            RDF_FIRST => first = Some(&t.object),
                            RDF_REST => rest = Some(&t.object),
                            _ => {}
                        }
                    }
                    out.push(first?);
                    current = rest?;
                }
                _ => return None,
            }
        }
        Some(out)
    }
}

/// Try to read a positive-integer-typed literal as `u32`. Returns
/// `None` on parse failure or non-literal Term — the cardinality
/// restriction then silently skips.
fn literal_as_u32(term: &Term) -> Option<u32> {
    let Term::Literal(lit) = term else {
        return None;
    };
    lit.value().parse().ok()
}

/// Helper: is this IRI a built-in OWL/RDFS class meta-predicate?
fn is_meta_class_iri(iri: &str) -> bool {
    matches!(
        iri,
        OWL_CLASS
            | OWL_OBJECT_PROPERTY
            | OWL_DATATYPE_PROPERTY
            | OWL_ANNOTATION_PROPERTY
            | OWL_NAMED_INDIVIDUAL
            | OWL_TRANSITIVE
            | OWL_SYMMETRIC
            | OWL_ASYMMETRIC
            | OWL_REFLEXIVE
            | OWL_IRREFLEXIVE
            | OWL_FUNCTIONAL
            | OWL_INVERSE_FUNCTIONAL
            | OWL_RESTRICTION
            | OWL_ALL_DISJOINT_CLASSES
            | OWL_ALL_DIFFERENT
            | OWL_NEGATIVE_PROPERTY_ASSERTION
            | "http://www.w3.org/2002/07/owl#Ontology"
            | "http://www.w3.org/2002/07/owl#Axiom"
            | "http://www.w3.org/2002/07/owl#Annotation"
            | "http://www.w3.org/2002/07/owl#AllDisjointProperties"
            | "http://www.w3.org/2002/07/owl#DataRange"
            | "http://www.w3.org/2000/01/rdf-schema#Class"
            | "http://www.w3.org/2000/01/rdf-schema#Datatype"
            | "http://www.w3.org/1999/02/22-rdf-syntax-ns#List"
    )
}

impl<'a> RdfState<'a> {
    /// An RDF type assertion can have an anonymous individual as its subject
    /// and an anonymous class expression as its object. Neither is a reason
    /// to discard it. The blank-node map is private to this parsed document;
    /// anonymous IDs keep OWL keys from treating these witnesses as named.
    fn emit_class_assertion(
        &self,
        triple: &Triple,
        o: &mut Ontology,
        blank_individuals: &mut HashMap<String, IndividualName>,
    ) -> Result<bool, RdfLoadError> {
        if triple.predicate.as_str() != RDF_TYPE {
            return Ok(false);
        }
        if let Term::NamedNode(class) = &triple.object
            && is_meta_class_iri(class.as_str())
        {
            return Ok(false);
        }
        let class = self.resolve_class(&triple.object, o).ok_or_else(|| {
            RdfLoadError::UnsupportedShape(format!(
                "cannot resolve class assertion object {}",
                triple.object
            ))
        })?;
        let individual = match &triple.subject {
            NamedOrBlankNode::NamedNode(name) => o.interner_mut().intern_individual(name.as_str()),
            NamedOrBlankNode::BlankNode(blank) => *blank_individuals
                .entry(blank.as_str().to_owned())
                .or_insert_with(|| {
                    o.interner_mut()
                        .intern_anonymous_individual_with_label(blank.as_str())
                }),
        };
        o.add_axiom(Axiom::ClassAssertion(class, individual));
        Ok(true)
    }

    fn emit_axiom(
        &self,
        triple: &Triple,
        o: &mut Ontology,
        blank_individuals: &mut HashMap<String, IndividualName>,
    ) {
        let p = triple.predicate.as_str();
        if matches!(p, OWL_SAME_AS | OWL_DIFFERENT_FROM) {
            let left = intern_subject_individual(&triple.subject, o, blank_individuals);
            let Some(right) = intern_term_individual(&triple.object, o, blank_individuals) else {
                return;
            };
            o.add_axiom(if p == OWL_SAME_AS {
                Axiom::SameIndividual(vec![left, right])
            } else {
                Axiom::DifferentIndividuals(vec![left, right])
            });
            return;
        }
        let NamedOrBlankNode::NamedNode(s_node) = &triple.subject else {
            // Structural blank-node triples contribute through the class,
            // range and list resolvers. A predicate outside the OWL/RDF
            // structural vocabulary is an ABox property assertion.
            if !is_structural_predicate(p) {
                self.emit_property_assertion(triple, p, o, blank_individuals);
            }
            return;
        };
        let s = s_node.as_str();

        match p {
            RDF_TYPE => self.emit_rdf_type(s, &triple.object, o),
            RDFS_SUBPROPERTYOF => {
                let Term::NamedNode(o_node) = &triple.object else {
                    return;
                };
                let s_iri = s;
                let o_iri = o_node.as_str();
                if self.is_data_property.contains_key(s_iri)
                    || self.is_data_property.contains_key(o_iri)
                {
                    let sub = o.interner_mut().intern_data_property(s_iri);
                    let sup = o.interner_mut().intern_data_property(o_iri);
                    o.add_axiom(Axiom::SubDataPropertyOf(sub, sup));
                } else if !self.is_annotation_property.contains_key(s_iri) {
                    let sub_role = Role::Atomic(o.interner_mut().intern_role(s_iri));
                    let sup_role = Role::Atomic(o.interner_mut().intern_role(o_iri));
                    o.add_axiom(Axiom::SubObjectPropertyOf(
                        sroiq_syntax::SubRoleExpression::Role(sub_role),
                        sup_role,
                    ));
                }
            }
            RDFS_DOMAIN => {
                let Some(class) = self.resolve_class(&triple.object, o) else {
                    return;
                };
                if self.is_data_property.contains_key(s) {
                    let p_id = o.interner_mut().intern_data_property(s);
                    o.add_axiom(Axiom::DataPropertyDomain(p_id, class));
                } else if !self.is_annotation_property.contains_key(s) {
                    let r = Role::Atomic(o.interner_mut().intern_role(s));
                    o.add_axiom(Axiom::ObjectPropertyDomain(r, class));
                }
            }
            RDFS_RANGE => {
                if self.is_data_property.contains_key(s) {
                    let Some(dr) = self.resolve_data_range(&triple.object, o) else {
                        return;
                    };
                    let p_id = o.interner_mut().intern_data_property(s);
                    o.add_axiom(Axiom::DataPropertyRange(p_id, dr));
                } else if !self.is_annotation_property.contains_key(s) {
                    let Some(class) = self.resolve_class(&triple.object, o) else {
                        return;
                    };
                    let r = Role::Atomic(o.interner_mut().intern_role(s));
                    o.add_axiom(Axiom::ObjectPropertyRange(r, class));
                }
            }
            OWL_EQUIVALENT_PROPERTY => {
                let Term::NamedNode(o_node) = &triple.object else {
                    return;
                };
                let s_iri = s;
                let o_iri = o_node.as_str();
                if self.is_data_property.contains_key(s_iri)
                    || self.is_data_property.contains_key(o_iri)
                {
                    let a = o.interner_mut().intern_data_property(s_iri);
                    let b = o.interner_mut().intern_data_property(o_iri);
                    o.add_axiom(Axiom::EquivalentDataProperties(vec![a, b]));
                } else {
                    let a = Role::Atomic(o.interner_mut().intern_role(s_iri));
                    let b = Role::Atomic(o.interner_mut().intern_role(o_iri));
                    o.add_axiom(Axiom::EquivalentObjectProperties(vec![a, b]));
                }
            }
            OWL_INVERSE_OF => {
                let Term::NamedNode(o_node) = &triple.object else {
                    return;
                };
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                let s_role = Role::Atomic(o.interner_mut().intern_role(o_node.as_str()));
                o.add_axiom(Axiom::InverseObjectProperties(r, s_role));
            }
            OWL_PROPERTY_CHAIN_AXIOM => {
                // `:S owl:propertyChainAxiom ( :R1 :R2 ... )` →
                // `SubObjectPropertyOf(ObjectPropertyChain(R1 R2 ...), S)`.
                let Some(elements) = self.resolve_list(&triple.object) else {
                    return;
                };
                let mut chain: Vec<Role> = Vec::with_capacity(elements.len());
                for element in elements {
                    let Some(role) = self.resolve_role(element, o) else {
                        return;
                    };
                    chain.push(role);
                }
                let sup = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::SubObjectPropertyOf(
                    sroiq_syntax::SubRoleExpression::Chain(chain),
                    sup,
                ));
            }
            OWL_HAS_KEY => {
                // `:C owl:hasKey ( :p1 :p2 ... )` →
                // `HasKey(C, ObjectProps, DataProps)`.
                // The list mixes object and data properties; we
                // partition them via the `is_data_property` map
                // populated from `rdf:type owl:DatatypeProperty`
                // declarations.
                let class = match self
                    .resolve_class(&Term::NamedNode(NamedNode::new_unchecked(s.to_string())), o)
                {
                    Some(c) => c,
                    None => return,
                };
                let Some(elements) = self.resolve_list(&triple.object) else {
                    return;
                };
                let mut roles: Vec<Role> = Vec::new();
                let mut dprops: Vec<sroiq_syntax::DataPropertyName> = Vec::new();
                for element in elements {
                    let Term::NamedNode(node) = &element else {
                        // HasKey expects named property IRIs.
                        return;
                    };
                    let iri = node.as_str();
                    if self.is_data_property.contains_key(iri) {
                        dprops.push(o.interner_mut().intern_data_property(iri));
                    } else {
                        roles.push(Role::Atomic(o.interner_mut().intern_role(iri)));
                    }
                }
                o.add_axiom(Axiom::HasKey(class, roles, dprops));
            }
            OWL_IMPORTS => {
                // `:Ontology owl:imports <iri>` records an import.
                if let Term::NamedNode(target) = &triple.object {
                    o.add_import(target.as_str().to_string());
                }
            }
            OWL_SAME_AS | OWL_DIFFERENT_FROM => unreachable!("handled before subject dispatch"),
            other => self.emit_property_assertion(triple, other, o, blank_individuals),
        }
    }

    fn emit_rdf_type(&self, s: &str, object: &Term, o: &mut Ontology) {
        let Term::NamedNode(o_node) = object else {
            return;
        };
        let o_iri = o_node.as_str();
        match o_iri {
            OWL_TRANSITIVE => {
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::TransitiveObjectProperty(r));
            }
            OWL_SYMMETRIC => {
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::SymmetricObjectProperty(r));
            }
            OWL_ASYMMETRIC => {
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::AsymmetricObjectProperty(r));
            }
            OWL_REFLEXIVE => {
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::ReflexiveObjectProperty(r));
            }
            OWL_IRREFLEXIVE => {
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::IrreflexiveObjectProperty(r));
            }
            OWL_FUNCTIONAL => {
                if self.is_data_property.contains_key(s) {
                    let p_id = o.interner_mut().intern_data_property(s);
                    o.add_axiom(Axiom::FunctionalDataProperty(p_id));
                } else {
                    let r = Role::Atomic(o.interner_mut().intern_role(s));
                    o.add_axiom(Axiom::FunctionalObjectProperty(r));
                }
            }
            OWL_INVERSE_FUNCTIONAL => {
                let r = Role::Atomic(o.interner_mut().intern_role(s));
                o.add_axiom(Axiom::InverseFunctionalObjectProperty(r));
            }
            // Logical class assertions are emitted before this dispatch.
            // Remaining types are declarations or RDF structure markers.
            _ => {}
        }
    }

    /// Post-pass: emit axioms whose RDF encoding uses a blank-node
    /// subject. Specifically `owl:AllDisjointClasses` and
    /// `owl:AllDifferent` patterns, where the blank node carries a
    /// `rdf:type` and an `owl:members` (or `owl:distinctMembers`)
    /// pointing at an RDF list.
    fn emit_blank_node_axioms(&self, o: &mut Ontology) {
        for triples in self.bn_triples.values() {
            // Identify the kind via rdf:type.
            let mut kind: Option<&str> = None;
            let mut members: Option<&Term> = None;
            // For reified NegativePropertyAssertion: source / property /
            // target.
            let mut npa_source: Option<&str> = None;
            let mut npa_property: Option<&str> = None;
            let mut npa_target_ind: Option<&str> = None;
            let mut npa_target_value: Option<&oxrdf::Literal> = None;
            for t in triples {
                match t.predicate.as_str() {
                    RDF_TYPE => {
                        if let Term::NamedNode(o_node) = &t.object {
                            kind = Some(o_node.as_str());
                        }
                    }
                    OWL_MEMBERS | OWL_DISTINCT_MEMBERS => {
                        members = Some(&t.object);
                    }
                    OWL_SOURCE_INDIVIDUAL => {
                        if let Term::NamedNode(n) = &t.object {
                            npa_source = Some(n.as_str());
                        }
                    }
                    OWL_ASSERTION_PROPERTY => {
                        if let Term::NamedNode(n) = &t.object {
                            npa_property = Some(n.as_str());
                        }
                    }
                    OWL_TARGET_INDIVIDUAL => {
                        if let Term::NamedNode(n) = &t.object {
                            npa_target_ind = Some(n.as_str());
                        }
                    }
                    OWL_TARGET_VALUE => {
                        if let Term::Literal(l) = &t.object {
                            npa_target_value = Some(l);
                        }
                    }
                    _ => {}
                }
            }
            let Some(kind_iri) = kind else { continue };
            match kind_iri {
                OWL_ALL_DISJOINT_CLASSES => {
                    let Some(list_term) = members else { continue };
                    if let Some(parts) = self.resolve_class_list(list_term, o)
                        && parts.len() >= 2
                    {
                        o.add_axiom(Axiom::DisjointClasses(parts));
                    }
                }
                OWL_ALL_DIFFERENT => {
                    let Some(list_term) = members else { continue };
                    if let Some(inds) = self.resolve_individual_list(list_term, o)
                        && inds.len() >= 2
                    {
                        o.add_axiom(Axiom::DifferentIndividuals(inds));
                    }
                }
                OWL_NEGATIVE_PROPERTY_ASSERTION => {
                    let (Some(s_iri), Some(p_iri)) = (npa_source, npa_property) else {
                        continue;
                    };
                    if let Some(t_ind) = npa_target_ind {
                        // Object-property NPA.
                        let r = Role::Atomic(o.interner_mut().intern_role(p_iri));
                        let a = o.interner_mut().intern_individual(s_iri);
                        let b = o.interner_mut().intern_individual(t_ind);
                        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(r, a, b));
                    } else if let Some(lit) = npa_target_value {
                        // Data-property NPA.
                        let p_id = o.interner_mut().intern_data_property(p_iri);
                        let ind = o.interner_mut().intern_individual(s_iri);
                        let value = literal_from_oxrdf(lit);
                        o.add_axiom(Axiom::NegativeDataPropertyAssertion(p_id, ind, value));
                    }
                }
                _ => {}
            }
        }
    }

    fn emit_property_assertion(
        &self,
        triple: &Triple,
        p_iri: &str,
        o: &mut Ontology,
        blank_individuals: &mut HashMap<String, IndividualName>,
    ) {
        if self.is_annotation_property.contains_key(p_iri) || is_builtin_annotation_property(p_iri)
        {
            return;
        }
        let subject = intern_subject_individual(&triple.subject, o, blank_individuals);
        match &triple.object {
            Term::NamedNode(_) | Term::BlankNode(_) => {
                if self.is_data_property.contains_key(p_iri) {
                    return;
                }
                let target = intern_term_individual(&triple.object, o, blank_individuals)
                    .expect("named or blank object matched above");
                let r = Role::Atomic(o.interner_mut().intern_role(p_iri));
                o.add_axiom(Axiom::ObjectPropertyAssertion(r, subject, target));
            }
            Term::Literal(lit) => {
                if self.is_object_property.contains_key(p_iri) {
                    return;
                }
                let p_id = o.interner_mut().intern_data_property(p_iri);
                let value = literal_from_oxrdf(lit);
                o.add_axiom(Axiom::DataPropertyAssertion(p_id, subject, value));
            }
            // Ignore RDF 1.2 quoted triples when `oxrdf/rdf-12` is unified by a downstream workspace.
            #[allow(unreachable_patterns)]
            _ => {}
        }
    }
}

fn intern_subject_individual(
    subject: &NamedOrBlankNode,
    ontology: &mut Ontology,
    blank_individuals: &mut HashMap<String, IndividualName>,
) -> IndividualName {
    match subject {
        NamedOrBlankNode::NamedNode(node) => {
            ontology.interner_mut().intern_individual(node.as_str())
        }
        NamedOrBlankNode::BlankNode(node) => *blank_individuals
            .entry(node.as_str().to_owned())
            .or_insert_with(|| {
                ontology
                    .interner_mut()
                    .intern_anonymous_individual_with_label(node.as_str())
            }),
    }
}

fn intern_term_individual(
    term: &Term,
    ontology: &mut Ontology,
    blank_individuals: &mut HashMap<String, IndividualName>,
) -> Option<IndividualName> {
    match term {
        Term::NamedNode(node) => Some(ontology.interner_mut().intern_individual(node.as_str())),
        Term::BlankNode(node) => Some(
            *blank_individuals
                .entry(node.as_str().to_owned())
                .or_insert_with(|| {
                    ontology
                        .interner_mut()
                        .intern_anonymous_individual_with_label(node.as_str())
                }),
        ),
        // Literal (and RDF 1.2 quoted Triple when `oxrdf/rdf-12` is unified).
        _ => None,
    }
}

fn is_builtin_annotation_property(iri: &str) -> bool {
    matches!(
        iri,
        RDFS_LABEL
            | RDFS_COMMENT
            | RDFS_SEE_ALSO
            | RDFS_IS_DEFINED_BY
            | OWL_VERSION_INFO
            | OWL_PRIOR_VERSION
            | OWL_BACKWARD_COMPATIBLE_WITH
            | OWL_INCOMPATIBLE_WITH
            | OWL_DEPRECATED
    )
}

fn is_structural_predicate(iri: &str) -> bool {
    iri.starts_with("http://www.w3.org/2002/07/owl#")
        || matches!(
            iri,
            RDF_TYPE
                | RDF_FIRST
                | RDF_REST
                | RDFS_SUBCLASSOF
                | RDFS_SUBPROPERTYOF
                | RDFS_DOMAIN
                | RDFS_RANGE
        )
}

fn literal_from_oxrdf(lit: &oxrdf::Literal) -> DataLiteral {
    let lexical = lit.value().to_string();
    let datatype_iri = lit.datatype().as_str();
    let datatype = Datatype::from_iri(datatype_iri);
    let lang = lit.language().map(str::to_string);
    DataLiteral {
        lexical,
        datatype,
        lang,
    }
}

#[allow(dead_code)]
fn iri_label(node: &NamedNode) -> &str {
    node.as_str()
}

// Suppress an unused-individual-classifier lint without removing the
// argument plumbing — future shapes (HasKey, AllDisjointClasses, etc.)
// will use it.
#[allow(dead_code)]
fn _silence_individual_classifier(_x: &HashMap<String, bool>) {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_rdfxml_class_assertion() {
        let text = r#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns="http://x.org/">
  <owl:Class rdf:about="http://x.org/Person"/>
  <owl:NamedIndividual rdf:about="http://x.org/alice"/>
  <rdf:Description rdf:about="http://x.org/alice">
    <rdf:type rdf:resource="http://x.org/Person"/>
  </rdf:Description>
</rdf:RDF>
"#;
        let o = parse_rdfxml(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(
            kinds.contains(&"ClassAssertion"),
            "expected ClassAssertion, got {kinds:?}"
        );
    }

    #[test]
    fn parses_rdfxml_subclassof() {
        let text = r#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#">
  <owl:Class rdf:about="http://x.org/Cat">
    <rdfs:subClassOf rdf:resource="http://x.org/Mammal"/>
  </owl:Class>
</rdf:RDF>
"#;
        let o = parse_rdfxml(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"SubClassOf"));
    }

    #[test]
    fn parses_turtle_subclassof_and_role_characteristics() {
        let text = r#"@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:Cat a owl:Class .
:Mammal a owl:Class .
:Cat rdfs:subClassOf :Mammal .
:hasPet a owl:ObjectProperty , owl:TransitiveProperty .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"SubClassOf"));
        assert!(kinds.contains(&"TransitiveObjectProperty"));
    }

    #[test]
    fn parses_turtle_object_property_assertion() {
        let text = r#"@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:hasPet a owl:ObjectProperty .
:alice :hasPet :rex .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"ObjectPropertyAssertion"));
    }

    #[test]
    fn parses_turtle_data_property_assertion() {
        let text = r#"@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:age a owl:DatatypeProperty .
:alice :age "42"^^xsd:integer .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::DataPropertyAssertion(_, _, lit) = axiom {
                assert_eq!(lit.lexical, "42");
                assert!(matches!(lit.datatype, Datatype::Integer));
                found = true;
            }
        }
        assert!(
            found,
            "expected DataPropertyAssertion in {:?}",
            o.axioms().count()
        );
    }

    #[test]
    fn parses_turtle_disjoint_with() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:Cat a owl:Class ; owl:disjointWith :Dog .
:Dog a owl:Class .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"DisjointClasses"));
    }

    #[test]
    fn parses_turtle_inverse_of() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:hasParent a owl:ObjectProperty ; owl:inverseOf :hasChild .
:hasChild a owl:ObjectProperty .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"InverseObjectProperties"));
    }

    #[test]
    fn parses_turtle_some_values_from_restriction() {
        // Pizza ⊑ ∃hasTopping.Topping
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:Pizza a owl:Class .
:Topping a owl:Class .
:hasTopping a owl:ObjectProperty .
:Pizza rdfs:subClassOf [
    a owl:Restriction ;
    owl:onProperty :hasTopping ;
    owl:someValuesFrom :Topping
] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found_some = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::Exists(_, inner)) = axiom
                && matches!(inner.as_ref(), Concept::Named(_))
            {
                found_some = true;
            }
        }
        assert!(
            found_some,
            "expected SubClassOf(_, ∃hasTopping.Topping); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_min_cardinality_restriction() {
        // Pizza ⊑ ≥2 hasTopping.Topping (qualified cardinality).
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://x.org/> .

:Pizza a owl:Class .
:Topping a owl:Class .
:hasTopping a owl:ObjectProperty .
:Pizza rdfs:subClassOf [
    a owl:Restriction ;
    owl:onProperty :hasTopping ;
    owl:onClass :Topping ;
    owl:minQualifiedCardinality "2"^^xsd:nonNegativeInteger
] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::AtLeast(n, _, _)) = axiom {
                assert_eq!(*n, 2);
                found = true;
            }
        }
        assert!(
            found,
            "expected ≥2 cardinality, got {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_intersection_class_expression() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:Mammal a owl:Class .
:DomesticAnimal a owl:Class .
:Pet a owl:Class ;
   rdfs:subClassOf [ owl:intersectionOf ( :Mammal :DomesticAnimal ) ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::And(parts)) = axiom {
                assert_eq!(parts.len(), 2);
                found = true;
            }
        }
        assert!(
            found,
            "expected SubClassOf(_, And(...)); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn named_class_constructors_emit_definitions_without_replacing_references() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:A owl:intersectionOf (:B :C) .
:D owl:unionOf (:B :C) .
:E owl:complementOf :B .
:F owl:oneOf (:i :j) .
:A rdfs:subClassOf :D .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let definitions: Vec<_> = o
            .axioms()
            .filter_map(|(_, axiom)| match axiom {
                Axiom::EquivalentClasses(parts) => Some(parts),
                _ => None,
            })
            .collect();
        assert_eq!(definitions.len(), 4);
        assert!(definitions.iter().any(|parts| matches!(
            parts.as_slice(),
            [Concept::Named(_), Concept::And(items)] if items.len() == 2
        )));
        assert!(definitions.iter().any(|parts| matches!(
            parts.as_slice(),
            [Concept::Named(_), Concept::Or(items)] if items.len() == 2
        )));
        assert!(
            definitions
                .iter()
                .any(|parts| matches!(parts.as_slice(), [Concept::Named(_), Concept::Not(_)]))
        );
        assert!(definitions.iter().any(|parts| matches!(
            parts.as_slice(),
            [Concept::Named(_), Concept::Or(items)]
                if items.iter().all(|item| matches!(item, Concept::Nominal(_)))
        )));
        assert!(o.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::SubClassOf(Concept::Named(_), Concept::Named(_))
        )));
    }

    #[test]
    fn cyclic_named_constructor_list_is_rejected() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix : <http://x.org/> .

:A owl:intersectionOf _:list .
_:list rdf:first :B; rdf:rest _:list .
"#;
        assert!(matches!(
            parse_turtle(text.as_bytes()),
            Err(RdfLoadError::UnsupportedShape(_))
        ));
    }

    #[test]
    fn parses_turtle_one_of_class_expression() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:Status a owl:Class ;
   rdfs:subClassOf [ owl:oneOf ( :active :inactive ) ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::Or(_)) = axiom {
                found = true;
            }
        }
        assert!(
            found,
            "expected SubClassOf(_, Or(...)) for one_of; axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_data_some_values_from() {
        // Person ⊑ ∃age.xsd:integer.
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://x.org/> .

:age a owl:DatatypeProperty .
:Person a owl:Class ;
   rdfs:subClassOf [
       a owl:Restriction ;
       owl:onProperty :age ;
       owl:someValuesFrom xsd:integer
   ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::DataSomeValuesFrom(_, dr)) = axiom {
                assert!(matches!(
                    dr,
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::Integer
                    )
                ));
                found = true;
            }
        }
        assert!(
            found,
            "expected SubClassOf(_, DataSomeValuesFrom(age, xsd:integer)); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_data_has_value() {
        // Person ⊑ age hasValue 42.
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://x.org/> .

:age a owl:DatatypeProperty .
:OldPerson a owl:Class ;
   rdfs:subClassOf [
       a owl:Restriction ;
       owl:onProperty :age ;
       owl:hasValue "42"^^xsd:integer
   ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::DataHasValue(_, lit)) = axiom {
                assert_eq!(lit.lexical, "42");
                found = true;
            }
        }
        assert!(
            found,
            "expected SubClassOf(_, DataHasValue(age, 42)); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_facet_restricted_data_range() {
        // Person ⊑ ∃age.xsd:integer[minInclusive=0, maxInclusive=150].
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://x.org/> .

:age a owl:DatatypeProperty .
:Person a owl:Class ;
   rdfs:subClassOf [
       a owl:Restriction ;
       owl:onProperty :age ;
       owl:someValuesFrom [
           a rdfs:Datatype ;
           owl:onDatatype xsd:integer ;
           owl:withRestrictions (
               [ xsd:minInclusive "0"^^xsd:integer ]
               [ xsd:maxInclusive "150"^^xsd:integer ]
           )
       ]
   ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(
                _,
                Concept::DataSomeValuesFrom(
                    _,
                    sroiq_syntax::datatype::DataRange::Restriction { facets, .. },
                ),
            ) = axiom
            {
                assert_eq!(facets.len(), 2);
                found = true;
            }
        }
        assert!(
            found,
            "expected facet-restricted DataRange; axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_property_chain_axiom() {
        // R1 ∘ R2 ⊑ R3.
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix : <http://x.org/> .

:R1 a owl:ObjectProperty .
:R2 a owl:ObjectProperty .
:R3 a owl:ObjectProperty ;
   owl:propertyChainAxiom ( :R1 :R2 ) .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubObjectPropertyOf(sroiq_syntax::SubRoleExpression::Chain(chain), _) =
                axiom
            {
                assert_eq!(chain.len(), 2);
                found = true;
            }
        }
        assert!(
            found,
            "expected SubObjectPropertyOf(Chain, _); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_has_self_restriction() {
        // Narcissist ⊑ ∃loves.Self.
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://x.org/> .

:loves a owl:ObjectProperty .
:Narcissist a owl:Class ;
   rdfs:subClassOf [
       a owl:Restriction ;
       owl:onProperty :loves ;
       owl:hasSelf "true"^^xsd:boolean
   ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::HasSelf(_)) = axiom {
                found = true;
            }
        }
        assert!(
            found,
            "expected SubClassOf(_, HasSelf(loves)); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_all_disjoint_classes() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix : <http://x.org/> .

:Cat a owl:Class .
:Dog a owl:Class .
:Bird a owl:Class .
[] a owl:AllDisjointClasses ; owl:members ( :Cat :Dog :Bird ) .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::DisjointClasses(parts) = axiom {
                assert_eq!(parts.len(), 3);
                found = true;
            }
        }
        assert!(
            found,
            "expected DisjointClasses(3); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_all_different() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix : <http://x.org/> .

[] a owl:AllDifferent ; owl:distinctMembers ( :alice :bob :carol ) .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::DifferentIndividuals(parts) = axiom {
                assert_eq!(parts.len(), 3);
                found = true;
            }
        }
        assert!(
            found,
            "expected DifferentIndividuals(3); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_complement_class_expression() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:Cat a owl:Class .
:NonCat a owl:Class ;
   rdfs:subClassOf [ owl:complementOf :Cat ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let mut found = false;
        for (_, axiom) in o.axioms() {
            if let Axiom::SubClassOf(_, Concept::Not(_)) = axiom {
                found = true;
            }
        }
        assert!(
            found,
            "expected SubClassOf(_, Not(...)); axioms: {:?}",
            o.axioms().map(|(_, a)| a.kind()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn parses_turtle_same_and_different_individuals() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:bob owl:sameAs :robert .
:bob owl:differentFrom :alice .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"SameIndividual"));
        assert!(kinds.contains(&"DifferentIndividuals"));
    }

    #[test]
    fn parses_turtle_owl_imports_recorded_on_ontology() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:Main a owl:Ontology ;
      owl:imports <http://x.org/codes.owl> ,
                  <http://x.org/extra.owl> .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let imports = o.imports();
        assert_eq!(imports.len(), 2);
        assert!(imports.contains(&"http://x.org/codes.owl".to_string()));
        assert!(imports.contains(&"http://x.org/extra.owl".to_string()));
    }

    #[test]
    fn parses_turtle_negative_object_property_assertion_reified() {
        // OWL 2 RDF mapping for ¬R(a, b).
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix : <http://x.org/> .

[ a owl:NegativePropertyAssertion ;
  owl:sourceIndividual :alice ;
  owl:assertionProperty :likes ;
  owl:targetIndividual :bob ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(
            kinds.contains(&"NegativeObjectPropertyAssertion"),
            "axioms: {kinds:?}"
        );
    }

    #[test]
    fn parses_turtle_negative_data_property_assertion_reified() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://x.org/> .

:age a owl:DatatypeProperty .

[ a owl:NegativePropertyAssertion ;
  owl:sourceIndividual :alice ;
  owl:assertionProperty :age ;
  owl:targetValue "42"^^xsd:integer ] .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(
            kinds.contains(&"NegativeDataPropertyAssertion"),
            "axioms: {kinds:?}"
        );
    }

    #[test]
    fn parses_turtle_has_key_partitions_object_and_data_props() {
        // `:Person owl:hasKey ( :hasPassport :ssn )` where `:ssn` is
        // declared as a DatatypeProperty — the loader must split the
        // mixed list across the two HasKey arms.
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix : <http://x.org/> .

:Person a owl:Class .
:hasPassport a owl:ObjectProperty .
:ssn a owl:DatatypeProperty .
:Person owl:hasKey ( :hasPassport :ssn ) .
"#;
        let o = parse_turtle(text.as_bytes()).unwrap();
        let key = o
            .axioms()
            .find_map(|(_, a)| match a {
                Axiom::HasKey(c, r, p) => Some((c.clone(), r.clone(), p.clone())),
                _ => None,
            })
            .expect("HasKey axiom from owl:hasKey");
        let (_class, roles, dprops) = key;
        assert_eq!(roles.len(), 1, "object-property bucket");
        assert_eq!(dprops.len(), 1, "data-property bucket");
    }

    #[test]
    fn builtin_annotations_do_not_become_logical_property_assertions() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:Cat a owl:Class ;
    rdfs:label "cat" ;
    rdfs:comment "an example class" ;
    rdfs:seeAlso :Animal ;
    owl:versionInfo "1.0" .
"#;
        let ontology = parse_turtle(text.as_bytes()).unwrap();
        assert_eq!(
            ontology.axioms().count(),
            0,
            "annotations must be absent from the direct-semantics ontology"
        );
    }

    #[test]
    fn anonymous_property_subjects_and_objects_share_document_identity() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:p a owl:ObjectProperty .
:value a owl:DatatypeProperty .
[] :p [ :value "shared" ] .
"#;
        let ontology = parse_turtle(text.as_bytes()).unwrap();
        let object_edge = ontology.axioms().find_map(|(_, axiom)| match axiom {
            Axiom::ObjectPropertyAssertion(_, left, right) => Some((*left, *right)),
            _ => None,
        });
        let data_subject = ontology.axioms().find_map(|(_, axiom)| match axiom {
            Axiom::DataPropertyAssertion(_, subject, _) => Some(*subject),
            _ => None,
        });
        let (left, right) = object_edge.expect("anonymous object property assertion");
        assert_eq!(Some(right), data_subject, "the nested blank must be shared");
        assert!(ontology.interner().is_anonymous_individual(left));
        assert!(ontology.interner().is_anonymous_individual(right));
    }

    #[test]
    fn rdf_anonymous_labels_survive_ofn_and_owlxml_roundtrips() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix : <http://x.org/> .

:C a owl:Class .
:p a owl:ObjectProperty .
_:a a :C ; :p _:b .
"#;
        let source = parse_turtle(text.as_bytes()).unwrap();
        assert_eq!(
            source
                .interner()
                .resolve_individual(IndividualName::from_raw(0)),
            Some("a")
        );
        assert_eq!(
            source
                .interner()
                .resolve_individual(IndividualName::from_raw(1)),
            Some("b")
        );

        let ofn = crate::emit::emit(&source);
        let ofn_roundtrip = crate::ofn::parse(&ofn).expect("RDF-derived OFN must parse");
        let xml = crate::xml::emit_owlxml(&source);
        let xml_roundtrip = crate::xml::parse_owlxml(&xml).expect("RDF-derived OWL/XML must parse");
        for roundtrip in [&ofn_roundtrip, &xml_roundtrip] {
            let class_subject = roundtrip.axioms().find_map(|(_, axiom)| match axiom {
                Axiom::ClassAssertion(_, individual) => Some(*individual),
                _ => None,
            });
            let (edge_subject, edge_object) = roundtrip
                .axioms()
                .find_map(|(_, axiom)| match axiom {
                    Axiom::ObjectPropertyAssertion(_, subject, object) => Some((*subject, *object)),
                    _ => None,
                })
                .expect("anonymous object edge");
            assert_eq!(class_subject, Some(edge_subject));
            assert!(roundtrip.interner().is_anonymous_individual(edge_subject));
            assert!(roundtrip.interner().is_anonymous_individual(edge_object));
            assert_ne!(edge_subject, edge_object);
        }
    }

    #[test]
    fn anonymous_data_range_is_preserved_on_property_range() {
        let text = r#"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://x.org/> .

:value a owl:DatatypeProperty ;
    rdfs:range [ owl:oneOf ( "red" "blue" ) ] .
"#;
        let ontology = parse_turtle(text.as_bytes()).unwrap();
        assert!(ontology.axioms().any(|(_, axiom)| matches!(
            axiom,
            Axiom::DataPropertyRange(_, sroiq_syntax::datatype::DataRange::OneOf(values))
                if values.len() == 2
        )));
    }
}
