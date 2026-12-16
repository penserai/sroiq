//! Zero-AST streaming RDF loader for high-scale OWL 2 RL ingestion.
//!
//! Streams N-Triples, Turtle, and N-Quads directly from any [`std::io::BufRead`]
//! via `oxttl` into interned `u32` IDs ([`ConceptName`], [`RoleName`],
//! [`IndividualName`]) and a caller-provided [`StreamingAboxSink`], without
//! ever buffering `Vec<oxrdf::Triple>` or materializing `Vec<sroiq_syntax::Axiom>`
//! AST nodes for ABox triples.
//!
//! Designed for 10M–100M+ triple corpora (such as `LUBM-100` / `LUBM-1000`,
//! `Claros`, and `Reactome`) paired with [`sroiq_syntax::Interner`]'s
//! contiguous UTF-8 individual arena and packed `u32` CSR storage.

use crate::rdf::RdfLoadError;
use oxrdf::{NamedOrBlankNode, Term, Triple};
use oxttl::{NQuadsParser, NTriplesParser, TurtleParser};
use sroiq_syntax::{ConceptName, IndividualName, Interner, RoleName};
use std::io::BufRead;

const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
const RDF_FIRST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#first";
const RDF_REST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest";

const RDFS_PREFIX: &str = "http://www.w3.org/2000/01/rdf-schema#";
const OWL_PREFIX: &str = "http://www.w3.org/2002/07/owl#";

const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_SAME_AS: &str = "http://www.w3.org/2002/07/owl#sameAs";
const OWL_DIFFERENT_FROM: &str = "http://www.w3.org/2002/07/owl#differentFrom";

/// Callback sink receiving interned ground ABox facts directly as triples
/// stream off disk, avoiding intermediate `Triple` and `Axiom` AST allocations.
pub trait StreamingAboxSink {
    /// Called for each ground `ClassAssertion(class, individual)`.
    fn on_class_assertion(&mut self, class: ConceptName, individual: IndividualName);

    /// Called for each ground `ObjectPropertyAssertion(role, subject, object)`.
    fn on_role_assertion(
        &mut self,
        role: RoleName,
        subject: IndividualName,
        object: IndividualName,
    );

    /// Called for each ground `SameIndividual([a, b])` (`owl:sameAs`).
    fn on_same_individual(&mut self, a: IndividualName, b: IndividualName) {
        let _ = (a, b);
    }

    /// Called for each ground `DifferentIndividuals([a, b])` (`owl:differentFrom`).
    fn on_different_individuals(&mut self, a: IndividualName, b: IndividualName) {
        let _ = (a, b);
    }
}

/// Configuration for zero-AST streaming ABox ingestion.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct StreamOptions {
    /// When `true` (default), class and object-property IRIs not already
    /// declared in `interner` are interned on the fly. When `false`, only
    /// classes and object properties already registered in `interner` from
    /// the TBox/RBox schema are routed to the sink.
    pub intern_undeclared_vocabulary: bool,
}

impl Default for StreamOptions {
    fn default() -> Self {
        Self {
            intern_undeclared_vocabulary: true,
        }
    }
}

/// Summary statistics returned by zero-AST streaming loaders.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct StreamingLoadStats {
    pub triples_scanned: usize,
    pub class_assertions: usize,
    pub role_assertions: usize,
    pub same_individual: usize,
    pub different_individuals: usize,
    pub skipped_non_abox: usize,
}

/// Stream N-Triples directly from `reader` into `interner` and `sink` with
/// zero `Vec<Triple>` / `Vec<Axiom>` buffering.
pub fn stream_ntriples_abox<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    let mut stats = StreamingLoadStats::default();
    for item in NTriplesParser::new().for_reader(reader) {
        let triple = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        dispatch_triple(&triple, interner, sink, options, &mut stats);
    }
    Ok(stats)
}

/// Stream Turtle directly from `reader` into `interner` and `sink` with zero
/// `Vec<Triple>` / `Vec<Axiom>` buffering.
pub fn stream_turtle_abox<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    let mut stats = StreamingLoadStats::default();
    for item in TurtleParser::new().for_reader(reader) {
        let triple = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        dispatch_triple(&triple, interner, sink, options, &mut stats);
    }
    Ok(stats)
}

/// Stream N-Quads directly from `reader` into `interner` and `sink` (ignoring
/// graph labels) with zero `Vec<Quad>` / `Vec<Axiom>` buffering.
pub fn stream_nquads_abox<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    let mut stats = StreamingLoadStats::default();
    for item in NQuadsParser::new().for_reader(reader) {
        let quad = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        let triple = Triple::new(quad.subject, quad.predicate, quad.object);
        dispatch_triple(&triple, interner, sink, options, &mut stats);
    }
    Ok(stats)
}

#[inline]
fn intern_subject_or_object(node: &NamedOrBlankNode, interner: &mut Interner) -> IndividualName {
    match node {
        NamedOrBlankNode::NamedNode(n) => interner.intern_individual(n.as_str()),
        NamedOrBlankNode::BlankNode(b) => interner.intern_anonymous_individual_with_label(b.as_str()),
    }
}

#[inline]
fn is_meta_vocabulary(iri: &str) -> bool {
    iri.starts_with(OWL_PREFIX) || iri.starts_with(RDFS_PREFIX) || iri == RDF_FIRST || iri == RDF_REST
}

#[inline]
fn dispatch_triple<S: StreamingAboxSink>(
    triple: &Triple,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
    stats: &mut StreamingLoadStats,
) {
    stats.triples_scanned += 1;
    let pred = triple.predicate.as_str();

    if pred == RDF_TYPE {
        let Term::NamedNode(cls_node) = &triple.object else {
            stats.skipped_non_abox += 1;
            return;
        };
        let cls_iri = cls_node.as_str();
        // Skip OWL/RDFS schema declarations (owl:Class, owl:NamedIndividual,
        // owl:ObjectProperty, owl:Ontology, owl:Thing, etc.).
        if cls_iri == OWL_THING || is_meta_vocabulary(cls_iri) {
            stats.skipped_non_abox += 1;
            return;
        }
        let concept = if let Some(c) = interner.get_concept(cls_iri) {
            c
        } else if options.intern_undeclared_vocabulary {
            interner.intern_concept(cls_iri)
        } else {
            stats.skipped_non_abox += 1;
            return;
        };
        let ind = intern_subject_or_object(&triple.subject, interner);
        sink.on_class_assertion(concept, ind);
        stats.class_assertions += 1;
        return;
    }

    if pred == OWL_SAME_AS {
        let obj = match &triple.object {
            Term::NamedNode(n) => interner.intern_individual(n.as_str()),
            Term::BlankNode(b) => interner.intern_anonymous_individual_with_label(b.as_str()),
            Term::Literal(_) => {
                stats.skipped_non_abox += 1;
                return;
            }
        };
        let subj = intern_subject_or_object(&triple.subject, interner);
        sink.on_same_individual(subj, obj);
        stats.same_individual += 1;
        return;
    }

    if pred == OWL_DIFFERENT_FROM {
        let obj = match &triple.object {
            Term::NamedNode(n) => interner.intern_individual(n.as_str()),
            Term::BlankNode(b) => interner.intern_anonymous_individual_with_label(b.as_str()),
            Term::Literal(_) => {
                stats.skipped_non_abox += 1;
                return;
            }
        };
        let subj = intern_subject_or_object(&triple.subject, interner);
        sink.on_different_individuals(subj, obj);
        stats.different_individuals += 1;
        return;
    }

    // Skip schema/annotation predicates and literal-valued data assertions.
    if is_meta_vocabulary(pred) {
        stats.skipped_non_abox += 1;
        return;
    }
    let obj_node = match &triple.object {
        Term::NamedNode(n) => NamedOrBlankNode::NamedNode(n.clone()),
        Term::BlankNode(b) => NamedOrBlankNode::BlankNode(b.clone()),
        Term::Literal(_) => {
            stats.skipped_non_abox += 1;
            return;
        }
    };

    let role = if let Some(r) = interner.get_role(pred) {
        r
    } else if options.intern_undeclared_vocabulary {
        interner.intern_role(pred)
    } else {
        stats.skipped_non_abox += 1;
        return;
    };
    let subj = intern_subject_or_object(&triple.subject, interner);
    let obj = intern_subject_or_object(&obj_node, interner);
    sink.on_role_assertion(role, subj, obj);
    stats.role_assertions += 1;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[derive(Default)]
    struct CollectSink {
        classes: Vec<(ConceptName, IndividualName)>,
        roles: Vec<(RoleName, IndividualName, IndividualName)>,
        same: Vec<(IndividualName, IndividualName)>,
        diff: Vec<(IndividualName, IndividualName)>,
    }

    impl StreamingAboxSink for CollectSink {
        fn on_class_assertion(&mut self, class: ConceptName, individual: IndividualName) {
            self.classes.push((class, individual));
        }

        fn on_role_assertion(
            &mut self,
            role: RoleName,
            subject: IndividualName,
            object: IndividualName,
        ) {
            self.roles.push((role, subject, object));
        }

        fn on_same_individual(&mut self, a: IndividualName, b: IndividualName) {
            self.same.push((a, b));
        }

        fn on_different_individuals(&mut self, a: IndividualName, b: IndividualName) {
            self.diff.push((a, b));
        }
    }

    #[test]
    fn streams_ntriples_and_turtle_without_ast() {
        let nt = r#"
<http://ex.org/alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/Student> .
<http://ex.org/alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#NamedIndividual> .
<http://ex.org/alice> <http://ex.org/takesCourse> <http://ex.org/cs101> .
<http://ex.org/alice> <http://www.w3.org/2000/01/rdf-schema#label> "Alice" .
<http://ex.org/alice> <http://www.w3.org/2002/07/owl#sameAs> <http://ex.org/alice2> .
<http://ex.org/alice> <http://www.w3.org/2002/07/owl#differentFrom> <http://ex.org/bob> .
"#;
        let mut interner = Interner::new();
        let mut sink = CollectSink::default();
        let stats = stream_ntriples_abox(
            Cursor::new(nt.as_bytes()),
            &mut interner,
            &mut sink,
            StreamOptions::default(),
        )
        .unwrap();

        assert_eq!(stats.triples_scanned, 6);
        assert_eq!(stats.class_assertions, 1);
        assert_eq!(stats.role_assertions, 1);
        assert_eq!(stats.same_individual, 1);
        assert_eq!(stats.different_individuals, 1);
        assert_eq!(stats.skipped_non_abox, 2);
        assert_eq!(sink.classes.len(), 1);
        assert_eq!(sink.roles.len(), 1);
        assert_eq!(sink.same.len(), 1);
        assert_eq!(sink.diff.len(), 1);
        assert_eq!(
            interner.resolve_concept(sink.classes[0].0),
            Some("http://ex.org/Student")
        );
        assert_eq!(
            interner.resolve_role(sink.roles[0].0),
            Some("http://ex.org/takesCourse")
        );
    }

    #[test]
    fn streams_turtle_strict_schema_filter() {
        let ttl = r#"
@prefix ex: <http://ex.org/> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
ex:a rdf:type ex:KnownClass , ex:UnknownClass ;
     ex:knownRole ex:b ;
     ex:unknownRole ex:c .
"#;
        let mut interner = Interner::new();
        interner.intern_concept("http://ex.org/KnownClass");
        interner.intern_role("http://ex.org/knownRole");
        let mut sink = CollectSink::default();
        let stats = stream_turtle_abox(
            Cursor::new(ttl.as_bytes()),
            &mut interner,
            &mut sink,
            StreamOptions {
                intern_undeclared_vocabulary: false,
            },
        )
        .unwrap();
        assert_eq!(stats.class_assertions, 1);
        assert_eq!(stats.role_assertions, 1);
        assert_eq!(stats.skipped_non_abox, 2);
    }
}
