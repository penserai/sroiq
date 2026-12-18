//! I/O for SROIQ ontologies — Phase 9 of the master plan.
//!
//! Currently ships an OWL 2 Functional Syntax (OFN) parser. RDF/XML
//! and Turtle support are scheduled for follow-up chunks; the public
//! API is shaped so they can plug in without changing call sites.
//!
//! # Quick start
//!
//! ```no_run
//! use sroiq_io::ofn;
//!
//! let text = std::fs::read_to_string("ontology.ofn").unwrap();
//! match ofn::parse(&text) {
//!     Ok(ontology) => { let _ = ontology; }
//!     Err(errors) => {
//!         for err in errors {
//!             eprintln!("{err}");
//!         }
//!     }
//! }
//! ```
//!
//! # OFN coverage
//!
//! - Prefix declarations and prefixed names (`pizza:Margherita`,
//!   the empty prefix `:`).
//! - Full-IRI references (`<http://example.org/Pizza>`).
//! - `Ontology(<iri>? <iri>? axiom*)` — the version-IRI is parsed and
//!   discarded since [`sroiq_syntax::Ontology`] doesn't carry it.
//! - `Declaration(...)` for Class / ObjectProperty / NamedIndividual /
//!   AnnotationProperty / DataProperty / Datatype: all interned, the
//!   no-axiom shapes are silently skipped (declarations don't add
//!   axioms in the W3C model).
//! - Class axioms: `SubClassOf`, `EquivalentClasses`, `DisjointClasses`.
//! - Object-property axioms: `SubObjectPropertyOf` (including
//!   `ObjectPropertyChain`), `EquivalentObjectProperties`,
//!   `DisjointObjectProperties`, `InverseObjectProperties`,
//!   `ObjectPropertyDomain`, `ObjectPropertyRange`,
//!   `FunctionalObjectProperty`, `InverseFunctionalObjectProperty`,
//!   `ReflexiveObjectProperty`, `IrreflexiveObjectProperty`,
//!   `SymmetricObjectProperty`, `AsymmetricObjectProperty`,
//!   `TransitiveObjectProperty`.
//! - ABox: `ClassAssertion`, `ObjectPropertyAssertion`,
//!   `NegativeObjectPropertyAssertion`, `SameIndividual`,
//!   `DifferentIndividuals`, including document-local
//!   `AnonymousIndividual(_:nodeId)` references.
//! - Class expressions: `ObjectIntersectionOf`, `ObjectUnionOf`,
//!   `ObjectComplementOf`, `ObjectSomeValuesFrom`,
//!   `ObjectAllValuesFrom`, `ObjectMinCardinality`,
//!   `ObjectMaxCardinality`, `ObjectExactCardinality`,
//!   `ObjectHasSelf`, `ObjectOneOf`, plus the keywords
//!   `owl:Thing` (⊤) and `owl:Nothing` (⊥).
//! - Object-property expressions: named, `ObjectInverseOf`.
//! - Annotation axioms (`AnnotationAssertion`, `AnnotationPropertyDomain`,
//!   `AnnotationPropertyRange`, `SubAnnotationPropertyOf`): silently
//!   skipped. Annotations on axioms (`Annotation(...)` blocks inside
//!   axiom calls) are skipped.
//!
//! Out of scope for this chunk:
//!
//! - Datatype / data-property / data-range expressions (Phase 10).
//! - `Import(...)` directives (require multi-file resolution).
//! - OWL/XML and RDF/XML formats.

pub mod emit;
pub mod imports;
pub mod ofn;
pub mod parallel;
pub mod rdf;
pub mod stream_rl;
pub mod xml;

pub use imports::{ImportError, load_with_imports, merge_ontology_into};
pub use stream_rl::{
    ParallelStreamOptions, StreamOptions, StreamingAboxSink, StreamingLoadStats,
    stream_nquads_abox, stream_nquads_abox_parallel, stream_nquads_slice_parallel,
    stream_ntriples_abox, stream_ntriples_abox_parallel, stream_ntriples_slice_parallel,
    stream_turtle_abox,
};
pub use xml::{XmlParseError, emit_owlxml, parse_owlxml};
