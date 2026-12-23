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
pub use xml::{XmlParseError, emit_owlxml, parse_owlxml, parse_owlxml_reader};

/// Stream-load an OWL ontology from disk using bounded-memory [`std::io::BufReader`]
/// parsers (sniffing the first 4 KiB to select OWL/XML, wave-parallel/serial OFN,
/// RDF/XML, or Turtle without loading the full raw file text into RAM).
pub fn load_path_streaming(path: &std::path::Path) -> Result<sroiq_syntax::Ontology, String> {
    use std::io::{BufReader, Read};

    let meta = std::fs::metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    let file_len = meta.len();
    let mut sniff_file =
        std::fs::File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut head_buf = vec![0u8; 4096.min(file_len as usize)];
    let n = sniff_file
        .read(&mut head_buf)
        .map_err(|e| format!("read {}: {e}", path.display()))?;
    head_buf.truncate(n);
    drop(sniff_file);

    let head = String::from_utf8_lossy(&head_buf);
    let trimmed = head.trim_start_matches('\u{feff}').trim_start();
    let content_is_ofn = trimmed.starts_with("Prefix(") || trimmed.starts_with("Ontology(");
    let content_is_xml = trimmed.starts_with("<?xml")
        || trimmed.starts_with("<Ontology")
        || trimmed.starts_with("<rdf:RDF");
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();

    let open_reader = || -> Result<BufReader<std::fs::File>, String> {
        let f = std::fs::File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
        Ok(BufReader::with_capacity(256 * 1024, f))
    };

    if content_is_ofn {
        let use_parallel =
            file_len >= 5 * 1024 * 1024 && std::env::var("SROIQ_SERIAL_PARSE").is_err();
        let reader = open_reader()?;
        return if use_parallel {
            parallel::parse_reader(reader)
                .map_err(|errs| format!("parse OFN {}: {errs:?}", path.display()))
        } else {
            ofn::parse_reader(reader)
                .map_err(|errs| format!("parse OFN {}: {errs:?}", path.display()))
        };
    }

    if content_is_xml || matches!(ext.as_str(), "owl" | "xml" | "owx" | "rdf") {
        // Try streaming OWL/XML first (unless clearly `<rdf:RDF`), then streaming RDF/XML.
        if !trimmed.starts_with("<rdf:RDF") {
            let reader = open_reader()?;
            if let Ok(ont) = xml::parse_owlxml_reader(reader) {
                return Ok(ont);
            }
        }
        let reader = open_reader()?;
        if let Ok(ont) = rdf::parse_rdfxml_reader(reader) {
            return Ok(ont);
        }
    }

    if matches!(ext.as_str(), "ttl" | "turtle") {
        let reader = open_reader()?;
        return rdf::parse_turtle_reader(reader)
            .map_err(|e| format!("parse Turtle {}: {e}", path.display()));
    }

    // Fallback order for ambiguous extensions: OFN -> OWL/XML -> RDF/XML -> Turtle.
    if let Ok(ont) = ofn::parse_reader(open_reader()?) {
        return Ok(ont);
    }
    if let Ok(ont) = xml::parse_owlxml_reader(open_reader()?) {
        return Ok(ont);
    }
    if let Ok(ont) = rdf::parse_rdfxml_reader(open_reader()?) {
        return Ok(ont);
    }
    if let Ok(ont) = rdf::parse_turtle_reader(open_reader()?) {
        return Ok(ont);
    }
    Err(format!("failed to stream-parse {}", path.display()))
}
