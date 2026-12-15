//! `Import(...)` directive resolution for multi-file ontologies.
//!
//! Real-world OWL ontologies are usually split across files, with each
//! file declaring its dependencies via `Import(<iri>)` (OFN) or
//! `:Ontology owl:imports <iri>` (RDF). The parsers in [`crate::ofn`]
//! and [`crate::rdf`] record those IRIs on the resulting [`Ontology`]
//! but do not load the targets — that's the job of this module.
//!
//! [`load_with_imports`] takes a single source path, parses it, and
//! recursively follows every recorded import. IRIs are mapped to local
//! file paths by:
//!
//! 1. If the IRI is `file://...`, strip the scheme and use the path.
//! 2. Else, take the URL path component (everything after the
//!    authority) and join it onto the base directory of the entry
//!    file. For example, given an entry file
//!    `/repo/ontologies/main.ofn` and an import IRI of
//!    `http://example.org/imports/codes.owl`, look for
//!    `/repo/ontologies/codes.owl` (last path segment) — and if that
//!    misses, fall through to `imports/codes.owl` and finally
//!    `codes.owl` itself.
//! 3. Try a small set of common extensions (`.ofn`, `.owl`, `.rdf`,
//!    `.ttl`) when the IRI doesn't carry one.
//!
//! Cycles are detected via a visited-IRI set; revisiting an IRI is a
//! no-op rather than an error (real ontologies frequently form
//! diamond-shaped import DAGs).
//!
//! Once resolution finishes, all axioms from every transitively-loaded
//! file are merged into a single [`Ontology`]. The interner is shared
//! across the merge — names that appear in multiple files end up at
//! the same `ConceptName` / `RoleName` / etc.
//!
//! Imports that fail to resolve are reported via [`ImportError`]; the
//! caller can choose to fail-fast or fall back to whatever was loaded.

use std::path::{Path, PathBuf};

use sroiq_syntax::{FxSet, Ontology};

/// An error that can occur while resolving imports.
#[derive(Debug)]
pub enum ImportError {
    /// The entry file or one of its imports failed to parse.
    Parse(String),
    /// An import IRI could not be resolved to a local file.
    Unresolved(String),
}

impl std::fmt::Display for ImportError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Parse(s) => write!(f, "import: {s}"),
            Self::Unresolved(s) => write!(f, "import: cannot resolve `{s}`"),
        }
    }
}

impl std::error::Error for ImportError {}

/// Load `path` and recursively merge every imported ontology.
///
/// The returned [`Ontology`] contains the union of all axioms from the
/// entry file and its transitive imports, with imports resolved
/// relative to the entry file's directory. Cycles (a-imports-b,
/// b-imports-a) terminate after each file is loaded once.
pub fn load_with_imports(path: &Path) -> Result<Ontology, ImportError> {
    let mut visited_paths: FxSet<PathBuf> = FxSet::default();
    let mut merged = Ontology::new();
    let base_dir = path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    visited_paths.insert(canonical);

    let initial = load_one(path)?;
    let entry_imports: Vec<String> = initial.imports().to_vec();
    merge_ontology_into(&mut merged, initial);
    for iri in entry_imports {
        resolve_recursive(&iri, &base_dir, &mut merged, &mut visited_paths)?;
    }
    Ok(merged)
}

fn resolve_recursive(
    iri: &str,
    base_dir: &Path,
    merged: &mut Ontology,
    visited_paths: &mut FxSet<PathBuf>,
) -> Result<(), ImportError> {
    let resolved_path = resolve_iri_to_path(iri, base_dir)
        .ok_or_else(|| ImportError::Unresolved(iri.to_string()))?;
    let canonical = resolved_path
        .canonicalize()
        .unwrap_or_else(|_| resolved_path.clone());
    if !visited_paths.insert(canonical) {
        merged.mark_import_resolved(iri);
        return Ok(());
    }
    let imported = load_one(&resolved_path)?;
    let nested_imports: Vec<String> = imported.imports().to_vec();
    merge_ontology_into(merged, imported);
    merged.mark_import_resolved(iri);
    for nested in nested_imports {
        resolve_recursive(&nested, base_dir, merged, visited_paths)?;
    }
    Ok(())
}

fn load_one(path: &Path) -> Result<Ontology, ImportError> {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    match ext.as_str() {
        "ofn" | "ofunc" => {
            let text = std::fs::read_to_string(path)
                .map_err(|e| ImportError::Parse(format!("read {}: {e}", path.display())))?;
            crate::ofn::parse(&text).map_err(|errs| {
                ImportError::Parse(format!(
                    "{}: {} parse errors (first: {})",
                    path.display(),
                    errs.len(),
                    errs.first()
                        .map(|e| e.to_string())
                        .unwrap_or_else(|| "<none>".into())
                ))
            })
        }
        "rdf" | "owl" | "xml" | "ttl" | "turtle" => crate::rdf::load_path(path)
            .map_err(|e| ImportError::Parse(format!("{}: {e}", path.display()))),
        "owx" => {
            let text = std::fs::read_to_string(path)
                .map_err(|e| ImportError::Parse(format!("read {}: {e}", path.display())))?;
            crate::xml::parse_owlxml(&text)
                .map_err(|e| ImportError::Parse(format!("{}: {e}", path.display())))
        }
        other => Err(ImportError::Parse(format!(
            "{}: unrecognised extension {other}",
            path.display()
        ))),
    }
}

/// Try to map an import IRI onto a local file path.
fn resolve_iri_to_path(iri: &str, base_dir: &Path) -> Option<PathBuf> {
    if let Some(stripped) = iri.strip_prefix("file://") {
        let p = PathBuf::from(stripped);
        if p.exists() {
            return Some(p);
        }
    }

    let path_segment = iri.rsplit('/').next().unwrap_or(iri);
    let candidates = expand_extensions(path_segment, &["ofn", "owl", "rdf", "ttl"]);
    for cand in &candidates {
        let full = base_dir.join(cand);
        if full.exists() {
            return Some(full);
        }
    }

    if let Some(after_authority) = strip_url_authority(iri) {
        let candidates = expand_extensions(after_authority, &["ofn", "owl", "rdf", "ttl"]);
        for cand in &candidates {
            let full = base_dir.join(cand);
            if full.exists() {
                return Some(full);
            }
        }
    }

    None
}

fn strip_url_authority(iri: &str) -> Option<&str> {
    if let Some(rest) = iri.strip_prefix("http://") {
        return Some(rest.split_once('/').map(|(_, p)| p).unwrap_or(rest));
    }
    if let Some(rest) = iri.strip_prefix("https://") {
        return Some(rest.split_once('/').map(|(_, p)| p).unwrap_or(rest));
    }
    None
}

fn expand_extensions(stem: &str, exts: &[&str]) -> Vec<String> {
    let mut out = vec![stem.to_string()];
    if !stem.contains('.') {
        for e in exts {
            out.push(format!("{stem}.{e}"));
        }
    }
    out
}

/// Merge the axioms (and recorded imports) of `imported` into `merged`.
/// Delegates the per-axiom interner remap to the existing parallel-
/// merge plumbing.
/// Merge an already parsed ontology into `target`, remapping all interned
/// names into the target interner.  This is useful to callers that provide
/// their own authenticated import resolver (for example an offline archive
/// map) while retaining the same semantics as [`load_with_imports`].
pub fn merge_ontology_into(target: &mut Ontology, imported: Ontology) {
    target.merge_import_metadata(&imported);
    crate::parallel::merge_chunk_into(target, imported);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declaration_only_imports_preserve_signature_and_resolution_state() {
        let dir = tempfile::tempdir().unwrap();
        let entry = dir.path().join("main.ofn");
        std::fs::write(&entry, "Ontology(Import(<http://x.org/empty.ofn>))").unwrap();
        std::fs::write(dir.path().join("empty.ofn"),
            "Ontology(Declaration(NamedIndividual(<urn:unused>)) Declaration(Class(<urn:unused-class>)))").unwrap();
        let ontology = load_with_imports(&entry).unwrap();
        assert!(ontology.is_empty());
        assert!(ontology.imports_are_resolved());
        assert!(ontology.interner().get_individual("urn:unused").is_some());
        assert!(
            ontology
                .interner()
                .get_concept("urn:unused-class")
                .is_some()
        );
        let rebuilt = ontology.with_replaced_parts(ontology.interner().clone(), vec![]);
        assert_eq!(rebuilt.imports(), ontology.imports());
        assert!(rebuilt.imports_are_resolved());
        let mut merged = Ontology::new();
        merge_ontology_into(&mut merged, ontology);
        assert!(merged.imports_are_resolved());
        merged.add_import("urn:missing");
        assert!(!merged.imports_are_resolved());
    }

    #[test]
    fn load_with_imports_merges_two_ofn_files() {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.ofn");
        let imported = dir.path().join("codes.ofn");
        std::fs::write(
            &main,
            "Prefix(:=<http://x.org/>)\nOntology(\nImport(<http://x.org/codes.ofn>)\nSubClassOf(:A :B)\n)\n",
        )
        .unwrap();
        std::fs::write(
            &imported,
            "Prefix(:=<http://x.org/>)\nOntology(\nSubClassOf(:B :C)\n)\n",
        )
        .unwrap();

        let o = load_with_imports(&main).unwrap();
        assert!(o.imports_are_resolved());
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert_eq!(kinds.iter().filter(|k| **k == "SubClassOf").count(), 2);
        assert_eq!(o.imports().len(), 1);
    }

    #[test]
    fn unresolved_import_returns_error() {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.ofn");
        std::fs::write(
            &main,
            "Prefix(:=<http://x.org/>)\nOntology(\nImport(<http://x.org/missing.ofn>)\nSubClassOf(:A :B)\n)\n",
        )
        .unwrap();
        let err = load_with_imports(&main).unwrap_err();
        assert!(matches!(err, ImportError::Unresolved(_)));
    }

    #[test]
    fn cycle_does_not_loop_forever() {
        // a.ofn imports b.ofn; b.ofn imports a.ofn.
        let dir = tempfile::tempdir().unwrap();
        let a = dir.path().join("a.ofn");
        let b = dir.path().join("b.ofn");
        std::fs::write(
            &a,
            "Prefix(:=<http://x.org/>)\nOntology(\nImport(<http://x.org/b.ofn>)\nSubClassOf(:A :B)\n)\n",
        )
        .unwrap();
        std::fs::write(
            &b,
            "Prefix(:=<http://x.org/>)\nOntology(\nImport(<http://x.org/a.ofn>)\nSubClassOf(:B :C)\n)\n",
        )
        .unwrap();
        let o = load_with_imports(&a).unwrap();
        assert!(o.imports_are_resolved());
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert_eq!(kinds.iter().filter(|k| **k == "SubClassOf").count(), 2);
    }

    #[test]
    fn ofn_imports_owlxml_and_turtle() {
        // Mixed-format imports: an OFN entry file imports both an
        // OWL/XML and a Turtle file. All three formats round-trip
        // through `load_one`'s extension dispatcher and the merged
        // ontology contains every axiom.
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.ofn");
        let codes = dir.path().join("codes.owx");
        let extra = dir.path().join("extra.ttl");
        std::fs::write(
            &main,
            "Prefix(:=<http://x.org/>)\nOntology(\n\
             Import(<http://x.org/codes.owx>)\n\
             Import(<http://x.org/extra.ttl>)\n\
             SubClassOf(:A :B)\n)\n",
        )
        .unwrap();
        std::fs::write(
            &codes,
            r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <SubClassOf>
    <Class IRI="http://x.org/B"/>
    <Class IRI="http://x.org/C"/>
  </SubClassOf>
</Ontology>
"#,
        )
        .unwrap();
        std::fs::write(
            &extra,
            "@prefix : <http://x.org/> .\n\
             @prefix owl: <http://www.w3.org/2002/07/owl#> .\n\
             :C a owl:Class ; owl:disjointWith :D .\n\
             :D a owl:Class .\n",
        )
        .unwrap();

        let merged = load_with_imports(&main).unwrap();
        assert!(merged.imports_are_resolved());
        let kinds: Vec<_> = merged.axioms().map(|(_, a)| a.kind()).collect();
        // Three SubClassOf axioms total: one in main.ofn, one in
        // codes.owx, plus the disjoint-class encoding from extra.ttl.
        assert_eq!(
            kinds.iter().filter(|k| **k == "SubClassOf").count(),
            2,
            "expected 2 SubClassOf axioms (main + codes); got: {kinds:?}"
        );
        assert_eq!(
            kinds.iter().filter(|k| **k == "DisjointClasses").count(),
            1,
            "extra.ttl's disjointWith should produce one DisjointClasses; got: {kinds:?}"
        );
    }
}
