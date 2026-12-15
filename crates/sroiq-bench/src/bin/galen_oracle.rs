//! `galen-oracle` — GALEN correctness gate. Classifies GALEN with Enhanced
//! Traversal + incremental ∀-propagation, compares the closed taxonomy against
//! Konclude's against an explicit external reference, and attributes every divergence to
//! either an incremental-∀ bug (FullBfs ≠ Incremental on the pair) or a sroiq
//! core gap (FullBfs == Incremental, both differ from Konclude). The full-BFS
//! differential can't reach GALEN (it never finishes a full classify), but a
//! single named-subsumption probe under FullBfs is cheap, so per-pair
//! attribution is feasible.
//!
//! Builds one markdown report (mirrors `reasoner-agreement`); `--output PATH`
//! writes it to a file instead of stdout. `eprintln!` is used only for fatal
//! errors.
//!
//! Usage: `galen-oracle [ontology.owl.xml] [--output PATH]`

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::ExitCode;

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::oracle::{self, ReasonerVerdict};
use sroiq_conformance::{canonical_facts_from_ontology_with_modes, corpus_path};
use sroiq_syntax::ConceptName;
use sroiq_tableau::{ClassifyAlgo, ForallMode, ReasonerSession};

fn main() -> ExitCode {
    match run() {
        Ok(report) => {
            print!("{report}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("galen-oracle: {e}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<String, String> {
    let mut args = std::env::args().skip(1).peekable();
    let mut path: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--output" => output = Some(PathBuf::from(args.next().ok_or("--output needs a path")?)),
            other => path = Some(PathBuf::from(other)),
        }
    }
    let path = path.unwrap_or_else(|| {
        corpus_path(
            ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        )
    });

    let text =
        std::fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let ontology = sroiq_io::xml::parse_owlxml(&text).map_err(|e| format!("parse: {e:?}"))?;

    let sroiq_facts = canonical_facts_from_ontology_with_modes(
        &ontology,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
    )
    .map_err(|e| format!("sroiq classify: {e:?}"))?;

    let konclude = KoncludeInvocation::detect(&corpus_path(""))
        .ok_or("Konclude not found (run corpus/scripts/download-konclude.sh)")?;
    let konclude_facts = konclude
        .classify_facts(&path)
        .map_err(|e| format!("konclude classify: {e}"))?;

    let report = oracle::compare_with_references(
        &ReasonerVerdict::from_canonical_facts("sroiq", &sroiq_facts),
        &[ReasonerVerdict::from_canonical_facts(
            "konclude",
            &konclude_facts,
        )],
    )
    .map_err(|e| e.to_string())?;

    // Direct-edge divergences, attributed to ∀-mode (bug) vs core (gap).
    let sroiq_only: Vec<_> = sroiq_facts
        .subsumptions
        .difference(&konclude_facts.subsumptions)
        .cloned()
        .collect();
    let konclude_only: Vec<_> = konclude_facts
        .subsumptions
        .difference(&sroiq_facts.subsumptions)
        .cloned()
        .collect();

    let interner = ontology.interner();
    let mut by_iri: std::collections::BTreeMap<String, ConceptName> = Default::default();
    for i in 0..interner.concept_count() {
        let c = ConceptName::from_raw(i as u32);
        if let Some(iri) = interner.resolve_concept(c) {
            by_iri.insert(iri.to_owned(), c);
        }
    }
    let full = ReasonerSession::from_ontology(ontology.clone())
        .map_err(|e| format!("session: {e:?}"))?
        .with_forall_mode(ForallMode::FullBfs);
    let inc = ReasonerSession::from_ontology(ontology.clone())
        .map_err(|e| format!("session: {e:?}"))?
        .with_forall_mode(ForallMode::Incremental);

    let mut diverging: std::collections::BTreeSet<(String, String)> = Default::default();
    diverging.extend(sroiq_only.iter().cloned());
    diverging.extend(konclude_only.iter().cloned());
    let (mut forall_bugs, mut core_gaps, mut unresolved) = (Vec::new(), 0u32, 0u32);
    for (a, b) in &diverging {
        let (Some(&ca), Some(&cb)) = (by_iri.get(a), by_iri.get(b)) else {
            unresolved += 1;
            continue;
        };
        match (
            full.is_named_subsumed_by(ca, cb)
                .and_then(|r| r.try_holds()),
            inc.is_named_subsumed_by(ca, cb).and_then(|r| r.try_holds()),
        ) {
            (Ok(f), Ok(i)) if f != i => forall_bugs.push((a.clone(), b.clone(), f, i)),
            (Ok(_), Ok(_)) => core_gaps += 1,
            _ => unresolved += 1,
        }
    }

    let mut md = String::new();
    let _ = writeln!(
        md,
        "# GALEN correctness — sroiq (ET + incremental ∀) vs Konclude\n"
    );
    let _ = writeln!(md, "- ontology: `{}`", path.display());
    let _ = writeln!(
        md,
        "- sroiq direct subsumptions: {}",
        sroiq_facts.subsumptions.len()
    );
    let _ = writeln!(
        md,
        "- konclude direct subsumptions: {}",
        konclude_facts.subsumptions.len()
    );
    let _ = writeln!(
        md,
        "- closed differences from reference: {}",
        report.missing.len() + report.unexpected.len()
    );
    let _ = writeln!(
        md,
        "\n## Divergence attribution (per direct edge, FullBfs vs Incremental probe)\n"
    );
    let _ = writeln!(
        md,
        "- **incremental-∀ bugs (FullBfs ≠ Incremental): {}**",
        forall_bugs.len()
    );
    let _ = writeln!(
        md,
        "- sroiq-core gaps (FullBfs == Incremental, both ≠ Konclude): {core_gaps}"
    );
    let _ = writeln!(md, "- unresolved (name/probe error): {unresolved}");
    if forall_bugs.is_empty() && unresolved == 0 {
        let _ = writeln!(
            md,
            "\n✓ No incremental-∀ bug: every divergence is FullBfs==Incremental — \
             the incremental change is verdict-equivalent on GALEN; the gaps are sroiq core."
        );
    } else if forall_bugs.is_empty() {
        let _ = writeln!(
            md,
            "\nUnresolved probes remain; propagation-mode equivalence is unverified."
        );
    } else {
        let _ = writeln!(md, "\n✗ INCREMENTAL-∀ BUGS:");
        for (a, b, f, i) in &forall_bugs {
            let _ = writeln!(md, "  - ({a} ⊑ {b}) FullBfs={f} Incremental={i}");
        }
    }
    let _ = writeln!(md, "\n## sroiq-only direct edges ({})\n", sroiq_only.len());
    for (a, b) in sroiq_only.iter().take(60) {
        let _ = writeln!(md, "  - {a} ⊑ {b}");
    }
    let _ = writeln!(
        md,
        "\n## konclude-only direct edges ({})\n",
        konclude_only.len()
    );
    for (a, b) in konclude_only.iter().take(60) {
        let _ = writeln!(md, "  - {a} ⊑ {b}");
    }

    if let Some(out) = output {
        std::fs::write(&out, &md).map_err(|e| format!("write {}: {e}", out.display()))?;
        return Ok(format!("wrote report to {}\n", out.display()));
    }
    Ok(md)
}
