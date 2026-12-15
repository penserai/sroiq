//! How much of GALEN is in the Horn-SHIF consequence fragment? A high fraction
//! predicts a large classification speedup (the tableau residue stays tiny).
//! See `docs/design/sroiq-reasoner/SHIF_CONSEQUENCE_CLASSIFICATION.md`.
//!
//! `#[ignore]` — needs the downloaded GALEN bundle. Run:
//!   cargo test -p sroiq-conformance --test galen_shif_fragment -- --ignored --nocapture

use std::collections::{BTreeMap, BTreeSet};

use sroiq_syntax::ConceptName;

#[test]
#[ignore = "needs the downloaded GALEN bundle; manual"]
fn galen_horn_shif_fraction() {
    let path = format!(
        "{}/../../corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");

    let (in_frag, total) = sroiq_tableau::shif::shif_horn_fraction(&o);
    let residue = total - in_frag;
    eprintln!(
        "GALEN Horn-SHIF fragment: {in_frag}/{total} axioms in-fragment ({:.2}%), residue = {residue}",
        100.0 * in_frag as f64 / total as f64
    );
    // Also break the residue down by axiom kind so we know what the tableau
    // coupling must cover.
    let mut residue_kinds: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, ax) in o.axioms() {
        if !sroiq_tableau::shif::is_axiom_in_shif_horn(ax) {
            *residue_kinds.entry(ax.kind()).or_default() += 1;
        }
    }
    for (kind, n) in &residue_kinds {
        eprintln!("  residue {kind}: {n}");
    }
    assert!(in_frag > 0);
}

/// DIAGNOSTIC (not a soundness gate): `shif::classify` vs sroiq's own
/// Enhanced-Traversal classifier on GALEN.
///
/// IMPORTANT: sroiq-ET is **not** a sound+complete oracle on GALEN — it has 68
/// core gaps vs Konclude (`galen-oracle`), i.e. it MISSES real definitional
/// subsumptions (e.g. `CapsuleOfKnee ⊑ SynovialJointCapsule`) that both
/// Konclude and the EL-completion-based `shif` correctly derive. So a closure
/// diff against ET conflates "shif found an ET gap" (good) with real divergence.
/// The AUTHORITATIVE soundness/completeness gate is the `galen-shif-konclude`
/// bin in `sroiq-bench`, which diffs shif against Konclude (proven: shif-only =
/// 0 → SOUND; konclude-only = 27 → the `∃r⁻`+functional residue).
///
/// This test therefore only ASSERTS sanity (shif runs, classifies a sane
/// taxonomy) and PRINTS the shif-vs-ET divergence as a diagnostic of ET's gaps.
///
/// Run:
///   cargo test -p sroiq-conformance --test galen_shif_fragment \
///       galen_shif_vs_et_diagnostic -- --ignored --nocapture
#[test]
#[ignore = "needs the downloaded GALEN bundle; slow (ET ground truth); manual"]
fn galen_shif_vs_et_diagnostic() {
    let path = format!(
        "{}/../../corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");

    // The SHIF consequence path — the thing under test. Time it and
    // flush immediately so its numbers show even while the oracle runs.
    let t0 = std::time::Instant::now();
    let shif = sroiq_tableau::shif::classify(&o).unwrap();
    let shif_secs = t0.elapsed().as_secs_f64();
    eprintln!(
        "shif::classify(GALEN): {:.3}s, {} direct edges, {} unsat, {} equiv-classes",
        shif_secs,
        shif.direct_subsumptions.len(),
        shif.unsatisfiable.len(),
        shif.equivalence_classes.len(),
    );

    // Ground truth: Enhanced Traversal + incremental ∀ — the only
    // classify path that finishes on GALEN in seconds (Matrix is the
    // naive 263K-pair backward prober and takes 20+ minutes). ET is
    // cross-checked byte-identical to Matrix by the `et_matches_matrix`
    // gate, so it is a sound oracle. Its transitive CLOSURE is cached to
    // /tmp (keyed on concept ids, which are stable for a given parse) so
    // iterating on the SHIF rules doesn't pay the ~18s ET cost each run.
    let cache = std::path::Path::new("/tmp/galen_oracle_closure.txt");
    let matrix_cl: BTreeSet<(ConceptName, ConceptName)> = if cache.exists() {
        let s = std::fs::read_to_string(cache).expect("read closure cache");
        s.lines()
            .filter_map(|l| {
                let mut it = l.split_whitespace();
                let a: u32 = it.next()?.parse().ok()?;
                let b: u32 = it.next()?.parse().ok()?;
                Some((ConceptName::from_raw(a), ConceptName::from_raw(b)))
            })
            .collect()
    } else {
        let t1 = std::time::Instant::now();
        let matrix = sroiq_tableau::classify_with_algo_and_forall(
            &o,
            sroiq_tableau::ClassifyAlgo::EnhancedTraversal,
            sroiq_tableau::ForallMode::Incremental,
        )
        .expect("ET classify");
        eprintln!(
            "oracle (ET+incremental): {:.3}s",
            t1.elapsed().as_secs_f64()
        );
        let cl = closure(&matrix);
        let mut buf = String::new();
        for (a, b) in &cl {
            use std::fmt::Write as _;
            let _ = writeln!(buf, "{} {}", a.as_u32(), b.as_u32());
        }
        std::fs::write(cache, buf).expect("write closure cache");
        cl
    };

    // Closure diff vs sroiq-ET. Labels reflect that ET is NOT a sound oracle
    // here: `shif-extra` is mostly shif correctly deriving ET's known core gaps
    // (verified against Konclude by `galen-shif-konclude`), and `shif-missing`
    // is shif's genuine `∃r⁻`+functional residue.
    let shif_cl = closure(&shif);
    let shif_extra: Vec<_> = shif_cl.difference(&matrix_cl).collect();
    let shif_missing: Vec<_> = matrix_cl.difference(&shif_cl).collect();

    let names = o.interner();
    let show = |a: ConceptName, b: ConceptName| {
        format!(
            "{} ⊑ {}",
            names.resolve_concept(a).unwrap_or("?"),
            names.resolve_concept(b).unwrap_or("?")
        )
    };
    eprintln!(
        "GALEN CLOSURE: shif {} pairs, sroiq-ET {} pairs",
        shif_cl.len(),
        matrix_cl.len()
    );
    eprintln!(
        "  shif-extra (vs ET; expect ET-gap hits, e.g. CapsuleOfKnee⊑SynovialJointCapsule): {}",
        shif_extra.len()
    );
    eprintln!(
        "  shif-missing (vs ET; shif's ∃r⁻+functional residue): {}",
        shif_missing.len()
    );
    for &&(a, b) in shif_extra.iter().take(25) {
        eprintln!("  SHIF-EXTRA   {}", show(a, b));
    }
    for &&(a, b) in shif_missing.iter().take(25) {
        eprintln!("  SHIF-MISSING {}", show(a, b));
    }

    // Sanity only — the authoritative SOUNDNESS gate is `galen-shif-konclude`.
    // (ET is incomplete on GALEN, so a byte-identical assertion here would be
    // both wrong-oracle and unachievable.)
    assert!(
        shif_cl.len() > 25_000,
        "shif produced a degenerate taxonomy ({} closure pairs)",
        shif_cl.len()
    );
}

/// Pinpoints the CapsuleOfKnee soundness divergence: queries the FULL SROIQ
/// reasoner (ground truth, Konclude-verified on GALEN) for each suspect
/// subsumption, and reports what `shif`'s saturation believes, so we know
/// whether shif over-derives (unsound) or the closure helper mis-reconstructs.
#[test]
#[ignore = "needs the downloaded GALEN bundle; manual diagnostic"]
fn galen_capsule_of_knee_diagnosis() {
    let path = format!(
        "{}/../../corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");
    let interner = o.interner();
    let by_short = |short: &str| -> ConceptName {
        for i in 0..interner.concept_count() {
            let c = ConceptName::from_raw(i as u32);
            if let Some(iri) = interner.resolve_concept(c)
                && iri.rsplit(['#', '/']).next() == Some(short)
            {
                return c;
            }
        }
        panic!("concept {short} not found");
    };

    let pairs = [
        ("CapsuleOfKnee", "JointCapsule"),
        ("CapsuleOfKnee", "SynovialJointCapsule"),
        ("CapsuleOfKnee", "FibrousMembrane"),
        ("KneeJointCavity", "JointCavity"),
        ("KneeJoint", "Joint"),
    ];

    // Full SROIQ reasoner — sound ground truth, one cheap query at a time.
    let session = sroiq_tableau::ReasonerSession::from_ontology(o.clone()).expect("session");
    eprintln!("=== full SROIQ reasoner (ground truth) ===");
    for (a, b) in pairs {
        let r = session
            .is_named_subsumed_by(by_short(a), by_short(b))
            .map(|v| v.holds());
        eprintln!("  {a} ⊑ {b} : {r:?}");
    }

    // What shif's saturation believes (closure from its hierarchy).
    let shif = sroiq_tableau::shif::classify(&o).unwrap();
    let shif_cl = closure(&shif);
    eprintln!("=== shif saturation belief ===");
    for (a, b) in pairs {
        let has = shif_cl.contains(&(by_short(a), by_short(b)));
        eprintln!("  {a} ⊑ {b} : {has}");
    }
}

/// Full transitive subsumption closure of `h` (every `(a, b)` with
/// `a ⊑ b`, `a ≠ b`), folding equivalence classes in as mutual
/// subsumption. Lets the gate distinguish unsoundness from
/// incompleteness independent of the transitive-reduction shape.
fn closure(h: &sroiq_tableau::ClassHierarchy) -> BTreeSet<(ConceptName, ConceptName)> {
    let mut supers: BTreeMap<ConceptName, Vec<ConceptName>> = BTreeMap::new();
    for &(sub, sup) in &h.direct_subsumptions {
        supers.entry(sub).or_default().push(sup);
    }
    for class in &h.equivalence_classes {
        for &a in class {
            for &b in class {
                if a != b {
                    supers.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut out: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
    for &start in &h.concepts {
        let mut seen: BTreeSet<ConceptName> = BTreeSet::new();
        let mut stack: Vec<ConceptName> = supers.get(&start).cloned().unwrap_or_default();
        while let Some(n) = stack.pop() {
            if n == start || !seen.insert(n) {
                continue;
            }
            out.insert((start, n));
            if let Some(ss) = supers.get(&n) {
                stack.extend(ss.iter().copied());
            }
        }
    }
    out
}
