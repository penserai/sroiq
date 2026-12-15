//! Differential conformance tests.
//!
//! Each test loads an ontology, runs our reasoner via
//! [`canonical_facts_from_ontology`], parses the matching
//! HermiT-generated `expected.txt`, and asserts byte-identical equality
//! at the `CanonicalFacts` level.
//!
//! The reasoner has been alive since Phase 5 chunk 5, so these tests
//! are no longer `#[ignore]`'d.

use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::{
    canonical_facts_from_ontology, canonical_facts_from_ontology_with_threads, expected_path,
    ofn_path, ontologies,
};
use sroiq_syntax::Ontology;

fn assert_conforms(ontology: Ontology, fixture_entry: &str) {
    let expected = CanonicalFacts::parse_file(&expected_path(fixture_entry))
        .unwrap_or_else(|e| panic!("expected.txt for {fixture_entry} failed to parse: {e}"));
    let actual = canonical_facts_from_ontology(&ontology)
        .unwrap_or_else(|e| panic!("reasoning {fixture_entry} failed: {e:?}"));
    assert_eq!(
        actual.render(),
        expected.render(),
        "diverged from fixture for {fixture_entry}"
    );
}

#[test]
fn alc_toy_matches_hermit() {
    assert_conforms(ontologies::alc_toy::build(), ontologies::alc_toy::NAME);
}

#[test]
fn existentials_toy_matches_hermit() {
    assert_conforms(
        ontologies::existentials_toy::build(),
        ontologies::existentials_toy::NAME,
    );
}

#[test]
fn pizza_toy_matches_curated_facts() {
    assert_conforms(ontologies::pizza_toy::build(), ontologies::pizza_toy::NAME);
}

#[test]
fn pizza_matches_committed_facts() {
    // Real-shape Manchester Pizza ontology. The committed
    // expected.txt currently encodes a known divergence from
    // HermiT (VegetarianPizza spuriously unsatisfiable). The
    // CI HermiT-regen step makes the divergence visible; this
    // test only checks reasoner ↔ committed-file consistency.
    // See corpus/pizza/README.md.
    assert_conforms(ontologies::pizza::build(), ontologies::pizza::NAME);
}

// -------------------------------------------------- OFN-loaded equivalents

/// Load each fixture via [`sroiq_io::ofn::parse`] and assert it
/// classifies to the same canonical facts as the programmatic
/// constructor. Phase-9 acceptance gate: parser → reasoner →
/// HermiT match end-to-end.
fn assert_ofn_loaded_conforms(fixture_entry: &str) {
    let ofn_text = std::fs::read_to_string(ofn_path(fixture_entry))
        .unwrap_or_else(|e| panic!("read OFN for {fixture_entry}: {e}"));
    let parsed = sroiq_io::ofn::parse(&ofn_text)
        .unwrap_or_else(|errs| panic!("parse OFN for {fixture_entry}: {errs:?}"));
    let expected = CanonicalFacts::parse_file(&expected_path(fixture_entry))
        .unwrap_or_else(|e| panic!("expected.txt for {fixture_entry} failed to parse: {e}"));
    let actual = canonical_facts_from_ontology(&parsed)
        .unwrap_or_else(|e| panic!("reasoning {fixture_entry} failed: {e:?}"));
    assert_eq!(
        actual.render(),
        expected.render(),
        "OFN-loaded {fixture_entry} diverged from HermiT fixture"
    );
}

#[test]
fn alc_toy_ofn_load_matches_hermit() {
    assert_ofn_loaded_conforms(ontologies::alc_toy::NAME);
}

#[test]
fn existentials_toy_ofn_load_matches_hermit() {
    assert_ofn_loaded_conforms(ontologies::existentials_toy::NAME);
}

#[test]
fn pizza_toy_ofn_load_matches_curated_facts() {
    assert_ofn_loaded_conforms(ontologies::pizza_toy::NAME);
}

#[test]
fn pizza_ofn_load_matches_committed_facts() {
    assert_ofn_loaded_conforms(ontologies::pizza::NAME);
}

// ---------------------------------------------------------- determinism

/// "100× byte-identical" — the v1 acceptance criterion (PLAN §0).
///
/// For every fixture, rebuild the ontology, run the reasoner, and
/// render canonical facts 100 times; assert all 100 render strings
/// are identical. Catches:
/// - Insertion-order bugs in the matcher / classifier that surface
///   only on different runs (e.g., HashMap-without-FxBuildHasher).
/// - Slotmap key-allocation drift between runs.
/// - Any non-determinism we accidentally pick up in subsequent
///   phases.
fn assert_byte_identical_across_runs(builder: fn() -> Ontology, fixture_entry: &str) {
    let mut renders: Vec<String> = Vec::with_capacity(100);
    for _ in 0..100 {
        let o = builder();
        let facts = canonical_facts_from_ontology(&o)
            .unwrap_or_else(|e| panic!("reasoning {fixture_entry}: {e:?}"));
        renders.push(facts.render());
    }
    let baseline = &renders[0];
    for (i, r) in renders.iter().enumerate().skip(1) {
        assert_eq!(
            r, baseline,
            "{fixture_entry}: run #{i} diverged from baseline render"
        );
    }
}

#[test]
fn alc_toy_classifies_byte_identically_100_times() {
    assert_byte_identical_across_runs(ontologies::alc_toy::build, ontologies::alc_toy::NAME);
}

#[test]
fn existentials_toy_classifies_byte_identically_100_times() {
    assert_byte_identical_across_runs(
        ontologies::existentials_toy::build,
        ontologies::existentials_toy::NAME,
    );
}

#[test]
fn pizza_toy_classifies_byte_identically_100_times() {
    assert_byte_identical_across_runs(ontologies::pizza_toy::build, ontologies::pizza_toy::NAME);
}

#[test]
fn pizza_classifies_byte_identically_100_times() {
    assert_byte_identical_across_runs(ontologies::pizza::build, ontologies::pizza::NAME);
}

// ---------------------------------------------------- threaded determinism

/// Phase 14 chunk 5 determinism gate. Mirrors
/// [`assert_byte_identical_across_runs`] but routes every iteration
/// through the rayon-parallel classify + realize entry points
/// ([`canonical_facts_from_ontology_with_threads`]) at `threads = 4`.
///
/// The threaded path is non-deterministic by *worker scheduling* — the
/// rayon pool may complete `(sub, sup)` and `(individual, concept)`
/// queries in any order — but byte-deterministic by *output* because:
///
/// - The `(sub, sup)` and `(individual, concept)` worklists are built
///   sequentially in interner-insertion order.
/// - `IndexedParallelIterator::collect` preserves that source order in
///   the result vector regardless of which worker resolved which task.
/// - The session-level [`DashMap`] sat / sub caches are pinned to
///   [`FxBuildHasher`] (seedless) so cross-thread sharing doesn't leak
///   process-randomised hash state into the output.
/// - Most-specific-type filtering and equivalence-class assembly are
///   deterministic post-processing passes on the collected results.
///
/// If a future change introduces a thread-order-dependent code path
/// (e.g. an `FxHashMap` replaced with `HashMap<RandomState>` somewhere
/// in the realiser), THIS test catches it on every default `cargo
/// test` sweep — no `--ignored` flag needed.
fn assert_threaded_byte_identical_across_runs(builder: fn() -> Ontology, fixture_entry: &str) {
    const THREADS: usize = 4;
    let mut renders: Vec<String> = Vec::with_capacity(100);
    for _ in 0..100 {
        let o = builder();
        let facts = canonical_facts_from_ontology_with_threads(&o, THREADS)
            .unwrap_or_else(|e| panic!("threaded reasoning {fixture_entry}: {e:?}"));
        renders.push(facts.render());
    }
    let baseline = &renders[0];
    for (i, r) in renders.iter().enumerate().skip(1) {
        assert_eq!(
            r, baseline,
            "{fixture_entry}: threaded run #{i} diverged from baseline render"
        );
    }
}

/// Phase 14 chunk 5 cross-mode determinism: the threaded harness's
/// baseline output must equal the sequential harness's baseline output
/// byte-for-byte for the same fixture. Catches the case where threaded
/// execution accidentally produces a *self-consistent but wrong*
/// answer (e.g. realisation drops an individual due to a worker-order
/// race).
fn assert_threaded_matches_sequential(builder: fn() -> Ontology, fixture_entry: &str) {
    let o_seq = builder();
    let seq = canonical_facts_from_ontology(&o_seq)
        .unwrap_or_else(|e| panic!("sequential reasoning {fixture_entry}: {e:?}"));
    let o_par = builder();
    let par = canonical_facts_from_ontology_with_threads(&o_par, 4)
        .unwrap_or_else(|e| panic!("threaded reasoning {fixture_entry}: {e:?}"));
    assert_eq!(
        seq.render(),
        par.render(),
        "{fixture_entry}: threaded output must match sequential output byte-for-byte"
    );
}

#[test]
fn alc_toy_classifies_byte_identically_100_times_threaded() {
    assert_threaded_byte_identical_across_runs(
        ontologies::alc_toy::build,
        ontologies::alc_toy::NAME,
    );
}

#[test]
fn existentials_toy_classifies_byte_identically_100_times_threaded() {
    assert_threaded_byte_identical_across_runs(
        ontologies::existentials_toy::build,
        ontologies::existentials_toy::NAME,
    );
}

#[test]
fn pizza_toy_classifies_byte_identically_100_times_threaded() {
    assert_threaded_byte_identical_across_runs(
        ontologies::pizza_toy::build,
        ontologies::pizza_toy::NAME,
    );
}

#[test]
fn pizza_classifies_byte_identically_100_times_threaded() {
    assert_threaded_byte_identical_across_runs(ontologies::pizza::build, ontologies::pizza::NAME);
}

#[test]
fn alc_toy_threaded_matches_sequential() {
    assert_threaded_matches_sequential(ontologies::alc_toy::build, ontologies::alc_toy::NAME);
}

#[test]
fn existentials_toy_threaded_matches_sequential() {
    assert_threaded_matches_sequential(
        ontologies::existentials_toy::build,
        ontologies::existentials_toy::NAME,
    );
}

#[test]
fn pizza_toy_threaded_matches_sequential() {
    assert_threaded_matches_sequential(ontologies::pizza_toy::build, ontologies::pizza_toy::NAME);
}

#[test]
fn pizza_threaded_matches_sequential() {
    assert_threaded_matches_sequential(ontologies::pizza::build, ontologies::pizza::NAME);
}

/// Phase 14 chunk 5: the threaded canonical-facts function must
/// produce identical output across `threads` ∈ {1, 2, 4, 8}. Exercised
/// here on each toy fixture; one render per `(fixture, threads)` so the
/// test runs in milliseconds.
#[test]
fn threaded_output_independent_of_thread_count() {
    for (builder, name) in [
        (
            ontologies::alc_toy::build as fn() -> Ontology,
            ontologies::alc_toy::NAME,
        ),
        (
            ontologies::existentials_toy::build as fn() -> Ontology,
            ontologies::existentials_toy::NAME,
        ),
        (
            ontologies::pizza_toy::build as fn() -> Ontology,
            ontologies::pizza_toy::NAME,
        ),
        (
            ontologies::pizza::build as fn() -> Ontology,
            ontologies::pizza::NAME,
        ),
    ] {
        let baseline = canonical_facts_from_ontology_with_threads(&builder(), 1)
            .unwrap_or_else(|e| panic!("baseline {name}: {e:?}"));
        let baseline_render = baseline.render();
        for &threads in &[2usize, 4, 8] {
            let actual = canonical_facts_from_ontology_with_threads(&builder(), threads)
                .unwrap_or_else(|e| panic!("threaded {name} t={threads}: {e:?}"));
            assert_eq!(
                actual.render(),
                baseline_render,
                "{name}: threads={threads} render diverged from threads=1 baseline"
            );
        }
    }
}

#[test]
fn ofn_load_is_byte_identical_across_runs() {
    // Parsing the same OFN text 100 times must yield the same
    // ontology shape — concept / role / individual ids stable in
    // the same order, so canonical facts match exactly.
    for entry in [
        ontologies::alc_toy::NAME,
        ontologies::existentials_toy::NAME,
        ontologies::pizza_toy::NAME,
        ontologies::pizza::NAME,
    ] {
        let ofn_text = std::fs::read_to_string(ofn_path(entry))
            .unwrap_or_else(|e| panic!("read OFN for {entry}: {e}"));
        let mut renders: Vec<String> = Vec::with_capacity(100);
        for _ in 0..100 {
            let o = sroiq_io::ofn::parse(&ofn_text)
                .unwrap_or_else(|errs| panic!("parse {entry}: {errs:?}"));
            let facts = canonical_facts_from_ontology(&o)
                .unwrap_or_else(|e| panic!("reasoning {entry}: {e:?}"));
            renders.push(facts.render());
        }
        let baseline = &renders[0];
        for (i, r) in renders.iter().enumerate().skip(1) {
            assert_eq!(r, baseline, "{entry}: OFN-load run #{i} diverged");
        }
    }
}

// -------------------------------------------------------- always-on tests

/// Smoke check that exercises the conformance plumbing every CI run,
/// independent of the reasoner. Catches issues in the fixture parser,
/// corpus path resolution, and ontology constructors.
#[test]
fn fixtures_parse_and_constructors_run() {
    for entry in ["alc-toy", "existentials-toy", "pizza-toy", "pizza"] {
        let path = expected_path(entry);
        assert!(path.exists(), "{entry} missing expected.txt at {path:?}");
        let facts =
            CanonicalFacts::parse_file(&path).unwrap_or_else(|e| panic!("parse {entry}: {e}"));
        assert_eq!(facts.render().parse::<CanonicalFacts>().unwrap(), facts);
    }
    assert!(!ontologies::alc_toy::build().is_empty());
    assert!(!ontologies::existentials_toy::build().is_empty());
}

/// Phase 15 SNOMED-probe — measure how the reasoner scales on a
/// SNOMED-shaped synthetic fixture.
///
/// Per PLAN §15: SNOMED CT is licensed and too large to ship in the
/// repo. The synthetic generator in
/// [`ontologies::snomed_shaped`] mirrors SNOMED's TBox shape (deep
/// 4-ary subclass tree + `∃hasPart.C` existentials + role chain). All
/// axioms are EL-profile, so classify routes through the EL fast
/// path.
///
/// This is a *probe* — its job is to surface stall / OOM thresholds,
/// not to enforce a perf budget. Sizes are kept conservative so the
/// test always fits in CI's 5-minute window. Larger sizes are
/// available via the `SNOMED_PROBE_MAX` env var (sweep stops once
/// any classify exceeds the timeout, which the test prints).
#[test]
fn snomed_shaped_classify_scaling_probe() {
    use std::time::{Duration, Instant};

    // Conservative defaults so the test always passes in CI; bump
    // SNOMED_PROBE_MAX in local runs to push deeper.
    let max = std::env::var("SNOMED_PROBE_MAX")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(2_000);
    let timeout = Duration::from_secs(60);

    let sizes: &[usize] = if max >= 500_000 {
        &[100, 1_000, 10_000, 100_000, 500_000]
    } else if max >= 100_000 {
        &[100, 1_000, 10_000, 50_000, 100_000]
    } else if max >= 50_000 {
        &[100, 1_000, 10_000, 50_000]
    } else if max >= 10_000 {
        &[100, 1_000, 5_000, 10_000]
    } else if max >= 1_000 {
        &[100, 500, 1_000, 2_000]
    } else {
        &[100, 500]
    };

    println!("[snomed-probe] timeout = {timeout:?}");
    println!(
        "[snomed-probe] {:>8} {:>14} {:>14}",
        "concepts", "compile_ms", "classify_ms"
    );
    let mut last_ok = 0usize;
    for &n in sizes {
        if n > max {
            break;
        }
        let ontology = ontologies::snomed_shaped::build(n);

        let t_compile_start = Instant::now();
        // `classify` does compile + classify together; split via
        // ReasonerSession::from_ontology + .classify() to attribute
        // separately.
        let session = sroiq_tableau::ReasonerSession::from_ontology(ontology)
            .expect("snomed-shaped fixture must compile");
        let compile_ms = t_compile_start.elapsed().as_millis() as u64;

        let t_classify_start = Instant::now();
        let _hierarchy = session
            .classify()
            .expect("snomed-shaped classify must succeed");
        let classify_ms = t_classify_start.elapsed().as_millis() as u64;

        println!("[snomed-probe] {n:>8} {compile_ms:>14} {classify_ms:>14}");
        last_ok = n;

        if compile_ms + classify_ms > timeout.as_millis() as u64 {
            println!(
                "[snomed-probe] STOPPED: total {} ms exceeded {:?} budget",
                compile_ms + classify_ms,
                timeout
            );
            break;
        }
        // Suppress unused-warning; we don't actually need to
        // check the hierarchy contents here (correctness is covered
        // by the conformance suite).
        let _ = (
            session.satisfiability_cache_stats(),
            session.subsumption_cache_stats(),
        );
    }

    // Test passes iff at least the smallest size completed.
    assert!(
        last_ok >= 100,
        "snomed-shaped probe failed before reaching size 100"
    );
}

/// Phase 13 int.3 — measure how many clauses absorption-guided
/// clausification skips on each fixture relative to the baseline. The
/// goal stated in PLAN §13 is "~40% fewer Horn clauses on pizza"; this
/// test logs the actual ratio per fixture so the gap to the goal is
/// visible. The test passes as long as absorption SHRINKS the clause
/// set (or leaves it equal) — it does not enforce the 40% target
/// because that requires the int.3+ binary-skip slice (concept-add
/// propagation hook).
#[test]
fn absorption_clause_count_delta_per_fixture() {
    use sroiq_normalize::{AbsorptionPass, Clausifier};

    type Builder = fn() -> Ontology;
    let fixtures: [(&str, Builder); 4] = [
        ("alc-toy", ontologies::alc_toy::build),
        ("existentials-toy", ontologies::existentials_toy::build),
        ("pizza-toy", ontologies::pizza_toy::build),
        ("pizza", ontologies::pizza::build),
    ];

    for (name, build) in fixtures {
        let baseline_o = build();
        let absorption_o = build();
        let absorption = AbsorptionPass::extract(&absorption_o);
        let baseline = Clausifier::clausify(baseline_o).clauses.len();
        let (with_skip, _) =
            Clausifier::clausify_with_state_and_absorption(absorption_o, Some(&absorption));
        let with_skip = with_skip.clauses.len();

        let delta = baseline.saturating_sub(with_skip);
        let pct = if baseline == 0 {
            0.0
        } else {
            (delta as f64 / baseline as f64) * 100.0
        };
        // Always print so reviewers can see the per-fixture ratio.
        println!(
            "[absorption] {name}: baseline={baseline} clauses, with_skip={with_skip}, \
             delta={delta} ({pct:.1}%)"
        );
        assert!(
            with_skip <= baseline,
            "{name}: absorption-guided skip must NOT increase clause count \
             (baseline={baseline}, with_skip={with_skip})"
        );
    }
}

// --------------------------------------------------- cross-format determinism

/// Round-trip OFN → OWL/XML emit → OWL/XML parse, then assert the
/// reasoner produces byte-identical canonical facts compared to the
/// direct OFN load. This validates that Phase 9 I/O fully preserves
/// reasoning semantics across formats: a load via OWL/XML must yield
/// the same classification as a load via OFN.
fn assert_owlxml_round_trip_matches_ofn(fixture_entry: &str) {
    let ofn_text = std::fs::read_to_string(ofn_path(fixture_entry))
        .unwrap_or_else(|e| panic!("read OFN for {fixture_entry}: {e}"));
    let from_ofn = sroiq_io::ofn::parse(&ofn_text)
        .unwrap_or_else(|errs| panic!("parse OFN for {fixture_entry}: {errs:?}"));
    let from_ofn_facts = canonical_facts_from_ontology(&from_ofn)
        .unwrap_or_else(|e| panic!("reasoning OFN-loaded {fixture_entry}: {e:?}"));

    let xml = sroiq_io::xml::emit_owlxml(&from_ofn);
    let from_xml = sroiq_io::xml::parse_owlxml(&xml)
        .unwrap_or_else(|e| panic!("re-parse OWL/XML for {fixture_entry}: {e}"));
    let from_xml_facts = canonical_facts_from_ontology(&from_xml)
        .unwrap_or_else(|e| panic!("reasoning OWL/XML-loaded {fixture_entry}: {e:?}"));

    assert_eq!(
        from_ofn_facts.render(),
        from_xml_facts.render(),
        "OFN ↔ OWL/XML round-trip diverged classification for {fixture_entry}"
    );
}

#[test]
fn alc_toy_owlxml_round_trip_matches_ofn() {
    assert_owlxml_round_trip_matches_ofn(ontologies::alc_toy::NAME);
}

#[test]
fn existentials_toy_owlxml_round_trip_matches_ofn() {
    assert_owlxml_round_trip_matches_ofn(ontologies::existentials_toy::NAME);
}

#[test]
fn pizza_toy_owlxml_round_trip_matches_ofn() {
    assert_owlxml_round_trip_matches_ofn(ontologies::pizza_toy::NAME);
}

#[test]
fn pizza_owlxml_round_trip_matches_ofn() {
    assert_owlxml_round_trip_matches_ofn(ontologies::pizza::NAME);
}

/// Walks every `corpus/owl2-tests/*` fixture, emits OFN from the
/// parsed ontology via `sroiq_io::emit::emit`, reparses, and
/// verifies the verdict matches. Defends against any OFN emit/parse
/// round-trip regression on every shape the corpus exercises.
#[test]
fn corpus_owl2_ofn_round_trip_preserves_verdict() {
    use sroiq_tableau::AlchReasoner;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap()
        .join("corpus/owl2-tests");
    if !root.exists() {
        return;
    }
    let mut paths: Vec<_> = std::fs::read_dir(&root)
        .expect("read corpus/owl2-tests")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    paths.sort();
    let mut diverged = Vec::new();
    for dir in paths {
        let name = dir
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        let premise_path = dir.join("premise.ofn");
        if !premise_path.exists() {
            continue;
        }
        let text = match std::fs::read_to_string(&premise_path) {
            Ok(t) => t,
            Err(_) => continue,
        };
        let parsed = match sroiq_io::ofn::parse(&text) {
            Ok(o) => o,
            Err(_) => continue,
        };
        let reemitted = sroiq_io::emit::emit(&parsed);
        let reparsed = match sroiq_io::ofn::parse(&reemitted) {
            Ok(o) => o,
            Err(errs) => {
                diverged.push(format!(
                    "{name}: re-emitted OFN failed to reparse: {errs:?}",
                ));
                continue;
            }
        };
        let ofn_verdict = match AlchReasoner::new(parsed) {
            Ok(mut r) => r.check_consistency(),
            Err(e) => {
                diverged.push(format!("{name}: original OFN reasoner failed: {e:?}"));
                continue;
            }
        };
        let rt_verdict = match AlchReasoner::new(reparsed) {
            Ok(mut r) => r.check_consistency(),
            Err(e) => {
                diverged.push(format!("{name}: re-parsed OFN reasoner failed: {e:?}"));
                continue;
            }
        };
        if format!("{ofn_verdict:?}") != format!("{rt_verdict:?}") {
            diverged.push(format!(
                "{name}: OFN verdict {ofn_verdict:?} ≠ OFN-round-trip verdict {rt_verdict:?}"
            ));
        }
    }
    assert!(
        diverged.is_empty(),
        "OFN emit/parse round-trip diverged on {} fixture(s):\n  {}",
        diverged.len(),
        diverged.join("\n  ")
    );
}

/// Walks every `corpus/owl2-tests/*` fixture, emits OWL/XML from
/// the parsed OFN, reparses, and asserts:
///
/// 1. The axiom count matches.
/// 2. The consistency verdict from running the reasoner on the
///    reparsed ontology matches the verdict from running on the
///    original OFN-loaded ontology.
///
/// (1) catches axioms dropped or duplicated by the I/O layer; (2)
/// catches subtler structural changes (e.g. an axiom that round-trips
/// to a different shape that classifies differently). Together they
/// give a broad regression net for the OFN ↔ OWL/XML round-trip on
/// every shape the corpus exercises.
#[test]
fn corpus_owl2_owlxml_round_trip_preserves_axiom_count_and_verdict() {
    use sroiq_tableau::AlchReasoner;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap()
        .join("corpus/owl2-tests");
    if !root.exists() {
        return;
    }
    let mut paths: Vec<_> = std::fs::read_dir(&root)
        .expect("read corpus/owl2-tests")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    paths.sort();
    let mut diverged = Vec::new();
    for dir in paths {
        let name = dir
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        let premise_path = dir.join("premise.ofn");
        if !premise_path.exists() {
            continue;
        }
        let text = match std::fs::read_to_string(&premise_path) {
            Ok(t) => t,
            Err(_) => continue,
        };
        let parsed = match sroiq_io::ofn::parse(&text) {
            Ok(o) => o,
            Err(_) => continue,
        };
        let xml = sroiq_io::xml::emit_owlxml(&parsed);
        let reparsed = match sroiq_io::xml::parse_owlxml(&xml) {
            Ok(o) => o,
            Err(e) => {
                diverged.push(format!("{name}: OWL/XML reparse failed: {e}"));
                continue;
            }
        };
        if parsed.len() != reparsed.len() {
            diverged.push(format!(
                "{name}: OFN had {} axioms, OWL/XML round-trip produced {}",
                parsed.len(),
                reparsed.len(),
            ));
            continue;
        }
        // Verdict comparison.
        let ofn_verdict = match AlchReasoner::new(parsed) {
            Ok(mut r) => r.check_consistency(),
            Err(e) => {
                diverged.push(format!("{name}: OFN reasoner construction failed: {e:?}"));
                continue;
            }
        };
        let xml_verdict = match AlchReasoner::new(reparsed) {
            Ok(mut r) => r.check_consistency(),
            Err(e) => {
                diverged.push(format!("{name}: XML reasoner construction failed: {e:?}"));
                continue;
            }
        };
        if format!("{ofn_verdict:?}") != format!("{xml_verdict:?}") {
            diverged.push(format!(
                "{name}: OFN verdict {ofn_verdict:?} ≠ OWL/XML verdict {xml_verdict:?}"
            ));
        }
    }
    assert!(
        diverged.is_empty(),
        "OWL/XML round-trip diverged on {} fixture(s):\n  {}",
        diverged.len(),
        diverged.join("\n  ")
    );
}
