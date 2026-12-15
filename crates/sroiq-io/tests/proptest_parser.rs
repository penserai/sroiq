//! Property tests for the OFN parser.
//!
//! These properties exist to catch regressions that hand-written
//! tests miss — specifically, that the parser handles arbitrary
//! input gracefully (returns `Ok` or `Err`, never panics or
//! stack-overflows) and that valid round-trips through the lexer
//! preserve key invariants.
//!
//! Run with `cargo test -p sroiq-io --test proptest_parser`.
//! Each property generates 256 random cases by default; tweak via
//! `PROPTEST_CASES`.

use proptest::prelude::*;
use sroiq_io::ofn;

// Arbitrary `String` input must never cause `parse` to panic.
//
// Defends against parser bugs that would otherwise show up only
// on malicious or corrupted input — out-of-bounds slicing, integer
// overflow on a numeric literal, a panicking unwrap on a
// non-UTF-8 boundary, an unbounded recursion. Any of these would
// be a denial-of-service vector against a server-side reasoner.
proptest! {
    #![proptest_config(ProptestConfig {
        cases: 1024,
        ..ProptestConfig::default()
    })]

    #[test]
    fn parse_does_not_panic_on_arbitrary_input(input in ".{0,2048}") {
        // Result is Ok or Err — we don't care which, only that
        // the call doesn't unwind.
        let _ = ofn::parse(&input);
    }
}

// Random sequences of well-formed OFN tokens followed by random
// closing parens should still terminate the parser within the
// recursion-depth budget. This stresses the recovery path that
// closes unmatched parens during error sync.
proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    #[test]
    fn parse_does_not_panic_on_paren_storms(
        prefix in "Prefix\\(:=<http://x.org/>\\)\nOntology\\(",
        depth in 0u32..=600,
        suffix in "\\)+",
    ) {
        let mut text = String::with_capacity(prefix.len() + depth as usize * 2 + suffix.len());
        text.push_str(&prefix);
        for _ in 0..depth {
            text.push('(');
        }
        text.push_str(&suffix);
        let _ = ofn::parse(&text);
    }
}

// A small grammar of well-formed `SubClassOf` axioms over a
// shared prefix should always parse without error and produce a
// matching number of axioms.
proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    #[test]
    fn well_formed_subclass_axioms_round_trip(
        names in proptest::collection::vec("[A-Z][a-z]{0,8}", 2..=12),
        pairs in proptest::collection::vec((0usize..12, 0usize..12), 1..=20),
    ) {
        // Build an ontology of `SubClassOf(:Ai :Bj)` axioms.
        let mut text = String::from("Prefix(:=<http://x.org/>)\nOntology(\n");
        let mut count = 0;
        for &(i, j) in &pairs {
            if i < names.len() && j < names.len() && i != j {
                text.push_str(&format!("SubClassOf(:{} :{})\n", names[i], names[j]));
                count += 1;
            }
        }
        text.push_str(")\n");
        let parsed = ofn::parse(&text).expect("well-formed input must parse");
        prop_assert_eq!(parsed.len(), count);
    }
}

// OWL/XML emit ↔ parse round-trip property: emitting a parsed OFN
// ontology and reparsing the OWL/XML output must yield the same
// axiom count. Catches regressions in either side of the OWL/XML I/O.
proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    #[test]
    fn owlxml_emit_parse_round_trip_subclass(
        names in proptest::collection::vec("[A-Z][a-z]{0,8}", 2..=8),
        pairs in proptest::collection::vec((0usize..8, 0usize..8), 1..=10),
    ) {
        let mut text = String::from("Prefix(:=<http://x.org/>)\nOntology(\n");
        let mut count = 0;
        for &(i, j) in &pairs {
            if i < names.len() && j < names.len() && i != j {
                text.push_str(&format!("SubClassOf(:{} :{})\n", names[i], names[j]));
                count += 1;
            }
        }
        text.push_str(")\n");
        let original = ofn::parse(&text).expect("well-formed input must parse");

        let xml = sroiq_io::xml::emit_owlxml(&original);
        let reparsed = sroiq_io::xml::parse_owlxml(&xml)
            .expect("emitted OWL/XML must reparse");
        prop_assert_eq!(reparsed.len(), count);
    }

    /// Arbitrary `String` input must never panic the OWL/XML parser.
    /// Same defence-in-depth invariant the OFN parser already
    /// upholds.
    #[test]
    fn owlxml_parse_does_not_panic(input in ".{0,2048}") {
        let _ = sroiq_io::xml::parse_owlxml(&input);
    }
}

// RDF/XML and Turtle defence-in-depth: arbitrary input must never
// panic the loader. oxrdfxml and oxttl ship with their own internal
// validation, but we exercise the hand-rolled OWL-mapping layer
// (`triples_to_ontology`) on whatever escapes those parsers.
proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        ..ProptestConfig::default()
    })]

    #[test]
    fn turtle_parse_does_not_panic(input in ".{0,2048}") {
        let _ = sroiq_io::rdf::parse_turtle(input.as_bytes());
    }

    #[test]
    fn rdfxml_parse_does_not_panic(input in ".{0,2048}") {
        let _ = sroiq_io::rdf::parse_rdfxml(input.as_bytes());
    }
}
