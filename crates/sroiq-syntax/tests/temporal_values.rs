//! Independent OWL/XSD examples for identity versus timeline comparison.

use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::{
    CheckerError, CheckerRegistry, DataRange, Datatype, DatatypeChecker, DateTimeChecker, Facet,
    Literal,
};

fn bound(facet: Facet, lexical: &str) -> [(Facet, Literal); 1] {
    [(facet, Literal::typed(lexical, Datatype::DateTime))]
}

#[test]
fn offset_identity_and_facet_equality_are_separate() {
    let checker = DateTimeChecker::new();
    let left = "1956-06-25T04:00:00-05:00";
    let right = "1956-06-25T10:00:00+01:00";
    assert!(!checker.value_eq(left, right));
    for facet in [Facet::MinInclusive, Facet::MaxInclusive] {
        assert_eq!(checker.matches_facets(left, &bound(facet, right)), Ok(true));
    }
    for facet in [Facet::MinExclusive, Facet::MaxExclusive] {
        assert_eq!(
            checker.matches_facets(left, &bound(facet, right)),
            Ok(false)
        );
    }
    let registry = CheckerRegistry::new();
    let left = Literal::typed(left, Datatype::DateTime);
    let right = Literal::typed(right, Datatype::DateTimeStamp);
    assert_eq!(finite_value_eq(&left, &right, &registry), Ok(false));
    assert_eq!(
        DataRange::OneOf(vec![left]).satisfies(&right, &registry),
        Ok(false)
    );
}

#[test]
fn same_offset_lexical_aliases_keep_one_owl_value() {
    let checker = DateTimeChecker::new();
    let registry = CheckerRegistry::new();
    for (left, right) in [
        ("2026-09-19T00:00:00Z", "2026-09-19T00:00:00.000+00:00"),
        ("2026-09-19T00:00:00-00:00", "2026-09-19T00:00:00Z"),
        ("2024-02-29T24:00:00.000-07:00", "2024-03-01T00:00:00-07:00"),
        ("0000-12-31T24:00:00", "0001-01-01T00:00:00"),
        ("-0000-01-01T00:00:00Z", "0000-01-01T00:00:00Z"),
    ] {
        assert!(checker.value_eq(left, right), "{left} / {right}");
        assert_eq!(
            finite_value_eq(
                &Literal::typed(left, Datatype::DateTime),
                &Literal::typed(right, Datatype::DateTime),
                &registry,
            ),
            Ok(true),
        );
        let canonical = checker
            .canonical_lexical(left)
            .unwrap_or_else(|| left.to_owned());
        assert!(checker.is_valid_lexical(&canonical));
        assert!(checker.value_eq(left, &canonical));
    }
}

#[test]
fn mixed_timezone_presence_is_incomparable_at_and_within_fourteen_hours() {
    let checker = DateTimeChecker::new();
    let local = "2026-09-19T14:00:00";
    for zoned in [
        "2026-09-19T00:00:00Z",
        "2026-09-19T14:00:00Z",
        "2026-09-20T04:00:00Z",
    ] {
        assert!(!checker.value_eq(local, zoned));
        for facet in [
            Facet::MinInclusive,
            Facet::MaxInclusive,
            Facet::MinExclusive,
            Facet::MaxExclusive,
        ] {
            assert_eq!(
                checker.matches_facets(local, &bound(facet, zoned)),
                Ok(false)
            );
            assert_eq!(
                checker.matches_facets(zoned, &bound(facet, local)),
                Ok(false)
            );
        }
    }
    assert_eq!(
        checker.matches_facets(
            local,
            &bound(Facet::MinExclusive, "2026-09-18T23:59:59.99999999999Z")
        ),
        Ok(true),
    );
    assert_eq!(
        checker.matches_facets(
            local,
            &bound(Facet::MaxExclusive, "2026-09-20T04:00:00.00000000001Z")
        ),
        Ok(true),
    );
    assert_eq!(
        checker.matches_facets(
            "2026-09-19T14:00:00",
            &bound(Facet::MinExclusive, "2026-09-19T13:59:59.99999999999")
        ),
        Ok(true),
    );
}

#[test]
fn arbitrary_fractional_precision_never_rounds_distinct_values_together() {
    let checker = DateTimeChecker::new();
    let left = "2026-09-19T00:00:00.1234567890123456789012345678901Z";
    let right = "2026-09-19T00:00:00.1234567890123456789012345678902Z";
    assert!(checker.is_valid_lexical(left));
    assert!(checker.is_valid_lexical(right));
    assert!(!checker.value_eq(left, right));
    assert_eq!(
        checker.matches_facets(left, &bound(Facet::MaxExclusive, right)),
        Ok(true)
    );
    assert_eq!(
        checker.matches_facets(right, &bound(Facet::MinExclusive, left)),
        Ok(true)
    );
    let registry = CheckerRegistry::new();
    assert_eq!(
        finite_value_eq(
            &Literal::typed(left, Datatype::DateTime),
            &Literal::typed(right, Datatype::DateTime),
            &registry,
        ),
        Ok(false),
    );
}

#[test]
fn strict_xsd_calendar_grammar_rejects_iso_extensions() {
    let checker = DateTimeChecker::new();
    for lexical in [
        "2026-W38-6T00:00:00Z",
        "2026-262T00:00:00Z",
        "20260919T000000Z",
        "2026-09-19t00:00:00Z",
        "2026-09-19T00:00:00z",
        "2026-09-19 00:00:00Z",
        "2026-09-19T00:00Z",
        "2026-09-19T00:00:00+1400",
        "2026-09-19T00:00:00+14:01",
        "2026-09-19T00:00:00+15:00",
        "2026-09-19T00:00:00+00:60",
        "2026-09-19T00:00:60Z",
        "2026-09-19T24:00:00.00001Z",
        "2026-09-19T24:00:01Z",
        "2026-09-19T24:01:00Z",
        "+2026-09-19T00:00:00Z",
        "02026-09-19T00:00:00Z",
        "2026-09-19T00:00:00.Z",
        "1900-02-29T00:00:00Z",
        "2026-04-31T00:00:00Z",
        "\u{00a0}2026-09-19T00:00:00Z",
    ] {
        assert!(!checker.is_valid_lexical(lexical), "accepted {lexical}");
    }
    for lexical in [
        "0000-02-29T00:00:00Z",
        "2000-02-29T24:00:00.000Z",
        "2026-09-19T00:00:00+14:00",
        "2026-09-19T00:00:00-14:00",
        "\t2026-09-19T00:00:00Z\r\n",
        "12345678901234567890-09-19T00:00:00Z",
        "-12345678901234567890-09-19T00:00:00Z",
    ] {
        assert!(checker.is_valid_lexical(lexical), "rejected {lexical}");
    }
}

#[test]
fn temporal_facet_bounds_validate_their_own_datatype() {
    let checker = DateTimeChecker::new_dt_stamp();
    // The constraining value must belong to the base value space, so a
    // timezone-absent dateTime cannot bound a dateTimeStamp restriction.
    for facet in [
        Facet::MinInclusive,
        Facet::MinExclusive,
        Facet::MaxInclusive,
        Facet::MaxExclusive,
    ] {
        assert!(matches!(
            checker.matches_facets("2026-09-20T00:00:00Z", &bound(facet, "2026-09-19T00:00:00")),
            Err(CheckerError::BadFacetBound { .. }),
        ));
    }
    for invalid in [
        Literal::typed("2026-09-19T00:00:00Z", Datatype::String),
        Literal::typed("2026-09-19T00:00:00", Datatype::DateTimeStamp),
    ] {
        assert!(matches!(
            checker.matches_facets("2026-09-20T00:00:00Z", &[(Facet::MinInclusive, invalid)]),
            Err(CheckerError::BadFacetBound { .. }),
        ));
    }
}
