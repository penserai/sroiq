use super::*;

fn budget() -> Budget<'static> {
    Budget {
        limits: ImplicationLimits::default(),
        token: None,
        work: 0,
        bytes: 0,
    }
}

#[test]
fn ieee_bridges_keep_nan_signed_zero_and_discrete_gaps_distinct() {
    for base in [Datatype::Float, Datatype::Double] {
        let literal = |s: &str| Literal::typed(s, base.clone());
        let range = |facets: Vec<(Facet, Literal)>| DataRange::Restriction {
            base: base.clone(),
            facets,
        };
        let all = DataRange::Datatype(base.clone());
        let ordered = range(vec![(Facet::MinInclusive, literal("-INF"))]);
        let zeros = range(vec![
            (Facet::MinInclusive, literal("0")),
            (Facet::MaxInclusive, literal("-0")),
        ]);
        let flipped = range(vec![
            (Facet::MinInclusive, literal("-0")),
            (Facet::MaxInclusive, literal("0")),
        ]);
        let next = if base == Datatype::Float {
            f32::from_bits(1f32.to_bits() + 1).to_string()
        } else {
            f64::from_bits(1f64.to_bits() + 1).to_string()
        };
        let gap = range(vec![
            (Facet::MinExclusive, literal("1")),
            (Facet::MaxExclusive, literal(&next)),
        ]);
        let cases = vec![
            (all.clone(), ordered.clone(), false),
            (ordered.clone(), all.clone(), true),
            (zeros.clone(), flipped, true),
            (DataRange::OneOf(vec![literal("NaN")]), all.clone(), true),
            (
                DataRange::OneOf(vec![literal("NaN")]),
                ordered.clone(),
                false,
            ),
            (DataRange::OneOf(vec![literal("0")]), zeros.clone(), true),
            (zeros.clone(), DataRange::OneOf(vec![literal("0")]), false),
            (all.clone(), DataRange::Datatype(Datatype::OwlReal), false),
            (gap, DataRange::Datatype(Datatype::String), true),
        ];
        for (from, to, expected) in cases {
            let proof = propose_range(&from, &to, &mut budget(), 0).unwrap();
            assert_eq!(proof.is_some(), expected, "{from:?} <= {to:?}");
            if let Some(proof) = proof {
                assert!(verify_range(&from, &to, &proof, &mut budget(), 0).unwrap());
            }
        }
        assert!(
            !verify_range(
                &all,
                &ordered,
                &RangeProof::RestrictionSubsumes,
                &mut budget(),
                0
            )
            .unwrap()
        );
        let bad = range(vec![
            (Facet::MinInclusive, literal("NaN")),
            (Facet::Length, Literal::int_literal("1")),
        ]);
        assert!(
            propose_range(&bad, &bad, &mut budget(), 0)
                .unwrap()
                .is_none()
        );
        assert!(!verify_range(&bad, &bad, &RangeProof::Reflexive, &mut budget(), 0).unwrap());
    }
    assert!(
        propose_range(
            &DataRange::Datatype(Datatype::Float),
            &DataRange::Datatype(Datatype::Double),
            &mut budget(),
            0
        )
        .unwrap()
        .is_none()
    );
}

fn restricted(base: Datatype, facets: &[(Facet, &str)]) -> DataRange {
    DataRange::Restriction {
        base,
        facets: facets
            .iter()
            .map(|(facet, value)| (*facet, Literal::int_literal(*value)))
            .collect(),
    }
}

#[test]
fn binary_length_bridges_match_octet_membership_exhaustively() {
    let registry = CheckerRegistry::new();
    for base in [Datatype::HexBinary, Datatype::Base64Binary] {
        let mut ranges = vec![DataRange::Datatype(base.clone())];
        for lower in 0..=4 {
            ranges.push(restricted(
                base.clone(),
                &[(Facet::MinLength, &lower.to_string())],
            ));
            for upper in 0..=4 {
                ranges.push(restricted(
                    base.clone(),
                    &[
                        (Facet::MinLength, &lower.to_string()),
                        (Facet::MaxLength, &upper.to_string()),
                    ],
                ));
            }
            ranges.push(restricted(
                base.clone(),
                &[(Facet::Length, &lower.to_string())],
            ));
        }
        // These lengths contain a representative of every interval partition
        // induced by the facets above, including the unbounded tail.
        let values: Vec<_> = (0..=5)
            .map(|len| {
                let hex = "00".repeat(len);
                let base64 = match len {
                    0 => "",
                    1 => "AA==",
                    2 => "AAA=",
                    3 => "AAAA",
                    4 => "AAAAAA==",
                    5 => "AAAAAAA=",
                    _ => unreachable!(),
                };
                Literal::typed(
                    if base == Datatype::HexBinary {
                        hex
                    } else {
                        base64.to_owned()
                    },
                    base.clone(),
                )
            })
            .collect();
        for from in &ranges {
            for to in &ranges {
                let expected = values.iter().all(|value| {
                    !from.satisfies(value, &registry).unwrap()
                        || to.satisfies(value, &registry).unwrap()
                });
                let proof = propose_range(from, to, &mut budget(), 0).unwrap();
                assert_eq!(proof.is_some(), expected, "{from:?} <= {to:?}");
                if let Some(proof) = proof {
                    assert!(verify_range(from, to, &proof, &mut budget(), 0).unwrap());
                } else {
                    assert!(
                        !verify_range(from, to, &RangeProof::RestrictionSubsumes, &mut budget(), 0)
                            .unwrap()
                    );
                }
            }
        }
    }
}

#[test]
fn binary_bridges_reject_cross_carriers_bad_facets_and_bad_lexicals() {
    for (base, other, valid, alias, invalid) in [
        (
            Datatype::HexBinary,
            Datatype::Base64Binary,
            "aaff",
            "AAFF",
            "abc",
        ),
        (
            Datatype::Base64Binary,
            Datatype::HexBinary,
            "AA==",
            " AA== ",
            "AB==",
        ),
    ] {
        let one = DataRange::OneOf(vec![Literal::typed(valid, base.clone())]);
        let aliases = DataRange::OneOf(vec![Literal::typed(alias, base.clone())]);
        let proof = propose_range(&one, &aliases, &mut budget(), 0)
            .unwrap()
            .unwrap();
        assert!(verify_range(&one, &aliases, &proof, &mut budget(), 0).unwrap());
        let from = restricted(base.clone(), &[(Facet::Length, "1")]);
        let to = restricted(other, &[(Facet::Length, "1")]);
        assert!(
            propose_range(&from, &to, &mut budget(), 0)
                .unwrap()
                .is_none()
        );
        for forged in [
            RangeProof::RestrictionSubsumes,
            RangeProof::EmptySource,
            RangeProof::DatatypeSubtype,
        ] {
            assert!(!verify_range(&from, &to, &forged, &mut budget(), 0).unwrap());
        }
        let malformed = [
            DataRange::OneOf(vec![Literal::typed(invalid, base.clone())]),
            restricted(base.clone(), &[(Facet::Length, "-1")]),
            restricted(base.clone(), &[(Facet::Length, "18446744073709551616")]),
            restricted(base.clone(), &[(Facet::MinInclusive, "1")]),
            DataRange::Restriction {
                base: base.clone(),
                facets: vec![(Facet::Pattern, Literal::string_literal(".*"))],
            },
            DataRange::Restriction {
                base: base.clone(),
                facets: vec![(Facet::Length, Literal::string_literal("1"))],
            },
        ];
        for invalid in malformed {
            assert!(
                propose_range(&invalid, &invalid, &mut budget(), 0)
                    .unwrap()
                    .is_none()
            );
            assert!(
                !verify_range(&invalid, &invalid, &RangeProof::Reflexive, &mut budget(), 0)
                    .unwrap()
            );
        }
        // Comparing huge lengths must not allocate an octet string or overflow.
        let huge = restricted(base.clone(), &[(Facet::Length, "18446744073709551615")]);
        let wide = restricted(base, &[(Facet::MinLength, "1")]);
        let proof = propose_range(&huge, &wide, &mut budget(), 0)
            .unwrap()
            .unwrap();
        assert!(verify_range(&huge, &wide, &proof, &mut budget(), 0).unwrap());
    }
}
