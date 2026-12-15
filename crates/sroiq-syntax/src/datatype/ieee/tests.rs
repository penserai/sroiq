use super::*;
use crate::datatype::{CheckerRegistry, DataRange, DatatypeChecker};

fn bound(base: &Datatype, text: &str) -> Literal {
    Literal::typed(text, base.clone())
}

#[test]
fn ieee_facets_match_native_comparisons_at_special_values_and_adjacent_points() {
    for base in [Datatype::Float, Datatype::Double] {
        let (tiny, next, largest) = if base == Datatype::Float {
            (
                f32::from_bits(1).to_string(),
                f32::from_bits(1f32.to_bits() + 1).to_string(),
                f32::MAX.to_string(),
            )
        } else {
            (
                f64::from_bits(1).to_string(),
                f64::from_bits(1f64.to_bits() + 1).to_string(),
                f64::MAX.to_string(),
            )
        };
        let texts = vec![
            "-INF".to_owned(),
            format!("-{largest}"),
            "-1".to_owned(),
            format!("-{tiny}"),
            "-0".to_owned(),
            "0".to_owned(),
            tiny,
            "1".to_owned(),
            next,
            largest,
            "INF".to_owned(),
            "NaN".to_owned(),
        ];
        let values: Vec<_> = texts.iter().map(|t| bound(&base, t)).collect();
        let checker: Box<dyn DatatypeChecker> = if base == Datatype::Float {
            Box::new(FloatChecker)
        } else {
            Box::new(DoubleChecker)
        };
        for lower in &values {
            for upper in &values {
                for low_facet in [Facet::MinInclusive, Facet::MinExclusive] {
                    for high_facet in [Facet::MaxInclusive, Facet::MaxExclusive] {
                        let facets = vec![(low_facet, lower.clone()), (high_facet, upper.clone())];
                        let domain = IeeeDomain::restriction(&base, &facets).unwrap();
                        for value in &values {
                            assert_eq!(
                                domain.contains_literal(value).unwrap(),
                                checker.matches_facets(&value.lexical, &facets).unwrap(),
                                "{base:?} {facets:?} {value:?}"
                            );
                        }
                        let complement = domain.complement().unwrap();
                        assert_eq!(
                            domain.cardinality() + complement.cardinality(),
                            IeeeDomain::for_datatype(&base).unwrap().cardinality()
                        );
                        for key in domain.candidates(8).unwrap() {
                            assert!(domain.contains_key(&key));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn ieee_boolean_sets_match_every_four_point_truth_table() {
    for kind in [Kind::Float, Kind::Double] {
        // A negative subnormal, negative zero, positive zero, positive subnormal.
        let start = kind.sign() - 2;
        let window = IeeeDomain::from_intervals(kind, [(start, start + 3)]).unwrap();
        let set = |mask: u8| {
            IeeeDomain::from_intervals(
                kind,
                (0..4).filter_map(|bit| {
                    ((mask & (1 << bit)) != 0).then_some((start + bit, start + bit))
                }),
            )
            .unwrap()
        };
        for left in 0u8..16 {
            let a = set(left);
            assert_eq!(a.cardinality(), u64::from(left.count_ones()));
            assert_eq!(
                a.complement().unwrap().intersection(&window).unwrap(),
                set(!left & 15)
            );
            let keys: Vec<_> = a.candidates(5).unwrap().collect();
            assert_eq!(keys.len(), left.count_ones() as usize);
            assert_eq!(
                keys.iter().collect::<std::collections::BTreeSet<_>>().len(),
                keys.len()
            );
            for right in 0u8..16 {
                let b = set(right);
                assert_eq!(a.intersection(&b).unwrap(), set(left & right));
                assert_eq!(a.union(&b).unwrap(), set(left | right));
                assert_eq!(a.is_subset_of(&b), (left & !right) == 0);
            }
        }
    }
}

#[test]
fn ieee_identity_cardinality_includes_both_zeroes_and_one_nan() {
    for (base, expected) in [
        (Datatype::Float, 4_278_190_083u64),
        (Datatype::Double, 18_437_736_874_454_810_627),
    ] {
        let all = IeeeDomain::for_datatype(&base).unwrap();
        assert_eq!(all.cardinality(), expected);
        let zeros = IeeeDomain::restriction(
            &base,
            &[
                (Facet::MinInclusive, bound(&base, "-0")),
                (Facet::MaxInclusive, bound(&base, "0")),
            ],
        )
        .unwrap();
        assert_eq!(zeros.cardinality(), 2);
        let ordered = IeeeDomain::restriction(
            &base,
            &[
                (Facet::MinInclusive, bound(&base, "-INF")),
                (Facet::MaxInclusive, bound(&base, "INF")),
            ],
        )
        .unwrap();
        assert_eq!(ordered.cardinality(), expected - 1);
        let nan = ordered.complement().unwrap();
        assert_eq!(nan.cardinality(), 1);
        assert!(nan.contains_literal(&bound(&base, "NaN")).unwrap());
        for facet in [
            Facet::MinInclusive,
            Facet::MaxInclusive,
            Facet::MinExclusive,
            Facet::MaxExclusive,
        ] {
            assert!(
                IeeeDomain::restriction(&base, &[(facet, bound(&base, "NaN"))])
                    .unwrap()
                    .is_empty()
            );
        }
        let same_infinite =
            IeeeDomain::restriction(&base, &[(Facet::MinInclusive, bound(&base, "INF"))]).unwrap();
        assert_eq!(same_infinite.cardinality(), 1);
        assert!(
            IeeeDomain::restriction(&base, &[(Facet::MinExclusive, bound(&base, "INF"))])
                .unwrap()
                .is_empty()
        );
        let registry = CheckerRegistry::new();
        assert!(
            !crate::datatype::constraints::finite_value_eq(
                &bound(&base, "-0"),
                &bound(&base, "0"),
                &registry
            )
            .unwrap()
        );
    }
    let float = IeeeDomain::for_datatype(&Datatype::Float).unwrap();
    let double = IeeeDomain::for_datatype(&Datatype::Double).unwrap();
    assert!(!float.is_subset_of(&double));
    assert!(float.intersection(&double).is_err());
}

#[test]
fn ieee_restrictions_fail_closed_on_bad_bounds_and_resource_limits() {
    for base in [Datatype::Float, Datatype::Double] {
        for invalid in [
            Literal::string_literal("1"),
            bound(&base, "nan"),
            bound(&base, "infinity"),
            bound(&base, "0").with_lang("en"),
        ] {
            assert!(
                IeeeDomain::restriction(
                    &base,
                    &[
                        (Facet::MinInclusive, bound(&base, "NaN")),
                        (Facet::MaxInclusive, invalid)
                    ]
                )
                .is_err()
            );
        }
        assert!(matches!(
            IeeeDomain::restriction(
                &base,
                &[
                    (Facet::MinInclusive, bound(&base, "NaN")),
                    (Facet::Length, Literal::int_literal("1"))
                ]
            ),
            Err(FiniteDomainUnknown::UnsupportedFacet(Facet::Length))
        ));
        assert!(matches!(
            IeeeDomain::restriction(
                &base,
                &vec![(Facet::MinInclusive, bound(&base, "0")); MAX_FACETS + 1]
            ),
            Err(FiniteDomainUnknown::ValueLimit)
        ));
        assert!(matches!(
            IeeeDomain::restriction(
                &base,
                &[(
                    Facet::MinInclusive,
                    bound(&base, &"0".repeat(MAX_BOUND_BYTES + 1))
                )]
            ),
            Err(FiniteDomainUnknown::ValueLimit)
        ));
        let all = IeeeDomain::for_datatype(&base).unwrap();
        assert!(matches!(
            all.candidates(MAX_CANDIDATES + 1),
            Err(FiniteDomainUnknown::ValueLimit)
        ));
        let start = all.kind.first() + 1;
        let fragmented =
            IeeeDomain::from_intervals(all.kind, (0..256).map(|i| (start + i * 2, start + i * 2)))
                .unwrap();
        assert!(matches!(
            fragmented.complement(),
            Err(FiniteDomainUnknown::ValueLimit)
        ));
        let extra = IeeeDomain::from_intervals(all.kind, [(start + 512, start + 512)]).unwrap();
        assert!(matches!(
            fragmented.union(&extra),
            Err(FiniteDomainUnknown::ValueLimit)
        ));
        // An invalid later facet must not let the metadata prove emptiness.
        let malformed = DataRange::Restriction {
            base,
            facets: vec![
                (Facet::MinInclusive, Literal::typed("NaN", Datatype::Float)),
                (Facet::Pattern, Literal::string_literal(".*")),
            ],
        };
        assert_eq!(malformed.known_max_cardinality(), None);
    }
}
