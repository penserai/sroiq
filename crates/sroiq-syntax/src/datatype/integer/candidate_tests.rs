use super::*;

#[test]
fn streamed_candidates_equal_repeated_exclusion_selection() {
    let registry = CheckerRegistry::new();
    let huge = "1000000000000000000000000000000000000000000000";
    let ranges = [
        DataRange::Datatype(Datatype::Integer),
        DataRange::OneOf(vec![]),
        DataRange::OneOf(
            [-5, -4, -1, 3, 4, 99]
                .into_iter()
                .map(|n| Literal::int_literal(n.to_string()))
                .collect(),
        ),
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MaxInclusive, Literal::int_literal("-5"))],
        },
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MinInclusive, Literal::int_literal(huge))],
        },
        DataRange::Union(vec![
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![(Facet::MaxInclusive, Literal::int_literal("-5"))],
            },
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![(Facet::MinInclusive, Literal::int_literal("7"))],
            },
        ]),
    ];
    for range in ranges {
        let domain =
            solve_integer_range(&range, &registry, DEFAULT_INTEGER_INTERVAL_LIMIT).unwrap();
        for limit in [0, 1, 2, 16] {
            let mut expected = Vec::new();
            while expected.len() < limit {
                let Some(value) = domain.pick_value(&expected, &registry).unwrap() else {
                    break;
                };
                expected.push(value);
            }
            assert_eq!(
                domain.candidate_values(limit).collect::<Vec<_>>(),
                expected,
                "range={range:?}, limit={limit}"
            );
        }
    }
}
