use sroiq_syntax::datatype::constraints::solve_finite_range;
use sroiq_syntax::datatype::dense::{DEFAULT_DENSE_INTERVAL_LIMIT, solve_dense_range};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};

fn rational(value: &str) -> Literal {
    Literal::typed(value, Datatype::OwlRational)
}

fn rational_point(value: &str) -> DataRange {
    DataRange::Restriction {
        base: Datatype::OwlRational,
        facets: vec![
            (Facet::MinInclusive, rational(value)),
            (Facet::MaxInclusive, rational(value)),
        ],
    }
}

#[test]
fn finite_dense_results_feed_the_exhaustive_domain_solver() {
    let registry = CheckerRegistry::new();
    let range = DataRange::Union(vec![
        rational_point("1/3"),
        rational_point("2/6"),
        rational_point("2/3"),
    ]);
    let finite = solve_finite_range(&range, &registry, 8).unwrap();
    assert_eq!(finite.values().len(), 2);
    assert_eq!(range.known_max_cardinality(), Some(2));
    assert!(
        finite
            .values()
            .iter()
            .all(|value| range.satisfies(value, &registry).unwrap())
    );
}

#[test]
fn exact_alias_exclusions_are_skipped_when_picking_fresh_rationals() {
    let registry = CheckerRegistry::new();
    let range = DataRange::Restriction {
        base: Datatype::OwlRational,
        facets: vec![
            (Facet::MinInclusive, rational("1/2")),
            (Facet::MaxInclusive, rational("3/4")),
        ],
    };
    let domain = solve_dense_range(&range, &registry, DEFAULT_DENSE_INTERVAL_LIMIT).unwrap();
    let excluded = [Literal::typed("0.5", Datatype::Decimal), rational("5/8")];
    let witness = domain.pick_value(&excluded, &registry).unwrap().unwrap();
    assert!(range.satisfies(&witness, &registry).unwrap());
    assert!(!excluded.iter().any(|value| {
        sroiq_syntax::datatype::cross_type_value_eq(value, &witness) == Some(true)
    }));
}

#[test]
fn subtracting_a_closed_point_from_the_same_point_is_empty() {
    let registry = CheckerRegistry::new();
    let point = rational_point("1/3");
    let range = DataRange::Intersection(vec![
        point,
        DataRange::Complement(Box::new(DataRange::OneOf(vec![rational("2/6")]))),
    ]);
    let domain = solve_dense_range(&range, &registry, DEFAULT_DENSE_INTERVAL_LIMIT).unwrap();
    assert!(domain.is_empty());
    assert_eq!(range.known_max_cardinality(), Some(0));
}

#[test]
fn real_intervals_accept_exact_rational_bounds_and_members() {
    let registry = CheckerRegistry::new();
    let range = DataRange::Restriction {
        base: Datatype::OwlReal,
        facets: vec![
            (Facet::MinExclusive, rational("1/3")),
            (Facet::MaxExclusive, rational("2/3")),
        ],
    };
    let domain = solve_dense_range(&range, &registry, DEFAULT_DENSE_INTERVAL_LIMIT).unwrap();
    let witness = domain.pick_value(&[], &registry).unwrap().unwrap();
    assert!(range.satisfies(&witness, &registry).unwrap());
    assert_eq!(witness.datatype, Datatype::OwlReal);

    let one_sided = DataRange::Restriction {
        base: Datatype::OwlReal,
        facets: vec![(Facet::MinExclusive, rational("1/3"))],
    };
    let domain = solve_dense_range(&one_sided, &registry, DEFAULT_DENSE_INTERVAL_LIMIT).unwrap();
    let witness = domain.pick_value(&[], &registry).unwrap().unwrap();
    assert_eq!(witness.datatype, Datatype::OwlReal);
    assert!(one_sided.satisfies(&witness, &registry).unwrap());

    let singleton = DataRange::Restriction {
        base: Datatype::OwlReal,
        facets: vec![
            (Facet::MinInclusive, rational("1/3")),
            (Facet::MaxInclusive, rational("1/3")),
        ],
    };
    let domain = solve_dense_range(&singleton, &registry, DEFAULT_DENSE_INTERVAL_LIMIT).unwrap();
    let witness = domain.pick_value(&[], &registry).unwrap().unwrap();
    assert_eq!(witness, rational("1/3"));
    assert!(singleton.satisfies(&witness, &registry).unwrap());
}
