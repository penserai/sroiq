use sroiq_syntax::datatype::integer::{IntegerDomainUnknown, solve_integer_range};
use sroiq_syntax::datatype::joint::{
    JointIntegerLimits, JointIntegerOutcome, QualifiedIntegerMaximum,
    solve_integer_constraints_with_maxima,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Literal};

fn tagged(tag: &str) -> Literal {
    Literal::typed(
        "1",
        Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
    )
    .with_lang(tag)
}
fn project(range: DataRange) -> DataRange {
    DataRange::Intersection(vec![DataRange::Datatype(Datatype::Integer), range])
}
fn enumeration(mask: u32) -> DataRange {
    let mut values: Vec<_> = (0..3)
        .filter(|v| mask & (1 << v) != 0)
        .map(|v| Literal::int_literal(v.to_string()))
        .collect();
    values.extend([tagged("en"), tagged("FR"), tagged("EN")]);
    DataRange::OneOf(values)
}

#[test]
fn projection_preserves_integer_membership_and_noninteger_residue() {
    let registry = CheckerRegistry::new();
    for mask in 0u32..8 {
        for complement in [false, true] {
            let range = if complement {
                DataRange::Complement(Box::new(enumeration(mask)))
            } else {
                enumeration(mask)
            };
            assert!(matches!(
                solve_integer_range(&range, &registry, 16),
                Err(IntegerDomainUnknown::NonIntegerDomain)
            ));
            let domain = solve_integer_range(&project(range), &registry, 16).unwrap();
            for value in -2i32..=4 {
                let member = (0..3).contains(&value) && mask & (1 << value) != 0;
                assert_eq!(domain.contains(&value.into()), member != complement);
            }
        }
    }
    let language = DataRange::Datatype(tagged("en").datatype);
    assert!(
        solve_integer_range(&project(language.clone()), &registry, 16)
            .unwrap()
            .is_empty()
    );
    assert!(matches!(
        solve_integer_range(&language, &registry, 16),
        Err(IntegerDomainUnknown::NonIntegerDomain)
    ));
}

#[test]
fn malformed_and_unsupported_operands_are_not_masked_by_projection() {
    let registry = CheckerRegistry::new();
    for literal in [
        tagged(""),
        tagged("en--US"),
        Literal::typed("1", tagged("en").datatype),
        Literal::string_literal("1").with_lang("en"),
        Literal::typed("1@en", Datatype::PlainLiteral),
        Literal::typed("1", Datatype::Custom("urn:unknown".into())),
    ] {
        let range = project(DataRange::OneOf(vec![literal]));
        assert!(solve_integer_range(&range, &registry, 16).is_err());
        assert!(
            solve_integer_range(
                &DataRange::Intersection(vec![DataRange::OneOf(vec![]), range]),
                &registry,
                16
            )
            .is_err()
        );
    }
}

#[test]
fn mixed_qualifiers_match_independent_two_variable_models() {
    let registry = CheckerRegistry::new();
    for left in 1u32..8 {
        for right in 1u32..8 {
            for qualifier in 0u32..8 {
                for bound in 0..=2 {
                    for distinct in [false, true] {
                        let expected = (0..3).any(|a| {
                            (0..3).any(|b| {
                                if left & (1 << a) == 0
                                    || right & (1 << b) == 0
                                    || (distinct && a == b)
                                {
                                    return false;
                                }
                                (((1u32 << a) | (1 << b)) & qualifier).count_ones() <= bound
                            })
                        });
                        let ranges = [project(enumeration(left)), project(enumeration(right))];
                        let maxima = [QualifiedIntegerMaximum {
                            variables: vec![0, 1],
                            range: enumeration(qualifier),
                            bound,
                        }];
                        let outcome = solve_integer_constraints_with_maxima(
                            &ranges,
                            &[],
                            if distinct { &[(0, 1)] } else { &[] },
                            &maxima,
                            &registry,
                            JointIntegerLimits::default(),
                        );
                        assert_eq!(
                            match outcome {
                                JointIntegerOutcome::Satisfiable(solution) => {
                                    let values: Vec<u32> = solution
                                        .values
                                        .iter()
                                        .map(|v| {
                                            assert_eq!(v.datatype, Datatype::Integer);
                                            assert!(v.lang.is_none());
                                            v.lexical.parse().unwrap()
                                        })
                                        .collect();
                                    assert_eq!(values.len(), 2);
                                    let (a, b) = (values[0], values[1]);
                                    assert!(a < 3 && b < 3);
                                    assert!(left & (1 << a) != 0 && right & (1 << b) != 0);
                                    assert!(!distinct || a != b);
                                    assert!(
                                        (((1u32 << a) | (1 << b)) & qualifier).count_ones()
                                            <= bound
                                    );
                                    true
                                }
                                JointIntegerOutcome::Unsatisfiable => false,
                                other => panic!("{other:?}"),
                            },
                            expected,
                            "left={left} right={right} qualifier={qualifier} bound={bound} distinct={distinct}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn language_values_cannot_serve_as_numeric_facet_bounds() {
    let range = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(sroiq_syntax::datatype::Facet::MinInclusive, tagged("en"))],
    };
    assert!(matches!(
        solve_integer_range(&range, &CheckerRegistry::new(), 16),
        Err(IntegerDomainUnknown::InvalidFacetBound(..))
    ));
}
