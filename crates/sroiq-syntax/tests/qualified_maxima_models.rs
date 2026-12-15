//! Complete enumeration of finite interpretations, independent of the symbolic solver.
use sroiq_syntax::datatype::joint::{
    JointIntegerLimits, JointIntegerOutcome, QualifiedIntegerMaximum,
    solve_integer_constraints_with_maxima,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Literal};

fn range(mask: u32) -> DataRange {
    DataRange::OneOf(
        (0..3)
            .filter(|v| mask & (1 << v) != 0)
            .map(|v| Literal::int_literal(v.to_string()))
            .collect(),
    )
}

#[test]
fn qualified_maxima_match_87808_independent_finite_models() {
    let mut checked = 0;
    let mut satisfiable = 0;
    for a in 1..8 {
        for b in 1..8 {
            for c in 1..8 {
                let domains = [a, b, c];
                let ranges: Vec<_> = domains.iter().map(|&m| range(m)).collect();
                for qualifier in 0..8 {
                    for bound in 0..=3 {
                        for relations in 0..4 {
                            for second in [false, true] {
                                let equal = relations & 1 != 0;
                                let unequal = relations & 2 != 0;
                                let valid = |values: &[u32; 3]| {
                                    if values
                                        .iter()
                                        .enumerate()
                                        .any(|(i, &v)| v > 2 || domains[i] & (1 << v) == 0)
                                        || (equal && values[0] != values[1])
                                        || (unequal && values[1] == values[2])
                                    {
                                        return false;
                                    }
                                    let mut qualified_values = 0u32;
                                    for &v in values {
                                        if qualifier & (1 << v) != 0 {
                                            qualified_values |= 1 << v;
                                        }
                                    }
                                    if qualified_values.count_ones() > bound {
                                        return false;
                                    }
                                    if second {
                                        let mut other_values = 0u32;
                                        for i in [0, 2] {
                                            let v = values[i];
                                            if qualifier & (1 << v) == 0 {
                                                other_values |= 1 << v;
                                            }
                                        }
                                        if other_values.count_ones() > 1 {
                                            return false;
                                        }
                                    }
                                    true
                                };
                                let mut models = Vec::new();
                                for x in 0..3 {
                                    for y in 0..3 {
                                        for z in 0..3 {
                                            let v = [x, y, z];
                                            if valid(&v) {
                                                models.push(v);
                                            }
                                        }
                                    }
                                }
                                let mut maxima = vec![QualifiedIntegerMaximum {
                                    variables: vec![0, 1, 1, 2],
                                    range: range(qualifier),
                                    bound,
                                }];
                                if second {
                                    maxima.push(QualifiedIntegerMaximum {
                                        variables: vec![0, 2],
                                        range: range(7 ^ qualifier),
                                        bound: 1,
                                    });
                                }
                                let result = solve_integer_constraints_with_maxima(
                                    &ranges,
                                    if equal { &[(0, 1)] } else { &[] },
                                    if unequal { &[(1, 2)] } else { &[] },
                                    &maxima,
                                    &CheckerRegistry,
                                    JointIntegerLimits::default(),
                                );
                                match result {
                                    JointIntegerOutcome::Unsatisfiable => assert!(
                                        models.is_empty(),
                                        "false unsat: {domains:?}, q={qualifier}, b={bound}, r={relations}, second={second}"
                                    ),
                                    JointIntegerOutcome::Unknown(reason) => {
                                        panic!("unexpected unknown: {reason:?}")
                                    }
                                    JointIntegerOutcome::Satisfiable(solution) => {
                                        let values: Vec<u32> = solution
                                            .values
                                            .iter()
                                            .map(|v| v.lexical.parse().unwrap())
                                            .collect();
                                        let values: [u32; 3] = values.try_into().unwrap();
                                        assert!(valid(&values), "invalid witness: {values:?}");
                                        for (i, forced) in solution.forced.iter().enumerate() {
                                            if *forced {
                                                assert!(
                                                    models.iter().all(|m| m[i] == values[i]),
                                                    "false forcedness"
                                                );
                                            }
                                        }
                                        satisfiable += 1;
                                    }
                                }
                                checked += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 87808);
    assert_eq!(satisfiable, 56277);
}
