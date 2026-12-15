use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode};

fn decide(
    base: Datatype,
    range: DataRange,
    count: u32,
    excluded: &[&str],
    mode: ForallMode,
) -> Consistency {
    let mut source = Ontology::new();
    let p = source.interner_mut().intern_data_property("p");
    let a = source.interner_mut().intern_individual("a");
    source.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(count, p, range),
        a,
    ));
    for lexical in excluded {
        source.add_axiom(Axiom::NegativeDataPropertyAssertion(
            p,
            a,
            Literal::typed(*lexical, base.clone()),
        ));
    }
    AlchReasoner::new(source)
        .unwrap()
        .with_forall_mode(mode)
        .check_consistency()
}

#[test]
fn ieee_tableau_counts_zero_identities_before_allocating_large_minima() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for base in [Datatype::Float, Datatype::Double] {
            let range = DataRange::Restriction {
                base: base.clone(),
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("0", base.clone())),
                    (Facet::MaxInclusive, Literal::typed("-0", base.clone())),
                ],
            };
            for (count, excluded, expected) in [
                (2, vec![], Consistency::Consistent),
                (3, vec![], Consistency::Inconsistent),
                (100_000, vec![], Consistency::Inconsistent),
                (1, vec!["0"], Consistency::Consistent),
                (1, vec!["0", "-0"], Consistency::Inconsistent),
            ] {
                assert_eq!(
                    decide(base.clone(), range.clone(), count, &excluded, mode),
                    expected,
                    "{base:?} {mode:?} count={count} excluded={excluded:?}"
                );
            }
        }
    }
}

#[test]
fn ieee_tableau_constructs_adjacent_values_and_nan_then_proves_exhaustion() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for base in [Datatype::Float, Datatype::Double] {
            let next = if base == Datatype::Float {
                f32::from_bits(1f32.to_bits() + 1).to_string()
            } else {
                f64::from_bits(1f64.to_bits() + 1).to_string()
            };
            let pair = DataRange::Restriction {
                base: base.clone(),
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("1", base.clone())),
                    (Facet::MaxInclusive, Literal::typed(&next, base.clone())),
                ],
            };
            assert_eq!(
                decide(base.clone(), pair.clone(), 2, &[], mode),
                Consistency::Consistent
            );
            assert_eq!(
                decide(base.clone(), pair, 3, &[], mode),
                Consistency::Inconsistent
            );
            let gap = DataRange::Restriction {
                base: base.clone(),
                facets: vec![
                    (Facet::MinExclusive, Literal::typed("1", base.clone())),
                    (Facet::MaxExclusive, Literal::typed(&next, base.clone())),
                ],
            };
            assert_eq!(
                decide(base.clone(), gap, 1, &[], mode),
                Consistency::Inconsistent
            );
            let nan = DataRange::Intersection(vec![
                DataRange::Datatype(base.clone()),
                DataRange::Complement(Box::new(DataRange::Restriction {
                    base: base.clone(),
                    facets: vec![(Facet::MinInclusive, Literal::typed("-INF", base.clone()))],
                })),
            ]);
            assert_eq!(
                decide(base.clone(), nan.clone(), 1, &[], mode),
                Consistency::Consistent
            );
            assert_eq!(
                decide(base.clone(), nan, 1, &["NaN"], mode),
                Consistency::Inconsistent
            );
        }
    }
}
