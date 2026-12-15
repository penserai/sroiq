use super::*;
use crate::CancellationToken;
use crate::finite_model::CandidateLimits;

fn source() -> Ontology {
    let mut source = Ontology::new();
    source.interner_mut().intern_concept("urn:A");
    source.interner_mut().intern_concept("urn:B");
    source.interner_mut().intern_role("urn:R");
    source.interner_mut().intern_individual("urn:a");
    source.interner_mut().intern_individual("urn:b");
    source.interner_mut().intern_data_property("urn:P");
    source
}
fn empty(n: usize) -> Interpretation {
    Interpretation {
        objects: n,
        individuals: vec![0, 0],
        classes: vec![vec![false; n]; 2],
        roles: vec![BTreeSet::new()],
        data: vec![BTreeSet::new()],
    }
}
#[test]
fn exhaustive_tiny_roundtrips_preserve_every_field_and_lookup() {
    let source = source();
    for n in 1usize..=2 {
        for class_bits in 0usize..1 << (2 * n) {
            for role_bits in 0usize..1 << (n * n) {
                for aliases in 0..n * n {
                    for data_bits in 0usize..1 << n {
                        let mut m = empty(n);
                        m.individuals = vec![aliases / n, aliases % n];
                        for c in 0..2 {
                            for x in 0..n {
                                m.classes[c][x] = class_bits & (1 << (c * n + x)) != 0;
                            }
                        }
                        m.roles[0] = (0..n * n)
                            .filter(|x| role_bits & (1 << x) != 0)
                            .map(|p| (p / n, p % n))
                            .collect();
                        m.data[0] = (0..n)
                            .filter(|x| data_bits & (1 << x) != 0)
                            .map(|x| (x, i128::MIN + x as i128))
                            .collect();
                        let limits = CandidateLimits::default();
                        let packed =
                            PackedInterpretation::pack(&m, &source, &Budget::new(&limits, None))
                                .unwrap();
                        assert_eq!(packed.expand(), m);
                        assert!(packed.matches_expanded(&m));
                        for c in 0..2 {
                            assert_eq!(packed.class_row(c), m.classes[c]);
                            for x in 0..n {
                                assert_eq!(packed.class_member(c, x), m.classes[c][x]);
                            }
                        }
                        for x in 0..n {
                            for y in 0..n {
                                assert_eq!(packed.edge(0, x, y), m.roles[0].contains(&(x, y)));
                            }
                        }
                    }
                }
            }
        }
    }
}
#[test]
fn word_boundaries_high_indices_aliases_and_integer_extrema() {
    let source = source();
    for n in [1usize, 2, 63, 64, 65, 256] {
        let mut m = empty(n);
        m.individuals = vec![n - 1, n - 1];
        m.classes[0][n - 1] = true;
        m.classes[1].fill(true);
        m.roles[0] = (0..n * n).map(|p| (p / n, p % n)).collect();
        m.data[0] = BTreeSet::from([(0, i128::MIN), (n - 1, i128::MAX)]);
        let limits = CandidateLimits::default();
        let packed = PackedInterpretation::pack(&m, &source, &Budget::new(&limits, None)).unwrap();
        assert_eq!(packed.expand(), m);
        if n % 64 != 0 {
            assert_eq!(packed.class_words(1).last().unwrap() >> (n % 64), 0);
        }
        assert_eq!(packed.individual(0), n - 1);
        assert!(packed.edge(0, n - 1, n - 1));
    }
}
#[test]
fn sparse_dense_threshold_and_exact_byte_budget() {
    let source = source();
    for edges in [0usize, 3, 4, 64] {
        let mut m = empty(8);
        m.roles[0] = (0..edges).map(|p| (p / 8, p % 8)).collect();
        let limits = CandidateLimits::default();
        let packed = PackedInterpretation::pack(&m, &source, &Budget::new(&limits, None)).unwrap();
        assert_eq!(matches!(packed.roles[0], Relation::Dense(_)), edges >= 4);
        let exact = CandidateLimits {
            rust_bytes: packed.estimated_bytes(),
            ..limits
        };
        assert!(PackedInterpretation::pack(&m, &source, &Budget::new(&exact, None)).is_ok());
        let short = CandidateLimits {
            rust_bytes: exact.rust_bytes - 1,
            ..exact
        };
        assert_eq!(
            PackedInterpretation::pack(&m, &source, &Budget::new(&short, None)),
            Err(CandidateMiss::Budget)
        );
    }
}
#[test]
fn malformed_payloads_and_cancelled_conversions_never_publish() {
    let source = source();
    let original = empty(2);
    let mut bad = Vec::new();
    let mut m = original.clone();
    m.classes.pop();
    bad.push(m);
    let mut m = original.clone();
    m.classes[0].pop();
    bad.push(m);
    let mut m = original.clone();
    m.individuals[0] = 2;
    bad.push(m);
    let mut m = original.clone();
    m.roles[0].insert((0, 2));
    bad.push(m);
    let mut m = original.clone();
    m.data[0].insert((2, 0));
    bad.push(m);
    for m in bad {
        let limits = CandidateLimits::default();
        assert_eq!(
            PackedInterpretation::pack(&m, &source, &Budget::new(&limits, None)),
            Err(CandidateMiss::Rejected)
        );
    }
    let limits = CandidateLimits::default();
    let packed =
        PackedInterpretation::pack(&original, &source, &Budget::new(&limits, None)).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    assert_eq!(
        PackedInterpretation::pack(&original, &source, &Budget::new(&limits, Some(&token))),
        Err(CandidateMiss::Cancelled)
    );
    assert_eq!(
        packed.expand_with_budget(&Budget::new(&limits, Some(&token))),
        Err(CandidateMiss::Cancelled)
    );
    let no_work = CandidateLimits {
        operations: 0,
        ..limits
    };
    assert_eq!(
        PackedInterpretation::pack(&original, &source, &Budget::new(&no_work, None)),
        Err(CandidateMiss::Budget)
    );
}

#[test]
fn mixed_representation_equality_checks_all_fields_without_expansion() {
    let source = source();
    let mut original = empty(65);
    original.individuals = vec![0, 64];
    original.classes[0][64] = true;
    original.roles[0].insert((64, 0));
    original.data[0].insert((64, i128::MAX));
    let limits = CandidateLimits::default();
    let packed =
        PackedInterpretation::pack(&original, &source, &Budget::new(&limits, None)).unwrap();
    assert!(packed.matches_expanded(&original));
    for field in 0..6 {
        let mut changed = original.clone();
        match field {
            0 => changed.objects -= 1,
            1 => changed.individuals[1] = 0,
            2 => changed.classes[0][64] = false,
            3 => changed.roles[0] = BTreeSet::from([(0, 64)]),
            4 => changed.data[0] = BTreeSet::from([(64, i128::MIN)]),
            _ => {
                changed.classes.pop();
            }
        }
        assert!(!packed.matches_expanded(&changed), "field {field}");
    }
}
