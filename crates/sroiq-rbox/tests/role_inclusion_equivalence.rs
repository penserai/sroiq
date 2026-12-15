use sroiq_rbox::{EquivalenceTable, compile_rbox};
use sroiq_syntax::{Axiom, Ontology, Role, SubRoleExpression};

#[test]
fn all_four_role_inclusion_graphs_match_independent_mutual_reachability() {
    let pairs: Vec<_> = (0..4)
        .flat_map(|a| (0..4).filter(move |&b| a != b).map(move |b| (a, b)))
        .collect();
    for mask in 0..(1u32 << pairs.len()) {
        let mut ontology = Ontology::new();
        let roles: Vec<_> = (0..4)
            .map(|i| Role::Atomic(ontology.interner_mut().intern_role(&format!("R{i}"))))
            .collect();
        let mut reachable = [[false; 4]; 4];
        for (i, row) in reachable.iter_mut().enumerate() {
            row[i] = true;
        }
        for (bit, &(a, b)) in pairs.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                reachable[a][b] = true;
                ontology.add_axiom(Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(roles[a]),
                    roles[b],
                ));
            }
        }
        for middle in 0..4 {
            for a in 0..4 {
                for b in 0..4 {
                    reachable[a][b] |= reachable[a][middle] && reachable[middle][b];
                }
            }
        }
        let table = EquivalenceTable::from_ontology(&ontology);
        for a in 0..4 {
            for b in 0..4 {
                let expected = reachable[a][b] && reachable[b][a];
                assert_eq!(
                    table.equivalent(roles[a], roles[b]),
                    expected,
                    "mask={mask} {a} {b}"
                );
                assert_eq!(
                    table.equivalent(roles[a].invert(), roles[b].invert()),
                    expected
                );
                assert!(!table.equivalent(roles[a], roles[b].invert()));
            }
        }
        assert!(
            compile_rbox(&ontology).is_ok(),
            "ordinary inclusion graph {mask} rejected"
        );
    }
}

#[test]
fn inverse_inclusion_cycles_preserve_orientation_and_chain_validation() {
    let mut ontology = Ontology::new();
    let r = Role::Atomic(ontology.interner_mut().intern_role("R"));
    let s = Role::Atomic(ontology.interner_mut().intern_role("S"));
    let t = Role::Atomic(ontology.interner_mut().intern_role("T"));
    ontology.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(r),
        s.invert(),
    ));
    ontology.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(s.invert()),
        r,
    ));
    let table = EquivalenceTable::from_ontology(&ontology);
    assert!(table.equivalent(r, s.invert()));
    assert!(!table.equivalent(r, s));
    // Quotienting permits the ordinary endpoint-recursive chain R∘T⊑R.
    ontology.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![s.invert(), t]),
        r,
    ));
    assert!(compile_rbox(&ontology).is_ok());
    // The equivalent head in the middle remains nonregular.
    ontology.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![t, s.invert(), t]),
        r,
    ));
    assert!(compile_rbox(&ontology).is_err());
}
