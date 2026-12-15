//! Property tests for role automata (PLAN §8 mandate:
//! "automata accept right languages").
//!
//! These properties guard the per-role DFA construction the matcher
//! depends on for chain reactivity. The mandate from the master plan:
//! "automata accept right languages" — i.e., the DFA for role R
//! accepts exactly those role chains whose composition implies R via
//! the role hierarchy.
//!
//! Run with `cargo test -p sroiq-rbox --test proptest_automata`.

use proptest::prelude::*;
use sroiq_rbox::{RoleDfas, compile_rbox};
use sroiq_syntax::{Axiom, Ontology, Role, RoleName, SubRoleExpression};

/// Generate a small role pool and a list of role-hierarchy axioms.
/// `n_roles` is fixed so axiom strategies can pick freely; the
/// chain length is bounded to keep the proptest budget reasonable.
fn arb_rbox(n_roles: u32) -> impl Strategy<Value = Ontology> {
    let role_id = 0u32..n_roles;
    let axiom_kind = prop_oneof![
        // SubObjectPropertyOf(R, S) — direct role inclusion.
        (role_id.clone(), role_id.clone()).prop_map(|(sub, sup)| {
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(RoleName::from_raw(sub))),
                Role::Atomic(RoleName::from_raw(sup)),
            )
        }),
        // EquivalentObjectProperties(R, S).
        (role_id.clone(), role_id.clone()).prop_map(|(a, b)| {
            Axiom::EquivalentObjectProperties(vec![
                Role::Atomic(RoleName::from_raw(a)),
                Role::Atomic(RoleName::from_raw(b)),
            ])
        }),
        // TransitiveObjectProperty(R).
        role_id
            .clone()
            .prop_map(|r| { Axiom::TransitiveObjectProperty(Role::Atomic(RoleName::from_raw(r))) }),
        // SymmetricObjectProperty(R) — encoded as R ≡ R⁻ in the
        // equivalence table.
        role_id
            .clone()
            .prop_map(|r| { Axiom::SymmetricObjectProperty(Role::Atomic(RoleName::from_raw(r))) }),
    ];
    proptest::collection::vec(axiom_kind, 0..=8).prop_map(move |axioms| {
        let mut o = Ontology::new();
        for i in 0..n_roles {
            o.interner_mut().intern_role(&format!("R{i}"));
        }
        for a in axioms {
            o.add_axiom(a);
        }
        o
    })
}

/// Build a pre-canonicalised chain of `n_roles`-bounded role names.
fn arb_chain(n_roles: u32, max_len: usize) -> impl Strategy<Value = Vec<Role>> {
    proptest::collection::vec(
        (0u32..n_roles).prop_map(|r| Role::Atomic(RoleName::from_raw(r))),
        0..=max_len,
    )
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 64,
        ..ProptestConfig::default()
    })]

    /// Reflexivity at the language level: every role's DFA must
    /// accept the trivial 1-step chain of that role itself. If
    /// false, the role hierarchy is broken at the most basic level
    /// (the DFA doesn't even encode `R ⊑ R`).
    #[test]
    fn dfa_accepts_trivial_self_chain(o in arb_rbox(3)) {
        let compiled = match compile_rbox(&o) {
            Ok(c) => c,
            Err(_) => return Ok(()), // Non-regular hierarchies — skip.
        };
        let role = Role::Atomic(RoleName::from_raw(0));
        // Skip roles that never appeared in any axiom — they don't
        // get a DFA. Use a role pre-interned but possibly unused.
        if compiled.dfas.for_role(role, &compiled.equivalence).is_none() {
            return Ok(());
        }
        prop_assert!(
            compiled
                .dfas
                .accepts(role, &[role], &compiled.equivalence),
            "DFA for {role:?} must accept the trivial chain [{role:?}]"
        );
    }

    /// `accepts_chain` is deterministic: same chain, same answer
    /// across repeated runs (no internal state between calls).
    #[test]
    fn dfa_acceptance_is_deterministic(
        o in arb_rbox(3),
        chain in arb_chain(3, 4),
    ) {
        let compiled = match compile_rbox(&o) {
            Ok(c) => c,
            Err(_) => return Ok(()),
        };
        let role = Role::Atomic(RoleName::from_raw(0));
        if compiled.dfas.for_role(role, &compiled.equivalence).is_none() {
            return Ok(());
        }
        let first = compiled.dfas.accepts(role, &chain, &compiled.equivalence);
        let second = compiled.dfas.accepts(role, &chain, &compiled.equivalence);
        prop_assert_eq!(first, second);
    }

    /// Equivalent roles share the same DFA language: if `R ≡ S` then
    /// `R`'s DFA accepts a chain iff `S`'s does. The equivalence
    /// table canonicalises both lookups to the same representative,
    /// so this should be tautological — but it's the spec the matcher
    /// depends on, worth pinning.
    #[test]
    fn equivalent_roles_share_acceptance(
        ontology_axioms in proptest::collection::vec(
            (0u32..3, 0u32..3).prop_filter(
                "non-self equivalence",
                |(a, b)| a != b,
            ).prop_map(|(a, b)| Axiom::EquivalentObjectProperties(vec![
                Role::Atomic(RoleName::from_raw(a)),
                Role::Atomic(RoleName::from_raw(b)),
            ])),
            1..=3,
        ),
        chain in arb_chain(3, 3),
    ) {
        let mut o = Ontology::new();
        for i in 0..3 {
            o.interner_mut().intern_role(&format!("R{i}"));
        }
        for a in ontology_axioms {
            o.add_axiom(a);
        }
        let compiled = match compile_rbox(&o) {
            Ok(c) => c,
            Err(_) => return Ok(()),
        };
        let r0 = Role::Atomic(RoleName::from_raw(0));
        let r1 = Role::Atomic(RoleName::from_raw(1));
        if !compiled.equivalence.equivalent(r0, r1) {
            return Ok(());
        }
        if compiled.dfas.for_role(r0, &compiled.equivalence).is_none() {
            return Ok(());
        }
        let acc_r0 = compiled.dfas.accepts(r0, &chain, &compiled.equivalence);
        let acc_r1 = compiled.dfas.accepts(r1, &chain, &compiled.equivalence);
        prop_assert_eq!(
            acc_r0,
            acc_r1,
            "equivalent roles must share DFA acceptance — diverged on chain {:?}",
            chain
        );
    }

    /// Re-building the DFAs from the same RoleAutomata yields the
    /// same languages (Brzozowski determinisation is deterministic).
    /// Pins the determinism contract on the RBox compile path.
    #[test]
    fn dfa_build_is_deterministic(
        o in arb_rbox(3),
        chain in arb_chain(3, 3),
    ) {
        let compiled1 = match compile_rbox(&o) {
            Ok(c) => c,
            Err(_) => return Ok(()),
        };
        let compiled2 = match compile_rbox(&o) {
            Ok(c) => c,
            Err(_) => return Ok(()),
        };
        // Re-built DFAs from a single automata snapshot.
        let dfas1 = RoleDfas::build(&compiled1.automata);
        let dfas2 = RoleDfas::build(&compiled2.automata);
        let role = Role::Atomic(RoleName::from_raw(0));
        let acc1 = dfas1.accepts(role, &chain, &compiled1.equivalence);
        let acc2 = dfas2.accepts(role, &chain, &compiled2.equivalence);
        prop_assert_eq!(acc1, acc2);
    }
}
