//! End-to-end tests for zero-`sorry`, zero-custom-`axiom` kernel-replayed
//! Lean 4 proof export (`export_verified_subsumption_lean4`,
//! `export_verified_inconsistency_lean4`, `export_verified_class_assertion_lean4`,
//! `export_verified_proof_lean4`) and typed LFSC export.

use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::certificates::{
    export_proof_lfsc, export_verified_class_assertion_lean4, export_verified_inconsistency_lean4,
    export_verified_proof_lean4, export_verified_subsumption_lean4,
};
use sroiq_tableau::services::ReasonerSession;

fn assert_clean_kernel_lean(lean: &str, name: &str) {
    assert!(
        lean.contains(&format!("namespace SroiqKernel_{name}")),
        "missing namespace for {name}"
    );
    assert!(
        lean.contains(&format!("theorem {name}")),
        "missing theorem header for {name}"
    );
    assert!(
        !lean.contains("sorry"),
        "certificate {name} must contain zero sorry:\n{lean}"
    );
    assert!(
        !lean.contains("axiom "),
        "certificate {name} must contain zero custom axioms:\n{lean}"
    );
}

#[test]
fn kernel_replayed_lean4_covers_disjunction_modal_rbox_equality_and_datatypes() {
    let mut dumped = String::new();

    // 1. Disjunctive modal subsumption with role hierarchy + universal + conjunction.
    let mut ont1 = Ontology::new();
    let a = ont1.interner_mut().intern_concept("http://ex.org/A");
    let b = ont1.interner_mut().intern_concept("http://ex.org/B");
    let c = ont1.interner_mut().intern_concept("http://ex.org/C");
    let d = ont1.interner_mut().intern_concept("http://ex.org/D");
    let e = ont1.interner_mut().intern_concept("http://ex.org/E");
    let r = ont1.interner_mut().intern_role("http://ex.org/r");
    let s = ont1.interner_mut().intern_role("http://ex.org/s");
    let t = ont1.interner_mut().intern_role("http://ex.org/t");
    ont1.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::or([
            Concept::exists(Role::Atomic(r), Concept::named(b)),
            Concept::exists(Role::Atomic(s), Concept::named(c)),
        ]),
    ));
    ont1.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(r)),
        Role::Atomic(t),
    ));
    ont1.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(s)),
        Role::Atomic(t),
    ));
    ont1.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::forall(Role::Atomic(t), Concept::named(d)),
    ));
    ont1.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(e)));
    ont1.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(e)));
    let goal1 = Concept::exists(
        Role::Atomic(t),
        Concept::and([Concept::named(d), Concept::named(e)]),
    );
    let cert1 = export_verified_subsumption_lean4(
        &ont1,
        &Concept::named(a),
        &goal1,
        None,
        "modal_disj_sub",
    )
    .expect("cert1 must replay");
    assert_clean_kernel_lean(&cert1, "modal_disj_sub");
    dumped.push_str(&cert1);
    dumped.push_str("\n#print axioms SroiqKernel_modal_disj_sub.modal_disj_sub\n\n");

    // 2. Functional (simple role) + Eq.subst + RoleChain + Range + DisjointClasses via `export_verified_proof_lean4`.
    let mut ont2 = Ontology::new();
    let p_cls = ont2.interner_mut().intern_concept("http://ex.org/P");
    let q_cls = ont2.interner_mut().intern_concept("http://ex.org/Q");
    let r1 = ont2.interner_mut().intern_role("http://ex.org/r1");
    let r2 = ont2.interner_mut().intern_role("http://ex.org/r2");
    let ch = ont2.interner_mut().intern_role("http://ex.org/chainRole");
    let alice = ont2.interner_mut().intern_individual("http://ex.org/alice");
    let bob1 = ont2.interner_mut().intern_individual("http://ex.org/bob1");
    let bob2 = ont2.interner_mut().intern_individual("http://ex.org/bob2");
    let carol = ont2.interner_mut().intern_individual("http://ex.org/carol");
    ont2.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r1)));
    ont2.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
        Role::Atomic(ch),
    ));
    ont2.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(ch),
        Concept::named(p_cls),
    ));
    ont2.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r1), alice, bob1));
    ont2.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r1), alice, bob2));
    ont2.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r2), bob2, carol));
    ont2.add_axiom(Axiom::ClassAssertion(Concept::named(q_cls), carol));
    ont2.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(p_cls),
        Concept::named(q_cls),
    ]));
    let sess2 = ReasonerSession::from_ontology(ont2).unwrap();
    let proof2 = sess2
        .explain_inconsistency()
        .unwrap()
        .expect("ont2 must be inconsistent");
    let cert2 =
        export_verified_proof_lean4(&proof2, "chain_func_eq_clash").expect("cert2 must replay");
    assert_clean_kernel_lean(&cert2, "chain_func_eq_clash");
    dumped.push_str(&cert2);
    dumped.push_str("\n#print axioms SroiqKernel_chain_func_eq_clash.chain_func_eq_clash\n\n");

    let lfsc2 = export_proof_lfsc(&proof2, "chain_func_eq_clash");
    assert!(lfsc2.contains("(declare Rule sort)"));
    assert!(lfsc2.contains("sroiq_mp"));
    assert_eq!(
        lfsc2.chars().filter(|&ch| ch == '(').count(),
        lfsc2.chars().filter(|&ch| ch == ')').count()
    );

    // 3. Qualified AtMost(1) + DisjointClasses + ClassAssertion via `export_verified_class_assertion_lean4`.
    let mut ont3 = Ontology::new();
    let x_c = ont3.interner_mut().intern_concept("http://ex.org/X");
    let y_c = ont3.interner_mut().intern_concept("http://ex.org/Y");
    let z_c = ont3.interner_mut().intern_concept("http://ex.org/Z");
    let rel = ont3.interner_mut().intern_role("http://ex.org/rel");
    let u = ont3.interner_mut().intern_individual("http://ex.org/u");
    let v1 = ont3.interner_mut().intern_individual("http://ex.org/v1");
    let v2 = ont3.interner_mut().intern_individual("http://ex.org/v2");
    ont3.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(1, Role::Atomic(rel), Concept::named(x_c)),
        u,
    ));
    ont3.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(rel), u, v1));
    ont3.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(rel), u, v2));
    ont3.add_axiom(Axiom::ClassAssertion(Concept::named(x_c), v1));
    ont3.add_axiom(Axiom::ClassAssertion(Concept::named(x_c), v2));
    ont3.add_axiom(Axiom::ClassAssertion(Concept::named(y_c), v1));
    ont3.add_axiom(Axiom::SubClassOf(Concept::named(y_c), Concept::named(z_c)));
    let cert3 = export_verified_class_assertion_lean4(
        &ont3,
        v2,
        &Concept::named(z_c),
        None,
        "at_most_one_entails_z",
    )
    .expect("cert3 must replay");
    assert_clean_kernel_lean(&cert3, "at_most_one_entails_z");
    dumped.push_str(&cert3);
    dumped.push_str("\n#print axioms SroiqKernel_at_most_one_entails_z.at_most_one_entails_z\n\n");

    // 4. Concrete `xsd:integer` facet contradiction via `DataSomeValuesFrom` + `DataAllValuesFrom` (`omega`).
    let mut ont4 = Ontology::new();
    let adult = ont4.interner_mut().intern_concept("http://ex.org/Adult");
    let minor = ont4.interner_mut().intern_concept("http://ex.org/Minor");
    let age = ont4.interner_mut().intern_data_property("http://ex.org/age");
    let bob4 = ont4.interner_mut().intern_individual("http://ex.org/bob");
    let ge18 = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(Facet::MinInclusive, Literal::int_literal("18"))],
    };
    let lt18 = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(Facet::MaxExclusive, Literal::int_literal("18"))],
    };
    ont4.add_axiom(Axiom::SubClassOf(
        Concept::named(adult),
        Concept::DataSomeValuesFrom(age, ge18),
    ));
    ont4.add_axiom(Axiom::SubClassOf(
        Concept::named(minor),
        Concept::DataAllValuesFrom(age, lt18),
    ));
    ont4.add_axiom(Axiom::ClassAssertion(Concept::named(adult), bob4));
    ont4.add_axiom(Axiom::ClassAssertion(Concept::named(minor), bob4));
    let cert4 = export_verified_inconsistency_lean4(&ont4, None, "adult_minor_facet_clash")
        .expect("cert4 must replay");
    assert_clean_kernel_lean(&cert4, "adult_minor_facet_clash");
    dumped.push_str(&cert4);
    dumped.push_str(
        "\n#print axioms SroiqKernel_adult_minor_facet_clash.adult_minor_facet_clash\n\n",
    );

    // 5. Concrete `FunctionalDataProperty` + distinct integer assertions (`omega`).
    let mut ont5 = Ontology::new();
    let score = ont5
        .interner_mut()
        .intern_data_property("http://ex.org/score");
    let p5 = ont5.interner_mut().intern_individual("http://ex.org/p5");
    ont5.add_axiom(Axiom::FunctionalDataProperty(score));
    ont5.add_axiom(Axiom::DataPropertyAssertion(
        score,
        p5,
        Literal::int_literal("42"),
    ));
    ont5.add_axiom(Axiom::DataPropertyAssertion(
        score,
        p5,
        Literal::int_literal("99"),
    ));
    let cert5 = export_verified_inconsistency_lean4(&ont5, None, "func_data_int_clash")
        .expect("cert5 must replay");
    assert_clean_kernel_lean(&cert5, "func_data_int_clash");
    dumped.push_str(&cert5);
    dumped.push_str("\n#print axioms SroiqKernel_func_data_int_clash.func_data_int_clash\n");

    if let Ok(path) = std::env::var("SROIQ_DUMP_LEAN_CERTS") {
        std::fs::write(path, dumped).expect("write dumped Lean 4 certificates");
    }
}
