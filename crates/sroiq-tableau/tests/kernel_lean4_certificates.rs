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

#[test]
fn kernel_replayed_lean4_covers_atmost_k_and_non_integer_datatypes() {
    let mut dumped = String::new();

    // 1. Pigeonhole inconsistency: `AtLeast(3, r, C) ⊓ AtMost(2, r, C)`
    let mut ont_pig = Ontology::new();
    let c_cls = ont_pig.interner_mut().intern_concept("http://ex.org/Item");
    let r = ont_pig.interner_mut().intern_role("http://ex.org/hasItem");
    let box_ind = ont_pig
        .interner_mut()
        .intern_individual("http://ex.org/box");
    ont_pig.add_axiom(Axiom::ClassAssertion(
        Concept::at_least(3, Role::Atomic(r), Concept::named(c_cls)),
        box_ind,
    ));
    ont_pig.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(2, Role::Atomic(r), Concept::named(c_cls)),
        box_ind,
    ));
    let cert_pig = export_verified_inconsistency_lean4(&ont_pig, None, "at_most_2_pigeonhole")
        .expect("AtMost(2) pigeonhole cert must replay");
    assert_clean_kernel_lean(&cert_pig, "at_most_2_pigeonhole");
    dumped.push_str(&cert_pig);
    dumped.push_str("\n#print axioms SroiqKernel_at_most_2_pigeonhole.at_most_2_pigeonhole\n\n");

    // 2. Qualified `AtMost(2)` forced equality merge + `Eq.subst` class assertion entailment.
    let mut ont_m2 = Ontology::new();
    let x_c = ont_m2.interner_mut().intern_concept("http://ex.org/Slot");
    let y_c = ont_m2.interner_mut().intern_concept("http://ex.org/Gold");
    let z_c = ont_m2.interner_mut().intern_concept("http://ex.org/Valuable");
    let rel = ont_m2.interner_mut().intern_role("http://ex.org/holds");
    let u = ont_m2.interner_mut().intern_individual("http://ex.org/bag");
    let v1 = ont_m2.interner_mut().intern_individual("http://ex.org/s1");
    let v2 = ont_m2.interner_mut().intern_individual("http://ex.org/s2");
    let v3 = ont_m2.interner_mut().intern_individual("http://ex.org/s3");
    ont_m2.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(2, Role::Atomic(rel), Concept::named(x_c)),
        u,
    ));
    for v in [v1, v2, v3] {
        ont_m2.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(rel), u, v));
        ont_m2.add_axiom(Axiom::ClassAssertion(Concept::named(x_c), v));
    }
    ont_m2.add_axiom(Axiom::DifferentIndividuals(vec![v1, v2]));
    ont_m2.add_axiom(Axiom::DifferentIndividuals(vec![v1, v3]));
    ont_m2.add_axiom(Axiom::ClassAssertion(Concept::named(y_c), v2));
    ont_m2.add_axiom(Axiom::SubClassOf(Concept::named(y_c), Concept::named(z_c)));
    let cert_m2 = export_verified_class_assertion_lean4(
        &ont_m2,
        v3,
        &Concept::named(z_c),
        None,
        "at_most_2_forced_merge_z",
    )
    .expect("AtMost(2) forced merge cert must replay");
    assert_clean_kernel_lean(&cert_m2, "at_most_2_forced_merge_z");
    dumped.push_str(&cert_m2);
    dumped.push_str(
        "\n#print axioms SroiqKernel_at_most_2_forced_merge_z.at_most_2_forced_merge_z\n\n",
    );

    // 3. Concrete `xsd:decimal` (native dense Lean 4 `Rat`) facet contradiction: `>= 2.75 ∧ <= 2.50`.
    let mut ont_dec = Ontology::new();
    let hi = ont_dec
        .interner_mut()
        .intern_concept("http://ex.org/Premium");
    let lo = ont_dec
        .interner_mut()
        .intern_concept("http://ex.org/Budget");
    let price = ont_dec
        .interner_mut()
        .intern_data_property("http://ex.org/price");
    let sku = ont_dec
        .interner_mut()
        .intern_individual("http://ex.org/sku1");
    let ge_275 = DataRange::restriction(
        Datatype::Decimal,
        [(Facet::MinInclusive, Literal::typed("2.75", Datatype::Decimal))],
    );
    let le_250 = DataRange::restriction(
        Datatype::Decimal,
        [(Facet::MaxInclusive, Literal::typed("2.50", Datatype::Decimal))],
    );
    ont_dec.add_axiom(Axiom::SubClassOf(
        Concept::named(hi),
        Concept::data_exists(price, ge_275),
    ));
    ont_dec.add_axiom(Axiom::SubClassOf(
        Concept::named(lo),
        Concept::data_forall(price, le_250),
    ));
    ont_dec.add_axiom(Axiom::ClassAssertion(Concept::named(hi), sku));
    ont_dec.add_axiom(Axiom::ClassAssertion(Concept::named(lo), sku));
    let cert_dec =
        export_verified_inconsistency_lean4(&ont_dec, None, "decimal_facet_rat_clash")
            .expect("decimal facet clash must replay");
    assert_clean_kernel_lean(&cert_dec, "decimal_facet_rat_clash");
    assert!(cert_dec.contains("Rat"), "expected Rat-typed decimal theorem");
    dumped.push_str(&cert_dec);
    dumped.push_str(
        "\n#print axioms SroiqKernel_decimal_facet_rat_clash.decimal_facet_rat_clash\n\n",
    );

    // 4. Concrete `xsd:decimal` strict boundary contradiction: `>= 1.5 ∧ < 1.5`.
    let mut ont_dec_strict = Ontology::new();
    let p_a = ont_dec_strict
        .interner_mut()
        .intern_concept("http://ex.org/AtLeastHalf");
    let p_b = ont_dec_strict
        .interner_mut()
        .intern_concept("http://ex.org/BelowHalf");
    let rate = ont_dec_strict
        .interner_mut()
        .intern_data_property("http://ex.org/rate");
    let item = ont_dec_strict
        .interner_mut()
        .intern_individual("http://ex.org/item");
    ont_dec_strict.add_axiom(Axiom::SubClassOf(
        Concept::named(p_a),
        Concept::data_exists(
            rate,
            DataRange::restriction(
                Datatype::Decimal,
                [(Facet::MinInclusive, Literal::typed("1.5", Datatype::Decimal))],
            ),
        ),
    ));
    ont_dec_strict.add_axiom(Axiom::SubClassOf(
        Concept::named(p_b),
        Concept::data_forall(
            rate,
            DataRange::restriction(
                Datatype::Decimal,
                [(Facet::MaxExclusive, Literal::typed("1.50", Datatype::Decimal))],
            ),
        ),
    ));
    ont_dec_strict.add_axiom(Axiom::ClassAssertion(Concept::named(p_a), item));
    ont_dec_strict.add_axiom(Axiom::ClassAssertion(Concept::named(p_b), item));
    let cert_dec_strict = export_verified_inconsistency_lean4(
        &ont_dec_strict,
        None,
        "decimal_strict_boundary_clash",
    )
    .expect("decimal strict boundary clash must replay");
    assert_clean_kernel_lean(&cert_dec_strict, "decimal_strict_boundary_clash");
    dumped.push_str(&cert_dec_strict);
    dumped.push_str(
        "\n#print axioms SroiqKernel_decimal_strict_boundary_clash.decimal_strict_boundary_clash\n\n",
    );

    // 4b. Dense-order soundness check: `> 1.5 ∧ < 1.6` IS satisfiable over `xsd:decimal` (e.g. `1.55`)!
    let mut ont_dec_sat = Ontology::new();
    let d_s1 = ont_dec_sat
        .interner_mut()
        .intern_concept("http://ex.org/Gt15");
    let d_s2 = ont_dec_sat
        .interner_mut()
        .intern_concept("http://ex.org/Lt16");
    let d_p = ont_dec_sat
        .interner_mut()
        .intern_data_property("http://ex.org/val");
    let d_i = ont_dec_sat
        .interner_mut()
        .intern_individual("http://ex.org/x");
    ont_dec_sat.add_axiom(Axiom::SubClassOf(
        Concept::named(d_s1),
        Concept::data_exists(
            d_p,
            DataRange::restriction(
                Datatype::Decimal,
                [(Facet::MinExclusive, Literal::typed("1.5", Datatype::Decimal))],
            ),
        ),
    ));
    ont_dec_sat.add_axiom(Axiom::SubClassOf(
        Concept::named(d_s2),
        Concept::data_forall(
            d_p,
            DataRange::restriction(
                Datatype::Decimal,
                [(Facet::MaxExclusive, Literal::typed("1.6", Datatype::Decimal))],
            ),
        ),
    ));
    ont_dec_sat.add_axiom(Axiom::ClassAssertion(Concept::named(d_s1), d_i));
    ont_dec_sat.add_axiom(Axiom::ClassAssertion(Concept::named(d_s2), d_i));
    assert!(
        export_verified_inconsistency_lean4(&ont_dec_sat, None, "must_not_refute_dense_gap")
            .is_none(),
        "dense decimal interval (1.5, 1.6) is satisfiable and must not refute"
    );

    // 5. Concrete `xsd:decimal` `FunctionalDataProperty` clash (`1.25 = 1.50`).
    let mut ont_dec_fn = Ontology::new();
    let w_dp = ont_dec_fn
        .interner_mut()
        .intern_data_property("http://ex.org/weight");
    let pkg = ont_dec_fn
        .interner_mut()
        .intern_individual("http://ex.org/pkg");
    ont_dec_fn.add_axiom(Axiom::FunctionalDataProperty(w_dp));
    ont_dec_fn.add_axiom(Axiom::DataPropertyAssertion(
        w_dp,
        pkg,
        Literal::typed("1.25", Datatype::Decimal),
    ));
    ont_dec_fn.add_axiom(Axiom::DataPropertyAssertion(
        w_dp,
        pkg,
        Literal::typed("1.50", Datatype::Decimal),
    ));
    let cert_dec_fn =
        export_verified_inconsistency_lean4(&ont_dec_fn, None, "func_data_decimal_clash")
            .expect("decimal functional clash must replay");
    assert_clean_kernel_lean(&cert_dec_fn, "func_data_decimal_clash");
    dumped.push_str(&cert_dec_fn);
    dumped.push_str(
        "\n#print axioms SroiqKernel_func_data_decimal_clash.func_data_decimal_clash\n\n",
    );

    // 6. Concrete `xsd:boolean` complement/exhaustiveness clash + functional clash.
    let mut ont_bool = Ontology::new();
    let enabled = ont_bool
        .interner_mut()
        .intern_concept("http://ex.org/Enabled");
    let disabled = ont_bool
        .interner_mut()
        .intern_concept("http://ex.org/Disabled");
    let flag = ont_bool
        .interner_mut()
        .intern_data_property("http://ex.org/active");
    let dev = ont_bool
        .interner_mut()
        .intern_individual("http://ex.org/dev1");
    let only_true = DataRange::OneOf(vec![Literal::typed("true", Datatype::Boolean)]);
    let not_true = DataRange::Complement(Box::new(only_true.clone()));
    ont_bool.add_axiom(Axiom::SubClassOf(
        Concept::named(enabled),
        Concept::data_exists(flag, only_true),
    ));
    ont_bool.add_axiom(Axiom::SubClassOf(
        Concept::named(disabled),
        Concept::data_forall(flag, not_true),
    ));
    ont_bool.add_axiom(Axiom::ClassAssertion(Concept::named(enabled), dev));
    ont_bool.add_axiom(Axiom::ClassAssertion(Concept::named(disabled), dev));
    let cert_bool = export_verified_inconsistency_lean4(&ont_bool, None, "boolean_complement_clash")
        .expect("boolean complement clash must replay");
    assert_clean_kernel_lean(&cert_bool, "boolean_complement_clash");
    assert!(cert_bool.contains("Bool"), "expected Bool-typed theorem");
    dumped.push_str(&cert_bool);
    dumped.push_str(
        "\n#print axioms SroiqKernel_boolean_complement_clash.boolean_complement_clash\n\n",
    );

    // 7. Concrete `xsd:string` length-facet clash (`minLength(5) ∧ maxLength(3)` via `omega`).
    let mut ont_str_len = Ontology::new();
    let long_c = ont_str_len
        .interner_mut()
        .intern_concept("http://ex.org/LongCode");
    let short_c = ont_str_len
        .interner_mut()
        .intern_concept("http://ex.org/ShortCode");
    let code_dp = ont_str_len
        .interner_mut()
        .intern_data_property("http://ex.org/code");
    let rec = ont_str_len
        .interner_mut()
        .intern_individual("http://ex.org/rec1");
    let min5 = DataRange::restriction(
        Datatype::String,
        [(Facet::MinLength, Literal::int_literal("5"))],
    );
    let max3 = DataRange::restriction(
        Datatype::String,
        [(Facet::MaxLength, Literal::int_literal("3"))],
    );
    ont_str_len.add_axiom(Axiom::SubClassOf(
        Concept::named(long_c),
        Concept::data_exists(code_dp, min5.clone()),
    ));
    ont_str_len.add_axiom(Axiom::SubClassOf(
        Concept::named(short_c),
        Concept::data_forall(code_dp, max3),
    ));
    ont_str_len.add_axiom(Axiom::ClassAssertion(Concept::named(long_c), rec));
    ont_str_len.add_axiom(Axiom::ClassAssertion(Concept::named(short_c), rec));
    let cert_str_len =
        export_verified_inconsistency_lean4(&ont_str_len, None, "string_length_omega_clash")
            .expect("string length facet clash must replay");
    assert_clean_kernel_lean(&cert_str_len, "string_length_omega_clash");
    assert!(cert_str_len.contains("String"), "expected String-typed theorem");
    dumped.push_str(&cert_str_len);
    dumped.push_str(
        "\n#print axioms SroiqKernel_string_length_omega_clash.string_length_omega_clash\n\n",
    );

    // 8. Concrete `xsd:string` `OneOf` + `minLength` (`rcases` + `rw` + `decide`) & functional clash.
    let mut ont_str_oneof = Ontology::new();
    let tag_dp = ont_str_oneof
        .interner_mut()
        .intern_data_property("http://ex.org/tag");
    let doc = ont_str_oneof
        .interner_mut()
        .intern_individual("http://ex.org/doc1");
    let short_tags = DataRange::OneOf(vec![
        Literal::typed("ok", Datatype::String),
        Literal::typed("no", Datatype::String),
    ]);
    ont_str_oneof.add_axiom(Axiom::ClassAssertion(
        Concept::data_exists(tag_dp, short_tags),
        doc,
    ));
    ont_str_oneof.add_axiom(Axiom::ClassAssertion(
        Concept::data_forall(tag_dp, min5),
        doc,
    ));
    let cert_str_oneof =
        export_verified_inconsistency_lean4(&ont_str_oneof, None, "string_oneof_length_clash")
            .expect("string OneOf + minLength clash must replay");
    assert_clean_kernel_lean(&cert_str_oneof, "string_oneof_length_clash");
    dumped.push_str(&cert_str_oneof);
    dumped.push_str(
        "\n#print axioms SroiqKernel_string_oneof_length_clash.string_oneof_length_clash\n\n",
    );

    let mut ont_str_fn = Ontology::new();
    let id_dp = ont_str_fn
        .interner_mut()
        .intern_data_property("http://ex.org/sku");
    let e1 = ont_str_fn
        .interner_mut()
        .intern_individual("http://ex.org/e1");
    ont_str_fn.add_axiom(Axiom::FunctionalDataProperty(id_dp));
    ont_str_fn.add_axiom(Axiom::DataPropertyAssertion(
        id_dp,
        e1,
        Literal::typed("alpha", Datatype::String),
    ));
    ont_str_fn.add_axiom(Axiom::DataPropertyAssertion(
        id_dp,
        e1,
        Literal::typed("beta", Datatype::String),
    ));
    let cert_str_fn =
        export_verified_inconsistency_lean4(&ont_str_fn, None, "func_data_string_clash")
            .expect("string functional clash must replay");
    assert_clean_kernel_lean(&cert_str_fn, "func_data_string_clash");
    dumped.push_str(&cert_str_fn);
    dumped.push_str(
        "\n#print axioms SroiqKernel_func_data_string_clash.func_data_string_clash\n",
    );

    if let Ok(path) = std::env::var("SROIQ_DUMP_TRACK6_LEAN_CERTS") {
        std::fs::write(path, dumped).expect("write dumped Track 6 Lean 4 certificates");
    }
}

#[test]
fn track7_arbitrary_cardinality_temporal_ieee_and_regex_certificates() {
    use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
    let mut dumped = String::new();

    // 1. Arbitrary-k (`k = 10 > 6`) AtLeast(11) + AtMost(10) via List.Nodup.
    let mut ont_k10 = Ontology::new();
    let has_part = ont_k10.interner_mut().intern_role("http://ex.org/hasPart");
    let part = ont_k10.interner_mut().intern_concept("http://ex.org/Part");
    let over = ont_k10
        .interner_mut()
        .intern_concept("http://ex.org/Overloaded");
    let dev = ont_k10
        .interner_mut()
        .intern_individual("http://ex.org/dev1");
    ont_k10.add_axiom(Axiom::ClassAssertion(Concept::named(over), dev));
    ont_k10.add_axiom(Axiom::SubClassOf(
        Concept::named(over),
        Concept::AtLeast(11, Role::Atomic(has_part), Box::new(Concept::named(part))),
    ));
    ont_k10.add_axiom(Axiom::SubClassOf(
        Concept::named(over),
        Concept::AtMost(10, Role::Atomic(has_part), Box::new(Concept::named(part))),
    ));
    let cert_k10 = export_verified_inconsistency_lean4(&ont_k10, None, "at_most_10_list_nodup")
        .expect("AtMost(10)+AtLeast(11) must replay");
    assert_clean_kernel_lean(&cert_k10, "at_most_10_list_nodup");
    assert!(cert_k10.contains("Nodup"));
    dumped.push_str(&cert_k10);
    dumped.push_str("\n#print axioms SroiqKernel_at_most_10_list_nodup.at_most_10_list_nodup\n\n");

    // 2. Arbitrary-k (`k = 8`) with SubObjectPropertyOf + SubClassOf lifting.
    let mut ont_k8_lift = Ontology::new();
    let r_sub = ont_k8_lift
        .interner_mut()
        .intern_role("http://ex.org/hasCore");
    let r_sup = ont_k8_lift
        .interner_mut()
        .intern_role("http://ex.org/hasUnit");
    let c_sub = ont_k8_lift
        .interner_mut()
        .intern_concept("http://ex.org/Core");
    let c_sup = ont_k8_lift
        .interner_mut()
        .intern_concept("http://ex.org/Unit");
    let node = ont_k8_lift
        .interner_mut()
        .intern_individual("http://ex.org/node1");
    ont_k8_lift.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(r_sub)),
        Role::Atomic(r_sup),
    ));
    ont_k8_lift.add_axiom(Axiom::SubClassOf(Concept::named(c_sub), Concept::named(c_sup)));
    ont_k8_lift.add_axiom(Axiom::ClassAssertion(
        Concept::AtLeast(12, Role::Atomic(r_sub), Box::new(Concept::named(c_sub))),
        node,
    ));
    ont_k8_lift.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(8, Role::Atomic(r_sup), Box::new(Concept::named(c_sup))),
        node,
    ));
    let cert_k8_lift =
        export_verified_inconsistency_lean4(&ont_k8_lift, None, "at_most_8_lifted_nodup")
            .expect("AtMost(8)+AtLeast(12) lifted must replay");
    assert_clean_kernel_lean(&cert_k8_lift, "at_most_8_lifted_nodup");
    dumped.push_str(&cert_k8_lift);
    dumped.push_str(
        "\n#print axioms SroiqKernel_at_most_8_lifted_nodup.at_most_8_lifted_nodup\n\n",
    );

    // 3. Explicit 8 distinct individuals against AtMost(7).
    let mut ont_k7_exp = Ontology::new();
    let r_link = ont_k7_exp
        .interner_mut()
        .intern_role("http://ex.org/links");
    let item = ont_k7_exp
        .interner_mut()
        .intern_concept("http://ex.org/Item");
    let hub = ont_k7_exp
        .interner_mut()
        .intern_individual("http://ex.org/hub");
    let mut members = Vec::new();
    for idx in 0..8 {
        let m = ont_k7_exp
            .interner_mut()
            .intern_individual(&format!("http://ex.org/m{idx}"));
        ont_k7_exp.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_link), hub, m));
        ont_k7_exp.add_axiom(Axiom::ClassAssertion(Concept::named(item), m));
        members.push(m);
    }
    ont_k7_exp.add_axiom(Axiom::DifferentIndividuals(members));
    ont_k7_exp.add_axiom(Axiom::ClassAssertion(
        Concept::AtMost(7, Role::Atomic(r_link), Box::new(Concept::named(item))),
        hub,
    ));
    let cert_k7_exp =
        export_verified_inconsistency_lean4(&ont_k7_exp, None, "at_most_7_explicit_clique")
            .expect("AtMost(7) with 8 explicit distinct individuals must replay");
    assert_clean_kernel_lean(&cert_k7_exp, "at_most_7_explicit_clique");
    dumped.push_str(&cert_k7_exp);
    dumped.push_str(
        "\n#print axioms SroiqKernel_at_most_7_explicit_clique.at_most_7_explicit_clique\n\n",
    );

    // 4. Zoned xsd:dateTimeStamp timezone-conversion clash (+02:00 vs Z).
    let mut ont_dt = Ontology::new();
    let ts_dp = ont_dt
        .interner_mut()
        .intern_data_property("http://ex.org/createdAt");
    let ev = ont_dt
        .interner_mut()
        .intern_individual("http://ex.org/ev1");
    let after_11z = DataRange::Restriction {
        base: Datatype::DateTimeStamp,
        facets: vec![(
            Facet::MinInclusive,
            Literal::typed("2026-06-01T11:00:00Z", Datatype::DateTimeStamp),
        )],
    };
    ont_dt.add_axiom(Axiom::DataPropertyRange(ts_dp, after_11z));
    ont_dt.add_axiom(Axiom::DataPropertyAssertion(
        ts_dp,
        ev,
        Literal::typed("2026-06-01T12:00:00+02:00", Datatype::DateTimeStamp),
    ));
    let cert_dt =
        export_verified_inconsistency_lean4(&ont_dt, None, "datetime_tz_omega_clash")
            .expect("zoned xsd:dateTimeStamp clash must replay");
    assert_clean_kernel_lean(&cert_dt, "datetime_tz_omega_clash");
    dumped.push_str(&cert_dt);
    dumped.push_str("\n#print axioms SroiqKernel_datetime_tz_omega_clash.datetime_tz_omega_clash\n\n");

    // 5. IEEE 754 xsd:double discrete adjacent open-interval clash (1.0 < x < nextUp(1.0)).
    let mut ont_dbl = Ontology::new();
    let dbl_dp = ont_dbl
        .interner_mut()
        .intern_data_property("http://ex.org/score");
    let s1 = ont_dbl
        .interner_mut()
        .intern_individual("http://ex.org/s1");
    let next_up_one = f64::from_bits(1.0_f64.to_bits() + 1).to_string();
    let empty_open_dbl = DataRange::Restriction {
        base: Datatype::Double,
        facets: vec![
            (
                Facet::MinExclusive,
                Literal::typed("1.0", Datatype::Double),
            ),
            (
                Facet::MaxExclusive,
                Literal::typed(next_up_one, Datatype::Double),
            ),
        ],
    };
    ont_dbl.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(dbl_dp, empty_open_dbl),
        s1,
    ));
    let cert_dbl =
        export_verified_inconsistency_lean4(&ont_dbl, None, "double_discrete_gap_clash")
            .expect("IEEE 754 xsd:double adjacent open interval clash must replay");
    assert_clean_kernel_lean(&cert_dbl, "double_discrete_gap_clash");
    dumped.push_str(&cert_dbl);
    dumped.push_str(
        "\n#print axioms SroiqKernel_double_discrete_gap_clash.double_discrete_gap_clash\n\n",
    );

    // Soundness check: xsd:float [-0.0, +0.0] is satisfiable (must NOT refute!).
    let mut ont_flt_sat = Ontology::new();
    let flt_dp = ont_flt_sat
        .interner_mut()
        .intern_data_property("http://ex.org/temp");
    let f1 = ont_flt_sat
        .interner_mut()
        .intern_individual("http://ex.org/f1");
    ont_flt_sat.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            flt_dp,
            DataRange::Restriction {
                base: Datatype::Float,
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("-0.0", Datatype::Float)),
                    (Facet::MaxInclusive, Literal::typed("0.0", Datatype::Float)),
                ],
            },
        ),
        f1,
    ));
    assert!(
        export_verified_inconsistency_lean4(&ont_flt_sat, None, "must_not_refute_zero").is_none(),
        "[-0.0, +0.0] in xsd:float is satisfiable and must never be refuted"
    );

    // 6. xsd:string Facet::Pattern concrete literal / OneOf clash.
    let mut ont_pat_lit = Ontology::new();
    let code_dp = ont_pat_lit
        .interner_mut()
        .intern_data_property("http://ex.org/code");
    let p1 = ont_pat_lit
        .interner_mut()
        .intern_individual("http://ex.org/p1");
    let pat_code = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![(
            Facet::Pattern,
            Literal::typed("[A-Z]{2}-[0-9]{3}", Datatype::String),
        )],
    };
    let bad_oneof = DataRange::OneOf(vec![
        Literal::typed("ab-123", Datatype::String),
        Literal::typed("ZZ-99", Datatype::String),
    ]);
    ont_pat_lit.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(code_dp, DataRange::Intersection(vec![pat_code, bad_oneof])),
        p1,
    ));
    let cert_pat_lit =
        export_verified_inconsistency_lean4(&ont_pat_lit, None, "string_pattern_oneof_clash")
            .expect("string Facet::Pattern + OneOf clash must replay");
    assert_clean_kernel_lean(&cert_pat_lit, "string_pattern_oneof_clash");
    assert!(cert_pat_lit.contains("dfa_0_match"));
    dumped.push_str(&cert_pat_lit);
    dumped.push_str(
        "\n#print axioms SroiqKernel_string_pattern_oneof_clash.string_pattern_oneof_clash\n\n",
    );

    // 7. xsd:string disjoint Facet::Pattern intersection clash ("[a-z]+" ∩ "[0-9]+" = ∅).
    let mut ont_pat_disj = Ontology::new();
    let tok_dp = ont_pat_disj
        .interner_mut()
        .intern_data_property("http://ex.org/token");
    let t1 = ont_pat_disj
        .interner_mut()
        .intern_individual("http://ex.org/t1");
    let alpha_only = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![(Facet::Pattern, Literal::typed("[a-z]+", Datatype::String))],
    };
    let digit_only = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![(Facet::Pattern, Literal::typed("[0-9]+", Datatype::String))],
    };
    ont_pat_disj.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(tok_dp, alpha_only),
        t1,
    ));
    ont_pat_disj.add_axiom(Axiom::DataPropertyRange(tok_dp, digit_only));
    let cert_pat_disj =
        export_verified_inconsistency_lean4(&ont_pat_disj, None, "string_pattern_disjoint_clash")
            .expect("disjoint string regex intersection must replay");
    assert_clean_kernel_lean(&cert_pat_disj, "string_pattern_disjoint_clash");
    assert!(cert_pat_disj.contains("prod_disjoint_"));
    dumped.push_str(&cert_pat_disj);
    dumped.push_str(
        "\n#print axioms SroiqKernel_string_pattern_disjoint_clash.string_pattern_disjoint_clash\n\n",
    );

    // 8. xsd:string bounded Facet::Pattern + minLength clash ("[a-z]{1,3}" ∧ minLength 4).
    let mut ont_pat_len = Ontology::new();
    let tag_dp = ont_pat_len
        .interner_mut()
        .intern_data_property("http://ex.org/tag");
    let g1 = ont_pat_len
        .interner_mut()
        .intern_individual("http://ex.org/g1");
    let short_pat = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![(
            Facet::Pattern,
            Literal::typed("[a-z]{1,3}", Datatype::String),
        )],
    };
    let min4 = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![(
            Facet::MinLength,
            Literal::typed("4", Datatype::NonNegativeInteger),
        )],
    };
    ont_pat_len.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(tag_dp, short_pat),
        g1,
    ));
    ont_pat_len.add_axiom(Axiom::DataPropertyRange(tag_dp, min4));
    let cert_pat_len =
        export_verified_inconsistency_lean4(&ont_pat_len, None, "string_pattern_minlen_clash")
            .expect("bounded regex + minLength clash must replay");
    assert_clean_kernel_lean(&cert_pat_len, "string_pattern_minlen_clash");
    assert!(cert_pat_len.contains("_len_bound"));
    dumped.push_str(&cert_pat_len);
    dumped.push_str(
        "\n#print axioms SroiqKernel_string_pattern_minlen_clash.string_pattern_minlen_clash\n",
    );

    if let Ok(path) = std::env::var("SROIQ_DUMP_TRACK7_LEAN_CERTS") {
        std::fs::write(path, dumped).expect("write dumped Track 7 Lean 4 certificates");
    }
}
