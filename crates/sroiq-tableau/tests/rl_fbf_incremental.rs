//! Differential parity & adversarial edge-case suite for Phase 1's expanded
//! OWL 2 RL rule engine (`prp-spo2`, `cls-avf`, `cls-svf1/2`, `cls-uni`,
//! complements, propositional intersection closure) and exact DRed/FBF
//! incremental maintenance (`RlProgram::apply_delta*` and
//! `ReasonerSession::apply_abox_delta`).

use sroiq_syntax::{Axiom, Concept, ConceptName, IndividualName, Ontology, Role, SubRoleExpression};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::rl::{self, RlProgram};
use sroiq_tableau::services::{ClassHierarchy, Realization, ReasonerSession};
use sroiq_tableau::{CancellationToken, Consistency, ReasonerError};
use std::collections::BTreeSet;

/// Build a full-SROIQ twin of an ontology by adding a single inert disjunction
/// over fresh unused classes (`InertA ⊑ InertB ⊔ InertC`) so `el`/`rl`/`ql`
/// fast paths are bypassed and `ReasonerSession` executes the full SROIQ
/// tableau oracle.
fn make_sroiq_oracle_twin(ont: &Ontology) -> Ontology {
    let mut twin = ont.clone();
    let inert_a = twin.interner_mut().intern_concept("urn:oracle:InertA");
    let inert_b = twin.interner_mut().intern_concept("urn:oracle:InertB");
    let inert_c = twin.interner_mut().intern_concept("urn:oracle:InertC");
    twin.add_axiom(Axiom::SubClassOf(
        Concept::named(inert_a),
        Concept::or([Concept::named(inert_b), Concept::named(inert_c)]),
    ));
    assert!(!sroiq_tableau::el::classify_supported(&twin));
    assert!(!rl::classify_supported(&twin));
    assert!(!sroiq_tableau::ql::classify_supported(&twin));
    twin
}

fn assert_hierarchy_matches_oracle(label: &str, ont: &Ontology, actual: &ClassHierarchy) {
    let orig_count = ont.interner().concept_count();
    let twin = make_sroiq_oracle_twin(ont);
    let expected = ReasonerSession::from_ontology(twin)
        .unwrap()
        .classify()
        .unwrap();

    let is_orig = |c: ConceptName| (c.as_u32() as usize) < orig_count;
    let exp_direct: BTreeSet<_> = expected
        .direct_subsumptions
        .iter()
        .copied()
        .filter(|&(a, b)| is_orig(a) && is_orig(b))
        .collect();
    let exp_unsat: BTreeSet<_> = expected
        .unsatisfiable
        .iter()
        .copied()
        .filter(|&c| is_orig(c))
        .collect();
    let mut exp_eq: Vec<Vec<ConceptName>> = expected
        .equivalence_classes
        .into_iter()
        .map(|cls| cls.into_iter().filter(|&c| is_orig(c)).collect::<Vec<_>>())
        .filter(|cls| cls.len() > 1)
        .collect();
    exp_eq.sort();
    let mut act_eq = actual.equivalence_classes.clone();
    act_eq.sort();

    assert_eq!(
        actual.unsatisfiable, exp_unsat,
        "{label}: unsatisfiable mismatch vs SROIQ oracle"
    );
    assert_eq!(
        act_eq, exp_eq,
        "{label}: equivalence_classes mismatch vs SROIQ oracle"
    );
    assert_eq!(
        actual.direct_subsumptions, exp_direct,
        "{label}: direct_subsumptions mismatch vs SROIQ oracle (full expected={:?})",
        expected.direct_subsumptions
    );
}

fn assert_realization_matches_oracle(label: &str, ont: &Ontology, actual: &Realization) {
    let orig_count = ont.interner().concept_count();
    let twin = make_sroiq_oracle_twin(ont);
    let expected = ReasonerSession::from_ontology(twin)
        .unwrap()
        .realize()
        .unwrap();
    let exp_filtered: BTreeSet<_> = expected
        .assertions
        .into_iter()
        .filter(|&(c, _)| (c.as_u32() as usize) < orig_count)
        .collect();
    assert_eq!(
        actual.assertions, exp_filtered,
        "{label}: realization mismatch vs SROIQ oracle"
    );
}

fn rebuild_from_multiset(base_tbox: &Ontology, live_abox: &[Axiom]) -> Ontology {
    let mut ont = base_tbox.clone();
    for ax in live_abox {
        ont.add_axiom(ax.clone());
    }
    ont
}

#[test]
fn expanded_rl_rules_match_full_sroiq_oracle() {
    let mut ont = Ontology::new();
    let person = ont.interner_mut().intern_concept("Person");
    let student = ont.interner_mut().intern_concept("Student");
    let course = ont.interner_mut().intern_concept("Course");
    let grad_course = ont.interner_mut().intern_concept("GradCourse");
    let mentor = ont.interner_mut().intern_concept("Mentor");
    let honoree = ont.interner_mut().intern_concept("Honoree");
    let active = ont.interner_mut().intern_concept("Active");
    let dept = ont.interner_mut().intern_concept("Dept");
    let restricted = ont.interner_mut().intern_concept("Restricted");
    let banned = ont.interner_mut().intern_concept("Banned");
    let a = ont.interner_mut().intern_concept("A");
    let b = ont.interner_mut().intern_concept("B");
    let c = ont.interner_mut().intern_concept("C");
    let triple_sub = ont.interner_mut().intern_concept("TripleSub");
    let pair_sub = ont.interner_mut().intern_concept("PairSub");

    let takes = ont.interner_mut().intern_role("takesCourse");
    let advises = ont.interner_mut().intern_role("advises");
    let reports_to = ont.interner_mut().intern_role("reportsTo");
    let works_in = ont.interner_mut().intern_role("worksIn");
    let belongs_to = ont.interner_mut().intern_role("belongsTo");
    let knows = ont.interner_mut().intern_role("knows");
    let deep_rel = ont.interner_mut().intern_role("deepRel");

    let alice = ont.interner_mut().intern_individual("alice");
    let bob = ont.interner_mut().intern_individual("bob");
    let carol = ont.interner_mut().intern_individual("carol");
    let cs101 = ont.interner_mut().intern_individual("cs101");
    let eng = ont.interner_mut().intern_individual("eng");

    // 1. `cls-svf1` + conjunctive LHS (LUBM pattern): Person ⊓ ∃takesCourse.Course ⊑ Student
    ont.add_axiom(Axiom::SubClassOf(
        Concept::and([
            Concept::named(person),
            Concept::exists(Role::Atomic(takes), Concept::named(course)),
        ]),
        Concept::named(student),
    ));
    // 2. `cls-svf2`: ∃advises.⊤ ⊑ Mentor
    ont.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(advises), Concept::Top),
        Concept::named(mentor),
    ));
    // 3. `cls-avf`: Mentor ⊑ ∀advises.(Student ⊓ Honoree)
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(mentor),
        Concept::forall(
            Role::Atomic(advises),
            Concept::and([Concept::named(student), Concept::named(honoree)]),
        ),
    ));
    // 4. `cls-uni`: (Student ⊔ Mentor) ⊑ Active
    ont.add_axiom(Axiom::SubClassOf(
        Concept::or([Concept::named(student), Concept::named(mentor)]),
        Concept::named(active),
    ));
    // 5. `prp-spo2` binary + ternary chains
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
        Role::Atomic(works_in),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![
            Role::Atomic(advises),
            Role::Atomic(reports_to),
            Role::Atomic(works_in),
        ]),
        Role::Atomic(deep_rel),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(deep_rel),
        Concept::named(dept),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(works_in)),
        Role::Atomic(belongs_to),
    ));
    // 6. Symmetric + complement + 3-way intersection to Bottom (soundness check)
    ont.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(knows)));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(restricted),
        Concept::not(Concept::named(banned)),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::and([Concept::named(a), Concept::named(b), Concept::named(c)]),
        Concept::Bottom,
    ));
    // TripleSub ⊑ A, B, C => unsatisfiable; PairSub ⊑ A, B => satisfiable!
    for sup in [a, b, c] {
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(triple_sub),
            Concept::named(sup),
        ));
    }
    for sup in [a, b] {
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(pair_sub),
            Concept::named(sup),
        ));
    }
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(grad_course),
        Concept::named(course),
    ));

    // ABox
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(grad_course), cs101));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(takes),
        alice,
        cs101,
    ));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(advises),
        carol,
        bob,
    ));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(reports_to),
        bob,
        alice,
    ));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(works_in),
        alice,
        eng,
    ));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(pair_sub), alice));

    assert!(
        rl::classify_supported(&ont),
        "expanded RL ontology must be supported"
    );
    assert!(
        !sroiq_tableau::el::classify_supported(&ont),
        "Symmetric + Forall + Not must lie outside EL"
    );

    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();
    assert!(!prog.is_inconsistent());
    // Verify key derived facts directly
    assert!(prog.has_class_membership(student, alice));
    assert!(prog.has_class_membership(mentor, carol));
    assert!(prog.has_class_membership(honoree, bob));
    assert!(prog.has_class_membership(student, bob));
    assert!(prog.has_class_membership(active, alice));
    assert!(prog.has_class_membership(active, bob));
    assert!(prog.has_class_membership(active, carol));
    assert!(prog.has_role_assertion(works_in, bob, eng));
    assert!(prog.has_role_assertion(belongs_to, bob, eng));
    assert!(prog.has_role_assertion(deep_rel, carol, eng));
    assert!(prog.has_class_membership(dept, eng));

    // Verify 100% parity against the full SROIQ tableau oracle!
    let h = rl::classify(&ont).unwrap();
    assert!(h.unsatisfiable.contains(&triple_sub));
    assert!(
        !h.unsatisfiable.contains(&pair_sub),
        "3-way A ⊓ B ⊓ C ⊑ ⊥ must NOT make PairSub (A ⊓ B) unsatisfiable!"
    );
    assert_hierarchy_matches_oracle("expanded_rl_rules", &ont, &h);

    let r = rl::realize(&ont).unwrap();
    assert_realization_matches_oracle("expanded_rl_rules", &ont, &r);
}

#[test]
fn propositional_intersection_tbox_closure_outside_el_matches_oracle() {
    let mut ont = Ontology::new();
    let a = ont.interner_mut().intern_concept("A");
    let d1 = ont.interner_mut().intern_concept("D1");
    let d2 = ont.interner_mut().intern_concept("D2");
    let e = ont.interner_mut().intern_concept("E");
    let sym = ont.interner_mut().intern_role("sym");
    let x = ont.interner_mut().intern_individual("x");

    ont.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(sym)));
    ont.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(d1)));
    ont.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(d2)));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::and([Concept::named(d1), Concept::named(d2)]),
        Concept::named(e),
    ));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));

    assert!(rl::classify_supported(&ont));
    assert!(!sroiq_tableau::el::classify_supported(&ont));

    let h = rl::classify(&ont).unwrap();
    assert_hierarchy_matches_oracle("prop_intersection_tbox", &ont, &h);

    let r = rl::realize(&ont).unwrap();
    assert_eq!(
        r.assertions,
        BTreeSet::from([(a, x)]),
        "A is strictly more specific than E, so realization must report only (A, x)"
    );
    assert_realization_matches_oracle("prop_intersection_tbox", &ont, &r);
}

#[test]
fn has_value_plus_exists_lhs_closed_natively_in_rl_matching_sroiq() {
    // C ⊑ ∃R.{a} AND ∃R.⊤ ⊑ D implies TBox subsumption C ⊑ D.
    // Stage 3 witness probing closes this natively inside RL and matches the
    // full SROIQ oracle 100%.
    let mut ont = Ontology::new();
    let c = ont.interner_mut().intern_concept("C");
    let d = ont.interner_mut().intern_concept("D");
    let r = ont.interner_mut().intern_role("R");
    let a = ont.interner_mut().intern_individual("a");

    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(c),
        Concept::exists(Role::Atomic(r), Concept::nominal(a)),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(r), Concept::Top),
        Concept::named(d),
    ));

    assert!(rl::classify_supported(&ont));
    let h = rl::classify(&ont).unwrap();
    assert_hierarchy_matches_oracle("hasValue-plus-exists-top", &ont, &h);
    assert!(
        h.direct_subsumptions.contains(&(c, d)),
        "Stage 3 RL witness probing must derive C ⊑ D: {:?}",
        h.direct_subsumptions
    );
}

#[test]
fn fbf_symmetric_and_inverse_cycle_has_no_circular_self_support() {
    // Classic DRed trap: Sym(R), Inv(R, S).
    // R(a, b) derives R(b, a), S(b, a), S(a, b) — a 4-node mutually supporting cycle.
    // Deleting R(a, b) MUST clear all four facts (never letting S(b, a) re-derive R(a, b)!).
    let mut ont = Ontology::new();
    let r = ont.interner_mut().intern_role("R");
    let s = ont.interner_mut().intern_role("S");
    let a = ont.interner_mut().intern_individual("a");
    let b = ont.interner_mut().intern_individual("b");
    ont.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
    ont.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(r),
        Role::Atomic(s),
    ));
    let r_ab = Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b);
    let s_ba = Axiom::ObjectPropertyAssertion(Role::Atomic(s), b, a);
    ont.add_axiom(r_ab.clone());

    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();
    assert!(prog.has_role_assertion(r, a, b));
    assert!(prog.has_role_assertion(r, b, a));
    assert!(prog.has_role_assertion(s, b, a));
    assert!(prog.has_role_assertion(s, a, b));

    // Retract sole support R(a, b) -> all 4 facts must vanish.
    let out = prog.apply_delta(&[], std::slice::from_ref(&r_ab));
    assert_eq!(out.overdeleted_role, 4);
    assert_eq!(out.rederived_role, 0);
    assert!(prog.role_assertions_btree().is_empty());

    // Add both R(a, b) and S(b, a), then retract R(a, b) -> all 4 survive via S(b, a)!
    // Backward explicit-proof pruning immediately proves R(a, b) alive from S(b, a) ∈ E'.
    prog.apply_delta(&[r_ab.clone(), s_ba.clone()], &[]);
    let out2 = prog.apply_delta(&[], std::slice::from_ref(&r_ab));
    assert_eq!(
        out2.overdeleted_role, 0,
        "backward FBF pruning must keep R(a, b) alive directly from explicit S(b, a)"
    );
    assert!(prog.has_role_assertion(r, a, b));
    assert!(prog.has_role_assertion(r, b, a));
    assert!(prog.has_role_assertion(s, b, a));
    assert!(prog.has_role_assertion(s, a, b));

    // Now retract S(b, a) -> all 4 vanish cleanly.
    prog.apply_delta(&[], &[s_ba]);
    assert!(prog.role_assertions_btree().is_empty());
}

#[test]
fn fbf_diamond_transitive_and_property_chain_rederivation() {
    let mut ont = Ontology::new();
    let t = ont.interner_mut().intern_role("T");
    let p = ont.interner_mut().intern_role("P");
    let q = ont.interner_mut().intern_role("Q");
    let s = ont.interner_mut().intern_role("S");
    let a = ont.interner_mut().intern_individual("a");
    let b = ont.interner_mut().intern_individual("b");
    let c = ont.interner_mut().intern_individual("c");
    let d = ont.interner_mut().intern_individual("d");

    ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(t)));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(p), Role::Atomic(q)]),
        Role::Atomic(s),
    ));

    let t_ab = Axiom::ObjectPropertyAssertion(Role::Atomic(t), a, b);
    let t_bd = Axiom::ObjectPropertyAssertion(Role::Atomic(t), b, d);
    let t_ac = Axiom::ObjectPropertyAssertion(Role::Atomic(t), a, c);
    let t_cd = Axiom::ObjectPropertyAssertion(Role::Atomic(t), c, d);
    let p_ab = Axiom::ObjectPropertyAssertion(Role::Atomic(p), a, b);
    let q_bd = Axiom::ObjectPropertyAssertion(Role::Atomic(q), b, d);
    let p_ac = Axiom::ObjectPropertyAssertion(Role::Atomic(p), a, c);
    let q_cd = Axiom::ObjectPropertyAssertion(Role::Atomic(q), c, d);

    for ax in [&t_ab, &t_bd, &t_ac, &t_cd, &p_ab, &q_bd, &p_ac, &q_cd] {
        ont.add_axiom(ax.clone());
    }

    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();
    assert!(prog.has_role_assertion(t, a, d));
    assert!(prog.has_role_assertion(s, a, d));

    // Delete left diamond branch (both transitive + chain premises simultaneously!)
    // Backward explicit-proof pruning keeps T(a, d) and S(a, d) alive directly from
    // the right explicit branch without over-deleting them!
    let out = prog.apply_delta(&[], &[t_ab, p_ab, q_bd]);
    assert!(
        out.overdeleted_role <= 3,
        "backward FBF pruning must avoid over-deleting T(a,d)/S(a,d): {out:?}"
    );
    assert!(!prog.has_role_assertion(t, a, b));
    assert!(prog.has_role_assertion(t, a, d));
    assert!(prog.has_role_assertion(s, a, d));

    // Delete right diamond branch too -> both T(a, d) and S(a, d) retract cleanly.
    prog.apply_delta(&[], &[t_ac, p_ac, q_cd]);
    assert!(!prog.has_role_assertion(t, a, d));
    assert!(!prog.has_role_assertion(s, a, d));
}

#[test]
fn session_fbf_hub_mutations_clashes_multiplicities_cow_and_cancel() {
    let mut ont = Ontology::new();
    let entity = ont.interner_mut().intern_concept("Entity");
    let worker = ont.interner_mut().intern_concept("Worker");
    let senior = ont.interner_mut().intern_concept("Senior");
    let dept = ont.interner_mut().intern_concept("Dept");
    let flagged = ont.interner_mut().intern_concept("Flagged");
    let works_in = ont.interner_mut().intern_role("worksIn");
    let reports_to = ont.interner_mut().intern_role("reportsTo");
    let blocked = ont.interner_mut().intern_role("blocked");

    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(worker),
        Concept::named(entity),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(senior),
        Concept::named(worker),
    ));
    ont.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(worker),
        Concept::named(dept),
    ]));
    ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(reports_to)));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
        Role::Atomic(works_in),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::and([
            Concept::named(worker),
            Concept::exists(Role::Atomic(works_in), Concept::named(dept)),
        ]),
        Concept::named(senior),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(senior),
        Concept::forall(Role::Atomic(blocked), Concept::named(flagged)),
    ));
    ont.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Atomic(blocked)));

    let hub = ont.interner_mut().intern_individual("hub_dept");
    let lead = ont.interner_mut().intern_individual("lead");
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(dept), hub));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(worker), lead));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(works_in),
        lead,
        hub,
    ));

    // Build a 100%-connected hub graph (all 500 individuals connect to `hub`).
    let mut members: Vec<IndividualName> = Vec::with_capacity(500);
    for i in 0..500 {
        let ind = ont.interner_mut().intern_individual(&format!("u_{i}"));
        members.push(ind);
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(worker), ind));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(reports_to),
            ind,
            lead,
        ));
    }

    assert!(rl::realize_supported(&ont));
    let mut session = ReasonerSession::from_ontology(ont.clone()).unwrap();
    // Establish initial baseline via empty delta (cold RL FBF init).
    let init = session.apply_abox_delta(&AboxDelta::empty()).unwrap();
    assert!(init.added.contains(&(senior, members[0])));
    assert!(init.added.contains(&(dept, hub)));

    // 1. Cloned session COW isolation
    let snapshot = session.clone();

    // 2. Duplicate multiplicity semantics on a base assertion
    let u0_worker = Axiom::ClassAssertion(Concept::named(worker), members[0]);
    let u0_reports = Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), members[0], lead);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![u0_worker.clone()],
            removes: vec![],
        })
        .unwrap();
    // Remove once -> still live (multiplicity 2 -> 1)!
    let d_still = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![u0_worker.clone()],
        })
        .unwrap();
    assert!(d_still.added.is_empty() && d_still.removed.is_empty());
    // Remove twice more -> base copy retracted, excess remove ignored!
    let d_gone = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![u0_worker.clone(), u0_worker.clone()],
        })
        .unwrap();
    assert!(d_gone.removed.contains(&(senior, members[0])));
    // Re-add once -> immediately restored (no phantom tombstone!).
    let d_back = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![u0_worker.clone()],
            removes: vec![],
        })
        .unwrap();
    assert!(d_back.added.contains(&(senior, members[0])));

    // 3. Hub edge retraction drops ALL 500 downstream Senior types in one FBF delta!
    let lead_hub = Axiom::ObjectPropertyAssertion(Role::Atomic(works_in), lead, hub);
    let d_hub_del = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![lead_hub.clone()],
        })
        .unwrap();
    assert_eq!(d_hub_del.removed.len(), 501); // lead + 500 members lost Senior
    assert_eq!(d_hub_del.added.len(), 501); // lead + 500 members fell back to Worker

    // Snapshot clone MUST still see Senior for everyone!
    assert!(
        snapshot
            .realize()
            .unwrap()
            .assertions
            .contains(&(senior, members[0]))
    );

    // Re-attach hub edge -> all 501 become Senior again!
    let d_hub_add = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![lead_hub.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(d_hub_add.added.len(), 501);
    assert_eq!(d_hub_add.removed.len(), 501);

    // 4. Clash introduction & clash recovery (both disjoint class AND irreflexive role)
    let clash_cls = Axiom::ClassAssertion(Concept::named(dept), lead);
    let d_clash = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![clash_cls.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(d_clash.removed.len(), 502); // 501 workers + hub
    assert!(session.incremental_baseline().unwrap().assertions.is_empty());
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);

    let d_recover = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![clash_cls],
        })
        .unwrap();
    assert_eq!(d_recover.added.len(), 502);
    assert_eq!(session.check_consistency(), Consistency::Consistent);

    let irr_clash = Axiom::ObjectPropertyAssertion(Role::Atomic(blocked), members[1], members[1]);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![irr_clash.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![irr_clash],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);

    // 5. Pre-cancelled delta preserves exact state and retries cleanly
    let before_cancel = session.incremental_baseline().unwrap().assertions;
    let cancel = CancellationToken::new();
    cancel.cancel();
    let res = session.apply_abox_delta_with_cancel(
        &AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(blocked),
                lead,
                members[2],
            )],
            removes: vec![u0_reports.clone(), lead_hub.clone()],
        },
        &cancel,
    );
    assert!(matches!(res, Err(ReasonerError::Cancelled)));
    assert_eq!(
        session.incremental_baseline().unwrap().assertions,
        before_cancel,
        "cancelled FBF delta must preserve baseline atomically"
    );
    assert_eq!(
        session.realize().unwrap().assertions,
        before_cancel,
        "cancelled FBF delta must preserve live RlProgram"
    );
    let _ = u0_reports;

    // 6. Seamless escalation from RL FBF to full SROIQ on a non-RL delta axiom
    let non_rl = Axiom::DifferentIndividuals(vec![members[0], members[1]]);
    let _ = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![non_rl.clone()],
            removes: vec![],
        })
        .unwrap();
    let mut expected_ont = ont;
    expected_ont.add_axiom(non_rl);
    let expected = ReasonerSession::from_ontology(expected_ont)
        .unwrap()
        .realize()
        .unwrap();
    assert_eq!(session.realize().unwrap().assertions, expected.assertions);
}

#[test]
fn randomized_stateful_fbf_differential_parity_100_steps() {
    // Rich RL TBox/RBox covering EVERY supported rule & clash detector simultaneously.
    let mut base_tbox = Ontology::new();
    let c0 = base_tbox.interner_mut().intern_concept("C0");
    let c1 = base_tbox.interner_mut().intern_concept("C1");
    let c2 = base_tbox.interner_mut().intern_concept("C2");
    let c3 = base_tbox.interner_mut().intern_concept("C3");
    let c4 = base_tbox.interner_mut().intern_concept("C4");
    let c5 = base_tbox.interner_mut().intern_concept("C5");
    let c6 = base_tbox.interner_mut().intern_concept("C6");
    let c7 = base_tbox.interner_mut().intern_concept("C7");
    let classes = [c0, c1, c2, c3, c4, c5, c6, c7];

    let r0 = base_tbox.interner_mut().intern_role("R0");
    let r1 = base_tbox.interner_mut().intern_role("R1");
    let r2 = base_tbox.interner_mut().intern_role("R2");
    let r3 = base_tbox.interner_mut().intern_role("R3");
    let r4 = base_tbox.interner_mut().intern_role("R4");
    let r5 = base_tbox.interner_mut().intern_role("R5");
    let roles = [r0, r1, r2, r3, r4, r5];

    let inds: Vec<IndividualName> = (0..6)
        .map(|i| base_tbox.interner_mut().intern_individual(&format!("i{i}")))
        .collect();

    // TBox / RBox rules
    base_tbox.add_axiom(Axiom::SubClassOf(Concept::named(c0), Concept::named(c1)));
    base_tbox.add_axiom(Axiom::SubClassOf(Concept::named(c1), Concept::named(c2)));
    base_tbox.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(c3),
        Concept::and([Concept::named(c1), Concept::named(c4)]),
    ]));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(c2),
        Concept::forall(Role::Atomic(r0), Concept::named(c4)),
    ));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(r1), Concept::named(c4)),
        Concept::named(c5),
    ));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::or([Concept::named(c5), Concept::named(c6)]),
        Concept::named(c7),
    ));
    base_tbox.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(r2),
        Concept::named(c6),
    ));
    base_tbox.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(r3),
        Concept::named(c0),
    ));
    base_tbox.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(r0)),
        Role::Atomic(r1),
    ));
    base_tbox.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r1)));
    base_tbox.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r2)));
    base_tbox.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(r0),
        Role::Atomic(r3),
    ));
    base_tbox.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(r2), Role::Atomic(r3)]),
        Role::Atomic(r4),
    ));
    // Clash detectors (on simple role `r5` per OWL 2 global simple-role restriction)
    base_tbox.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(c0),
        Concept::named(c6),
    ]));
    base_tbox.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r5)));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(c3),
        Concept::at_most(0, Role::Atomic(r5), Concept::named(c5)),
    ));

    assert!(rl::realize_supported(&base_tbox));

    // Deterministic xorshift64 PRNG
    let mut seed: u64 = 0x5EED_FBF0_2026_1214;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut live_abox: Vec<Axiom> = Vec::new();
    let mut inc_prog = RlProgram::from_ontology(&base_tbox).unwrap();
    inc_prog.saturate();
    let mut inc_session = ReasonerSession::from_ontology(base_tbox.clone()).unwrap();
    let mut tracked_realization: BTreeSet<(ConceptName, IndividualName)> = BTreeSet::new();

    for step in 0..100 {
        let mut adds = Vec::new();
        let mut removes = Vec::new();

        // Add 0..=3 random ground axioms
        let num_adds = (next_u64() % 4) as usize;
        for _ in 0..num_adds {
            let ax = if next_u64() % 2 == 0 {
                let c = classes[(next_u64() as usize) % classes.len()];
                let a = inds[(next_u64() as usize) % inds.len()];
                Axiom::ClassAssertion(Concept::named(c), a)
            } else {
                let r = roles[(next_u64() as usize) % roles.len()];
                let a = inds[(next_u64() as usize) % inds.len()];
                let b = inds[(next_u64() as usize) % inds.len()];
                Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b)
            };
            adds.push(ax);
        }

        // Remove 0..=3 existing (or occasionally absent) ground axioms
        let num_rems = (next_u64() % 4) as usize;
        for _ in 0..num_rems {
            if !live_abox.is_empty() && next_u64() % 5 != 0 {
                let idx = (next_u64() as usize) % live_abox.len();
                removes.push(live_abox[idx].clone());
            } else {
                let c = classes[(next_u64() as usize) % classes.len()];
                let a = inds[(next_u64() as usize) % inds.len()];
                removes.push(Axiom::ClassAssertion(Concept::named(c), a));
            }
        }

        // Update ground-truth multiset: apply adds then removes (matching multiset net semantics)
        // Wait: match `cancel_pairs_in_place` + live-bounded removal exactly!
        let mut step_adds = adds.clone();
        let mut step_rems = removes.clone();
        // Cancel pairs within this batch
        let mut i = 0;
        while i < step_adds.len() {
            if let Some(pos) = step_rems.iter().position(|r| r == &step_adds[i]) {
                step_adds.remove(i);
                step_rems.remove(pos);
            } else {
                i += 1;
            }
        }
        // Apply surviving removes against live_abox (bounded by existing multiplicity)
        for rem in &step_rems {
            if let Some(pos) = live_abox.iter().position(|x| x == rem) {
                live_abox.swap_remove(pos);
            }
        }
        live_abox.extend(step_adds);

        // 1. Direct `RlProgram::apply_delta` vs fresh `RlProgram`
        inc_prog.apply_delta(&adds, &removes);
        let fresh_ont = rebuild_from_multiset(&base_tbox, &live_abox);
        let mut fresh_prog = RlProgram::from_ontology(&fresh_ont).unwrap();
        fresh_prog.saturate();

        assert_eq!(
            inc_prog.class_membership_btree(),
            fresh_prog.class_membership_btree(),
            "step {step}: direct RlProgram class_membership mismatch"
        );
        assert_eq!(
            inc_prog.role_assertions_btree(),
            fresh_prog.role_assertions_btree(),
            "step {step}: direct RlProgram role_assertions mismatch"
        );
        assert_eq!(
            inc_prog.is_inconsistent(),
            fresh_prog.is_inconsistent(),
            "step {step}: direct RlProgram inconsistency mismatch"
        );

        // 2. `ReasonerSession::apply_abox_delta` vs fresh `ReasonerSession`
        let delta_out = inc_session
            .apply_abox_delta(&AboxDelta { adds, removes })
            .unwrap();
        for rem in &delta_out.removed {
            assert!(
                tracked_realization.remove(rem),
                "step {step}: RealizationDelta::removed contained absent pair {rem:?}"
            );
        }
        for add in &delta_out.added {
            assert!(
                tracked_realization.insert(*add),
                "step {step}: RealizationDelta::added contained duplicate pair {add:?}"
            );
        }

        let fresh_session = ReasonerSession::from_ontology(fresh_ont).unwrap();
        let fresh_real = fresh_session.realize().unwrap();
        let fresh_cons = fresh_session.check_consistency();

        assert_eq!(
            tracked_realization, fresh_real.assertions,
            "step {step}: cumulative RealizationDelta mismatch vs fresh session"
        );
        assert_eq!(
            inc_session.incremental_baseline().unwrap().assertions,
            fresh_real.assertions,
            "step {step}: incremental_baseline mismatch vs fresh session"
        );
        assert_eq!(
            inc_session.realize().unwrap().assertions,
            fresh_real.assertions,
            "step {step}: session.realize() mismatch vs fresh session"
        );
        assert_eq!(
            inc_session.check_consistency(),
            fresh_cons,
            "step {step}: session.check_consistency() mismatch vs fresh session"
        );
    }
}

#[test]
fn adversarial_has_value_directionality_and_tbox_witness_closure_matches_sroiq_oracle() {
    // 1. Directionality: one-way SubClassOf(C, ∃R.{a}) must NOT derive C(bob) from R(bob, a);
    //    one-way SubClassOf(∃R.{a}, E) derives E(bob) without firing cls-hv1;
    //    EquivalentClasses(Eq, ∃R.{a}) fires both directions.
    {
        let mut ont = Ontology::new();
        let c = ont.interner_mut().intern_concept("C");
        let e = ont.interner_mut().intern_concept("E");
        let eq = ont.interner_mut().intern_concept("Eq");
        let r = ont.interner_mut().intern_role("R");
        let s = ont.interner_mut().intern_role("S");
        let a = ont.interner_mut().intern_individual("a");
        let bob = ont.interner_mut().intern_individual("bob");
        let carol = ont.interner_mut().intern_individual("carol");
        let dave = ont.interner_mut().intern_individual("dave");

        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::nominal(a)),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::nominal(a)),
            Concept::named(e),
        ));
        ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(eq),
            Concept::exists(Role::Atomic(s), Concept::nominal(a)),
        ]));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), bob, a));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(e), carol));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(s), dave, a));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(eq), carol));

        assert!(rl::classify_supported(&ont));
        let h = rl::classify(&ont).unwrap();
        let real = rl::realize(&ont).unwrap();
        assert_hierarchy_matches_oracle("hasValue-directionality", &ont, &h);
        assert_realization_matches_oracle("hasValue-directionality", &ont, &real);
        // C ⊑ ∃R.{a} ⊑ E ⇒ C ⊑ E; bob has E (NOT C!).
        assert!(h.direct_subsumptions.contains(&(c, e)));
        assert!(!real.assertions.contains(&(c, bob)));
        assert!(real.assertions.contains(&(e, bob)));
        assert!(real.assertions.contains(&(eq, dave)));
    }

    // 2. Stage 3 TBox witness closure: Domain, ∃R.B + ABox B(a), ≤0 R.D + D(a),
    //    Sym+Asym clash, Range(⊥) clash, and compound LHS `(A ⊓ B) ⊑ ∃R.{a}`!
    {
        let mut ont = Ontology::new();
        let a_cls = ont.interner_mut().intern_concept("A");
        let b_cls = ont.interner_mut().intern_concept("B");
        let c_cls = ont.interner_mut().intern_concept("C");
        let d_cls = ont.interner_mut().intern_concept("D");
        let e_cls = ont.interner_mut().intern_concept("E");
        let f_cls = ont.interner_mut().intern_concept("F");
        let g_cls = ont.interner_mut().intern_concept("G");
        let unsat_max = ont.interner_mut().intern_concept("UnsatMax");
        let unsat_asym = ont.interner_mut().intern_concept("UnsatAsym");
        let unsat_rng = ont.interner_mut().intern_concept("UnsatRng");
        let bot_cls = ont.interner_mut().intern_concept("BotCls");
        let r = ont.interner_mut().intern_role("R");
        let r_asym = ont.interner_mut().intern_role("RAsym");
        let r_rng = ont.interner_mut().intern_role("RRng");
        let nom = ont.interner_mut().intern_individual("nom");

        // C ⊑ ∃R.{nom}, Domain(R, D), (∃R.B ⊑ E), B(nom) ⇒ C ⊑ D and C ⊑ E.
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(c_cls),
            Concept::exists(Role::Atomic(r), Concept::nominal(nom)),
        ));
        ont.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(d_cls),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(b_cls)),
            Concept::named(e_cls),
        ));
        let nom_is_b = Axiom::ClassAssertion(Concept::named(b_cls), nom);
        ont.add_axiom(nom_is_b.clone());

        // Compound LHS: (A ⊓ F) ⊑ ∃R.{nom}, G ⊑ A, G ⊑ F ⇒ G ⊑ D, G ⊑ E.
        ont.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a_cls), Concept::named(f_cls)]),
            Concept::exists(Role::Atomic(r), Concept::nominal(nom)),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(g_cls),
            Concept::named(a_cls),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(g_cls),
            Concept::named(f_cls),
        ));

        // UnsatMax ⊑ ∃R.{nom} ⊓ ≤0 R.B with B(nom) ⇒ UnsatMax unsatisfiable.
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(unsat_max),
            Concept::and([
                Concept::exists(Role::Atomic(r), Concept::nominal(nom)),
                Concept::at_most(0, Role::Atomic(r), Concept::named(b_cls)),
            ]),
        ));

        // UnsatAsym ⊑ ∃RAsym.{nom}, Sym(RAsym), Asym(RAsym) ⇒ UnsatAsym unsatisfiable.
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(unsat_asym),
            Concept::exists(Role::Atomic(r_asym), Concept::nominal(nom)),
        ));
        ont.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r_asym)));
        ont.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r_asym)));

        // UnsatRng ⊑ ∃RRng.{nom}, Range(RRng, BotCls), BotCls ⊑ ⊥ ⇒ UnsatRng unsatisfiable
        // while the ontology itself stays consistent!
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(unsat_rng),
            Concept::exists(Role::Atomic(r_rng), Concept::nominal(nom)),
        ));
        ont.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(r_rng),
            Concept::named(bot_cls),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(bot_cls),
            Concept::Bottom,
        ));

        assert!(rl::classify_supported(&ont));
        let h = rl::classify(&ont).unwrap();
        let real = rl::realize(&ont).unwrap();
        assert_hierarchy_matches_oracle("hasValue-witness-closure", &ont, &h);
        assert_realization_matches_oracle("hasValue-witness-closure", &ont, &real);
        assert!(h.unsatisfiable.contains(&unsat_max));
        assert!(h.unsatisfiable.contains(&unsat_asym));
        assert!(h.unsatisfiable.contains(&unsat_rng));
        assert!(h.unsatisfiable.contains(&bot_cls));
        assert!(!h.unsatisfiable.contains(&c_cls));
        assert!(!h.unsatisfiable.contains(&g_cls));

        // Retracting B(nom) via ReasonerSession::apply_abox_delta must delegate off FBF
        // so Stage 3 witness probing re-runs: UnsatMax becomes satisfiable and C ⋢ E!
        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![nom_is_b],
            })
            .unwrap();
        let h_after = session.classify().unwrap();
        assert!(!h_after.unsatisfiable.contains(&unsat_max));
        assert!(!h_after.direct_subsumptions.contains(&(c_cls, e_cls)));
        assert!(h_after.direct_subsumptions.contains(&(c_cls, d_cls)));
    }
}

#[test]
fn adversarial_inconsistent_rl_and_ql_classify_all_concepts_unsat_matches_sroiq_oracle() {
    // 1. Inconsistent OWL 2 RL ontology (cold + FBF clash introduction + recovery).
    {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("A");
        let b = ont.interner_mut().intern_concept("B");
        let c = ont.interner_mut().intern_concept("C");
        let d = ont.interner_mut().intern_concept("D");
        let r = ont.interner_mut().intern_role("R");
        let x = ont.interner_mut().intern_individual("x");
        // Include a transitive role so RL (not EL) handles cold classify.
        ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        ont.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        ont.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));
        let bx = Axiom::ClassAssertion(Concept::named(b), x);

        let mut ont_incons = ont.clone();
        ont_incons.add_axiom(bx.clone());
        assert!(rl::classify_supported(&ont_incons));
        let h_rl = rl::classify(&ont_incons).unwrap();
        assert_hierarchy_matches_oracle("inconsistent-rl-cold", &ont_incons, &h_rl);
        assert_eq!(h_rl.unsatisfiable, BTreeSet::from([a, b, c, d]));
        assert!(h_rl.direct_subsumptions.is_empty());
        assert!(h_rl.equivalence_classes.is_empty());

        // Via ReasonerSession FBF clash introduction -> hot classify / consistency / realize!
        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.classify().unwrap().unsatisfiable.is_empty());

        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![bx.clone()],
                removes: vec![],
            })
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
        let h_hot = session.classify().unwrap();
        assert_eq!(h_hot.unsatisfiable, BTreeSet::from([a, b, c, d]));
        assert!(h_hot.direct_subsumptions.is_empty());
        assert!(session.realize().unwrap().assertions.is_empty());

        // Clash recovery restores consistent hierarchy immediately!
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![bx],
            })
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let h_rec = session.classify().unwrap();
        assert!(h_rec.unsatisfiable.is_empty());
        assert!(h_rec.direct_subsumptions.contains(&(c, d)));
    }

    // 2. Inconsistent OWL 2 QL ontology (QL-only via inverse ObjectPropertyAssertion + DisjointClasses clash).
    {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("A");
        let b = ont.interner_mut().intern_concept("B");
        let c = ont.interner_mut().intern_concept("C");
        let d = ont.interner_mut().intern_concept("D");
        let r = ont.interner_mut().intern_role("ql_only_rel");
        let x = ont.interner_mut().intern_individual("x");
        let y = ont.interner_mut().intern_individual("y");
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Inverse(r), x, y));
        ont.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        ont.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(b), x));

        assert!(sroiq_tableau::ql::classify_supported(&ont));
        assert!(!rl::classify_supported(&ont));
        let h_ql = sroiq_tableau::ql::classify(&ont).unwrap();
        assert_hierarchy_matches_oracle("inconsistent-ql", &ont, &h_ql);
        assert_eq!(h_ql.unsatisfiable, BTreeSet::from([a, b, c, d]));
        assert!(h_ql.direct_subsumptions.is_empty());
        assert!(h_ql.equivalence_classes.is_empty());
    }
}

#[test]
fn adversarial_sliding_window_overlay_cancellation_fast_path_exact() {
    let mut ont = Ontology::new();
    let item = ont.interner_mut().intern_concept("Item");
    let hot = ont.interner_mut().intern_concept("Hot");
    let link = ont.interner_mut().intern_role("link");
    ont.add_axiom(Axiom::SubClassOf(Concept::named(hot), Concept::named(item)));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(link),
        Concept::named(hot),
    ));

    let hub = ont.interner_mut().intern_individual("hub");
    let mut inds = Vec::with_capacity(600);
    for i in 0..600 {
        inds.push(ont.interner_mut().intern_individual(&format!("n_{i}")));
    }

    let mut session = ReasonerSession::from_ontology(ont).unwrap();
    // Grow overlay to 256 live adds so 1-item removes trigger the reverse-LIFO fast path
    // (`delta_removes.len() * 8 < live_adds.len()`).
    let mut ring: std::collections::VecDeque<Axiom> = std::collections::VecDeque::new();
    for &ind in &inds[..256] {
        let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(link), ind, hub);
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![ax.clone()],
                removes: vec![],
            })
            .unwrap();
        ring.push_back(ax);
    }
    assert_eq!(session.incremental_baseline().unwrap().assertions.len(), 256);

    // Slide window 1,000 steps (re-adding duplicates and retiring oldest entries).
    for step in 0..1000usize {
        let ind = inds[(256 + step) % inds.len()];
        let add_ax = Axiom::ObjectPropertyAssertion(Role::Atomic(link), ind, hub);
        let rem_ax = ring.pop_front().unwrap();
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![add_ax.clone()],
                removes: vec![rem_ax],
            })
            .unwrap();
        ring.push_back(add_ax);
    }

    // Verify exact final live set matches the surviving 256-entry window.
    let expected_inds: BTreeSet<IndividualName> = ring
        .iter()
        .map(|ax| match ax {
            Axiom::ObjectPropertyAssertion(_, a, _) => *a,
            _ => unreachable!(),
        })
        .collect();
    let expected_assertions: BTreeSet<(ConceptName, IndividualName)> =
        expected_inds.into_iter().map(|i| (hot, i)).collect();
    assert_eq!(
        session.incremental_baseline().unwrap().assertions,
        expected_assertions
    );
    assert_eq!(session.realize().unwrap().assertions, expected_assertions);
    assert_eq!(session.check_consistency(), Consistency::Consistent);
}

#[test]
fn parallel_bsp_fbf_byte_identical_across_thread_counts_1_2_4_8() {
    // 6,000-individual graph (> PARALLEL_WAVE_THRESHOLD = 4,096) exercising
    // property chains, inverse, transitive, domain, range, cls-avf, cls-svf1,
    // and large batch FBF deletions/additions (> PARALLEL_BSTEP_THRESHOLD).
    let mut ont = Ontology::new();
    let worker = ont.interner_mut().intern_concept("Worker");
    let employee = ont.interner_mut().intern_concept("Employee");
    let dept = ont.interner_mut().intern_concept("Department");
    let org = ont.interner_mut().intern_concept("Organization");
    let active = ont.interner_mut().intern_concept("Active");
    let senior = ont.interner_mut().intern_concept("Senior");
    let works_in = ont.interner_mut().intern_role("worksIn");
    let part_of = ont.interner_mut().intern_role("partOf");
    let member_of = ont.interner_mut().intern_role("memberOf");
    let has_member = ont.interner_mut().intern_role("hasMember");

    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(worker),
        Concept::named(employee),
    ));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(works_in),
        Concept::named(worker),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(works_in),
        Concept::named(dept),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(works_in), Role::Atomic(part_of)]),
        Role::Atomic(member_of),
    ));
    ont.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(member_of),
        Role::Atomic(has_member),
    ));
    ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(part_of)));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(worker),
        Concept::forall(Role::Atomic(works_in), Concept::named(active)),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(works_in), Concept::named(dept)),
        Concept::named(senior),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(part_of),
        Concept::named(org),
    ));

    let hub = ont.interner_mut().intern_individual("univ0");
    let mut depts = Vec::with_capacity(20);
    for d in 0..20 {
        let ind = ont.interner_mut().intern_individual(&format!("dept_{d}"));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(part_of),
            ind,
            hub,
        ));
        depts.push(ind);
    }
    let mut edges = Vec::with_capacity(6000);
    for i in 0..6000 {
        let u = ont.interner_mut().intern_individual(&format!("u_{i}"));
        let d = depts[i % depts.len()];
        let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(works_in), u, d);
        ont.add_axiom(ax.clone());
        edges.push(ax);
    }

    let del_batch: Vec<Axiom> = edges.iter().take(2500).cloned().collect();
    let add_batch: Vec<Axiom> = edges.iter().take(1000).cloned().collect();

    let run_with_threads = |threads: usize| {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        pool.install(|| {
            let mut prog = RlProgram::from_ontology(&ont).unwrap();
            prog.saturate();
            let cold_cls = prog.class_membership_btree();
            let cold_role = prog.role_assertions_btree();
            let del_out = prog.apply_delta(&[], &del_batch);
            let post_del_cls = prog.class_membership_btree();
            let post_del_role = prog.role_assertions_btree();
            let add_out = prog.apply_delta(&add_batch, &[]);
            let post_add_cls = prog.class_membership_btree();
            let post_add_role = prog.role_assertions_btree();
            (
                cold_cls,
                cold_role,
                del_out.net_removed_class.len(),
                post_del_cls,
                post_del_role,
                add_out.net_added_class.len(),
                post_add_cls,
                post_add_role,
            )
        })
    };

    let baseline = run_with_threads(1);
    for threads in [2, 4, 8] {
        let got = run_with_threads(threads);
        assert_eq!(
            got, baseline,
            "parallel BSP FBF diverged between 1 thread and {threads} threads"
        );
    }
}

#[test]
fn pillar2_4_equality_and_key_rules_match_full_sroiq_oracle() {
    // 1. Functional, InverseFunctional, <=1 R.D (cls-maxqc1), HasKey (composite +
    //    inverse + anonymous witness rules), SameIndividual, and DifferentIndividuals.
    {
        let mut ont = Ontology::new();
        let person = ont.interner_mut().intern_concept("Person");
        let vip = ont.interner_mut().intern_concept("VIP");
        let reviewer = ont.interner_mut().intern_concept("Reviewer");
        let badge = ont.interner_mut().intern_concept("Badge");
        let tag = ont.interner_mut().intern_concept("Tag");
        let citizen = ont.interner_mut().intern_concept("Citizen");
        let special = ont.interner_mut().intern_concept("Special");
        let has_boss = ont.interner_mut().intern_role("hasBoss");
        let has_ssn = ont.interner_mut().intern_role("hasSsn");
        let has_item = ont.interner_mut().intern_role("hasItem");
        let k1 = ont.interner_mut().intern_role("k1");
        let k2 = ont.interner_mut().intern_role("k2");
        let inv_key = ont.interner_mut().intern_role("invKey");
        let sub_k1 = ont.interner_mut().intern_role("subK1");

        // prp-fp: Functional(hasBoss)
        ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(has_boss)));
        // prp-ifp: InverseFunctional(hasSsn)
        ont.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(
            has_ssn,
        )));
        // cls-maxqc1: Reviewer ⊑ <=1 hasItem.Badge
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(reviewer),
            Concept::at_most(1, Role::Atomic(has_item), Concept::named(badge)),
        ));
        // cls-key (composite with sub-property): HasKey(Citizen, [k1, k2], [])
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(sub_k1)),
            Role::Atomic(k1),
        ));
        ont.add_axiom(Axiom::HasKey(
            Concept::named(citizen),
            vec![Role::Atomic(k1), Role::Atomic(k2)],
            vec![],
        ));
        // cls-key (inverse role): HasKey(Special, [invKey^-], [])
        ont.add_axiom(Axiom::HasKey(
            Concept::named(special),
            vec![Role::Inverse(inv_key)],
            vec![],
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(vip),
            Concept::named(person),
        ));

        let alice = ont.interner_mut().intern_individual("alice");
        let boss1 = ont.interner_mut().intern_individual("boss1");
        let boss2 = ont.interner_mut().intern_individual("boss2");
        let ssn1 = ont.interner_mut().intern_individual("ssn1");
        let p1 = ont.interner_mut().intern_individual("p1");
        let p2 = ont.interner_mut().intern_individual("p2");
        let rev = ont.interner_mut().intern_individual("rev");
        let b1 = ont.interner_mut().intern_individual("b1");
        let b2 = ont.interner_mut().intern_individual("b2");
        let t_other = ont.interner_mut().intern_individual("t_other");
        let c1 = ont.interner_mut().intern_individual("c1");
        let c2 = ont.interner_mut().intern_individual("c2");
        let c3 = ont.interner_mut().intern_individual("c3");
        let w1 = ont.interner_mut().intern_individual("w1");
        let w2 = ont.interner_mut().intern_individual("w2");
        let sp1 = ont.interner_mut().intern_individual("sp1");
        let sp2 = ont.interner_mut().intern_individual("sp2");
        let inv_w = ont.interner_mut().intern_individual("inv_w");
        let anon_w = ont.interner_mut().intern_anonymous_individual();
        let c_anon1 = ont.interner_mut().intern_individual("c_anon1");
        let c_anon2 = ont.interner_mut().intern_individual("c_anon2");

        // Functional merges boss1 = boss2; VIP(boss1) transfers to boss2.
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_boss),
            alice,
            boss1,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_boss),
            alice,
            boss2,
        ));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(vip), boss1));

        // InverseFunctional merges p1 = p2; Person(p2) transfers to p1.
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_ssn),
            p1,
            ssn1,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_ssn),
            p2,
            ssn1,
        ));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(person), p2));

        // <=1 hasItem.Badge merges b1 = b2 (both Badge), NOT t_other (Tag only).
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(reviewer), rev));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_item),
            rev,
            b1,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_item),
            rev,
            b2,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_item),
            rev,
            t_other,
        ));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(badge), b1));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(badge), b2));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(vip), b1));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(tag), t_other));

        // Composite HasKey: c1 and c2 share BOTH k1 (via subK1!) and k2 -> merge!
        // c3 only shares k1 -> MUST NOT merge!
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), c1));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), c2));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), c3));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(sub_k1),
            c1,
            w1,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(k1), c2, w1));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(k1), c3, w1));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(k2), c1, w2));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(k2), c2, w2));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(vip), c1));

        // Inverse-role HasKey: invKey(inv_w, sp1) and invKey(inv_w, sp2) -> sp1 = sp2!
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(special), sp1));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(special), sp2));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(inv_key),
            inv_w,
            sp1,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(inv_key),
            inv_w,
            sp2,
        ));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(vip), sp1));

        // Anonymous witness MUST NOT trigger HasKey until merged with a named individual.
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), c_anon1));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), c_anon2));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(k1),
            c_anon1,
            anon_w,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(k1),
            c_anon2,
            anon_w,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(k2),
            c_anon1,
            w2,
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(k2),
            c_anon2,
            w2,
        ));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(vip), c_anon1));

        assert!(rl::classify_supported(&ont));
        let mut prog = RlProgram::from_ontology(&ont).unwrap();
        prog.saturate();
        assert!(!prog.is_inconsistent());
        assert!(prog.are_same_individual(boss1, boss2));
        assert!(prog.are_same_individual(p1, p2));
        assert!(prog.are_same_individual(b1, b2));
        assert!(!prog.are_same_individual(b1, t_other));
        assert!(prog.are_same_individual(c1, c2));
        assert!(!prog.are_same_individual(c1, c3));
        assert!(prog.are_same_individual(sp1, sp2));
        assert!(
            !prog.are_same_individual(c_anon1, c_anon2),
            "exclusively anonymous witness must not trigger HasKey"
        );

        let h = prog.classify_now(ont.interner().concept_count());
        let r = prog.realize_now(&h, ont.interner().concept_count());
        assert_hierarchy_matches_oracle("pillar2.4-equality-rich", &ont, &h);
        assert_realization_matches_oracle("pillar2.4-equality-rich", &ont, &r);

        // Now merge `anon_w` with a named individual -> HasKey MUST fire!
        let named_z = ont.interner_mut().intern_individual("named_z");
        let same_ax = Axiom::SameIndividual(vec![anon_w, named_z]);
        ont.add_axiom(same_ax.clone());
        let mut prog2 = RlProgram::from_ontology(&ont).unwrap();
        prog2.saturate();
        assert!(
            prog2.are_same_individual(c_anon1, c_anon2),
            "merging anonymous witness with named individual must trigger HasKey"
        );
        let h2 = prog2.classify_now(ont.interner().concept_count());
        let r2 = prog2.realize_now(&h2, ont.interner().concept_count());
        assert_realization_matches_oracle("pillar2.4-anon-to-named-key", &ont, &r2);
    }

    // 2. Duplicate individual in DifferentIndividuals([a, a]) -> immediate clash!
    {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("A");
        let x = ont.interner_mut().intern_individual("x");
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));
        ont.add_axiom(Axiom::DifferentIndividuals(vec![x, x]));
        assert!(rl::classify_supported(&ont));
        let mut prog = RlProgram::from_ontology(&ont).unwrap();
        prog.saturate();
        assert!(prog.is_inconsistent());
        let h = prog.classify_now(ont.interner().concept_count());
        let r = prog.realize_now(&h, ont.interner().concept_count());
        assert_hierarchy_matches_oracle("pillar2.4-self-diff-clash", &ont, &h);
        assert_realization_matches_oracle("pillar2.4-self-diff-clash", &ont, &r);
    }

    // 3. Stage 3 ObjectHasValue TBox witness closure interacting with Functional,
    //    InverseFunctional, SameIndividual, and DifferentIndividuals!
    {
        let mut ont = Ontology::new();
        let c_unsat = ont.interner_mut().intern_concept("CUnsat");
        let d_sub = ont.interner_mut().intern_concept("DSub");
        let vip = ont.interner_mut().intern_concept("VIP");
        let eq_a = ont.interner_mut().intern_concept("EqA");
        let eq_b = ont.interner_mut().intern_concept("EqB");
        let r_fp = ont.interner_mut().intern_role("rFp");
        let r_ifp = ont.interner_mut().intern_role("rIfp");
        let r_hv = ont.interner_mut().intern_role("rHv");
        let n1 = ont.interner_mut().intern_individual("n1");
        let n2 = ont.interner_mut().intern_individual("n2");
        let bob = ont.interner_mut().intern_individual("bob");
        let k_a = ont.interner_mut().intern_individual("kA");
        let k_b = ont.interner_mut().intern_individual("kB");

        // CUnsat ⊑ ∃rFp.{n1} ⊓ ∃rFp.{n2}, Functional(rFp), n1 != n2 => CUnsat ⊑ ⊥!
        ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r_fp)));
        ont.add_axiom(Axiom::DifferentIndividuals(vec![n1, n2]));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(c_unsat),
            Concept::exists(Role::Atomic(r_fp), Concept::nominal(n1)),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(c_unsat),
            Concept::exists(Role::Atomic(r_fp), Concept::nominal(n2)),
        ));

        // DSub ⊑ ∃rIfp.{n1}, InverseFunctional(rIfp), rIfp(bob, n1), VIP(bob) => DSub ⊑ VIP!
        ont.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r_ifp)));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(d_sub),
            Concept::exists(Role::Atomic(r_ifp), Concept::nominal(n1)),
        ));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r_ifp),
            bob,
            n1,
        ));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(vip), bob));

        // EqA ≡ ∃rHv.{kA}, EqB ≡ ∃rHv.{kB}, SameIndividual(kA, kB) => EqA ≡ EqB!
        ont.add_axiom(Axiom::SameIndividual(vec![k_a, k_b]));
        ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(eq_a),
            Concept::exists(Role::Atomic(r_hv), Concept::nominal(k_a)),
        ]));
        ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(eq_b),
            Concept::exists(Role::Atomic(r_hv), Concept::nominal(k_b)),
        ]));

        assert!(rl::classify_supported(&ont));
        let mut prog = RlProgram::from_ontology(&ont).unwrap();
        prog.saturate();
        assert!(!prog.is_inconsistent());
        let h = prog.classify_now(ont.interner().concept_count());
        let r = prog.realize_now(&h, ont.interner().concept_count());
        assert!(h.unsatisfiable.contains(&c_unsat));
        assert_hierarchy_matches_oracle("pillar2.4-hv-equality-tbox", &ont, &h);
        assert_realization_matches_oracle("pillar2.4-hv-equality-tbox", &ont, &r);
    }

    // 4. Empty-key HasKey(SingletonClass, [], []) merges all named members.
    {
        let mut ont = Ontology::new();
        let sc = ont.interner_mut().intern_concept("SingletonClass");
        let tag = ont.interner_mut().intern_concept("Tag");
        let a = ont.interner_mut().intern_individual("a");
        let b = ont.interner_mut().intern_individual("b");
        let anon = ont.interner_mut().intern_anonymous_individual();
        ont.add_axiom(Axiom::HasKey(Concept::named(sc), vec![], vec![]));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(sc), a));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(sc), b));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(sc), anon));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(tag), a));
        assert!(rl::classify_supported(&ont));
        let mut prog = RlProgram::from_ontology(&ont).unwrap();
        prog.saturate();
        assert!(prog.are_same_individual(a, b));
        assert!(!prog.are_same_individual(a, anon));
        let h = prog.classify_now(ont.interner().concept_count());
        let r = prog.realize_now(&h, ont.interner().concept_count());
        assert_hierarchy_matches_oracle("pillar2.4-empty-haskey", &ont, &h);
        assert_realization_matches_oracle("pillar2.4-empty-haskey", &ont, &r);
    }
}

#[test]
fn randomized_stateful_equality_fbf_differential_parity_100_steps() {
    let mut base_tbox = Ontology::new();
    let person = base_tbox.interner_mut().intern_concept("Person");
    let worker = base_tbox.interner_mut().intern_concept("Worker");
    let manager = base_tbox.interner_mut().intern_concept("Manager");
    let badge = base_tbox.interner_mut().intern_concept("Badge");
    let citizen = base_tbox.interner_mut().intern_concept("Citizen");
    let alien = base_tbox.interner_mut().intern_concept("Alien");
    let vip = base_tbox.interner_mut().intern_concept("VIP");

    let reports_to = base_tbox.interner_mut().intern_role("reportsTo");
    let has_ssn = base_tbox.interner_mut().intern_role("hasSsn");
    let has_badge = base_tbox.interner_mut().intern_role("hasBadge");
    let k1 = base_tbox.interner_mut().intern_role("k1");
    let k2 = base_tbox.interner_mut().intern_role("k2");
    let enemy_of = base_tbox.interner_mut().intern_role("enemyOf");

    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(worker),
        Concept::named(person),
    ));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::named(worker),
    ));
    base_tbox.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(person),
        Concept::named(alien),
    ]));
    base_tbox.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(reports_to)));
    base_tbox.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(
        has_ssn,
    )));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(worker),
        Concept::at_most(1, Role::Atomic(has_badge), Concept::named(badge)),
    ));
    base_tbox.add_axiom(Axiom::HasKey(
        Concept::named(citizen),
        vec![Role::Atomic(k1), Role::Atomic(k2)],
        vec![],
    ));
    base_tbox.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Atomic(enemy_of)));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::forall(Role::Atomic(reports_to), Concept::named(vip)),
    ));
    base_tbox.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(reports_to),
        Concept::named(worker),
    ));

    let mut inds = Vec::new();
    for i in 0..8 {
        inds.push(base_tbox.interner_mut().intern_individual(&format!("n{i}")));
    }
    // Include 2 anonymous blank nodes to test anon/named HasKey & realization parity!
    inds.push(base_tbox.interner_mut().intern_anonymous_individual());
    inds.push(base_tbox.interner_mut().intern_anonymous_individual());

    let classes = [person, worker, manager, badge, citizen, alien, vip];
    let roles = [reports_to, has_ssn, has_badge, k1, k2, enemy_of];

    assert!(rl::realize_supported(&base_tbox));

    let mut session = ReasonerSession::from_ontology(base_tbox.clone()).unwrap();
    let _ = session.realize().unwrap();
    let mut live_abox: Vec<Axiom> = Vec::new();
    let mut seed: u64 = 0x5A17_E041_1724_9001;
    let mut next_rand = || -> usize {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize
    };

    for step in 0..100 {
        let mut adds = Vec::new();
        let mut removes = Vec::new();

        // Add 1-3 random assertions (class, role, SameIndividual, or DifferentIndividuals).
        let n_add = (next_rand() % 3) + 1;
        for _ in 0..n_add {
            let kind = next_rand() % 10;
            let ax = if kind < 4 {
                let c = classes[next_rand() % classes.len()];
                let a = inds[next_rand() % inds.len()];
                Axiom::ClassAssertion(Concept::named(c), a)
            } else if kind < 8 {
                let r = roles[next_rand() % roles.len()];
                let a = inds[next_rand() % inds.len()];
                let b = inds[next_rand() % inds.len()];
                Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b)
            } else if kind == 8 {
                let a = inds[next_rand() % inds.len()];
                let b = inds[next_rand() % inds.len()];
                if next_rand() % 3 == 0 {
                    let c = inds[next_rand() % inds.len()];
                    Axiom::SameIndividual(vec![a, b, c])
                } else {
                    Axiom::SameIndividual(vec![a, b])
                }
            } else {
                let a = inds[next_rand() % inds.len()];
                let b = inds[next_rand() % inds.len()];
                Axiom::DifferentIndividuals(vec![a, b])
            };
            adds.push(ax);
        }

        // Remove 0-2 existing assertions to test un-merging, clash recovery, and duplicates.
        if !live_abox.is_empty() && (next_rand() % 5) < 4 {
            let n_rem = ((next_rand() % 2) + 1).min(live_abox.len());
            for _ in 0..n_rem {
                let idx = next_rand() % live_abox.len();
                removes.push(live_abox[idx].clone());
            }
        }

        let delta = AboxDelta {
            adds: adds.clone(),
            removes: removes.clone(),
        };

        // Every 15th step, test pre-cancelled delta rollback before committing!
        if step % 15 == 7 {
            let before_real = session.realize().unwrap().assertions;
            let before_cons = session.check_consistency();
            let cancel = CancellationToken::new();
            cancel.cancel();
            assert!(
                matches!(
                    session.apply_abox_delta_with_cancel(&delta, &cancel),
                    Err(ReasonerError::Cancelled)
                ),
                "step {step}: cancelled equality delta must return Cancelled"
            );
            assert_eq!(
                session.realize().unwrap().assertions,
                before_real,
                "step {step}: cancelled equality delta must preserve realization"
            );
            assert_eq!(
                session.check_consistency(),
                before_cons,
                "step {step}: cancelled equality delta must preserve consistency"
            );
        }

        let _ = session.apply_abox_delta(&delta).unwrap();
        for ax in &removes {
            if let Some(pos) = live_abox.iter().position(|x| x == ax) {
                live_abox.swap_remove(pos);
            }
        }
        live_abox.extend(adds);

        let expected_ont = rebuild_from_multiset(&base_tbox, &live_abox);
        let actual_real = session.realize().unwrap();
        let actual_cls = session.classify().unwrap();
        let baseline_real = session.incremental_baseline().unwrap().clone();

        assert_eq!(
            baseline_real.assertions, actual_real.assertions,
            "step {step}: incremental_baseline diverged from session.realize()"
        );
        assert_realization_matches_oracle(
            &format!("eq-rand-step-{step}"),
            &expected_ont,
            &actual_real,
        );
        assert_hierarchy_matches_oracle(
            &format!("eq-rand-step-{step}"),
            &expected_ont,
            &actual_cls,
        );

        let twin = make_sroiq_oracle_twin(&expected_ont);
        let oracle_cons = ReasonerSession::from_ontology(twin)
            .unwrap()
            .check_consistency();
        assert_eq!(
            session.check_consistency(),
            oracle_cons,
            "step {step}: consistency mismatch vs SROIQ oracle"
        );
    }
}

#[test]
fn parallel_bsp_equality_byte_identical_across_thread_counts_1_2_4_8() {
    // 5,000-individual graph (> PARALLEL_WAVE_THRESHOLD = 4,096) exercising
    // Functional, InverseFunctional, <=1 R.D, HasKey, and SameIndividual in
    // parallel BSP saturation + incremental adds & deletes.
    let mut ont = Ontology::new();
    let entity = ont.interner_mut().intern_concept("Entity");
    let citizen = ont.interner_mut().intern_concept("Citizen");
    let verified = ont.interner_mut().intern_concept("Verified");
    let has_rep = ont.interner_mut().intern_role("hasRep");
    let has_id = ont.interner_mut().intern_role("hasId");
    let key_p = ont.interner_mut().intern_role("keyP");

    ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(has_rep)));
    ont.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(has_id)));
    ont.add_axiom(Axiom::HasKey(
        Concept::named(citizen),
        vec![Role::Atomic(key_p)],
        vec![],
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(citizen),
        Concept::named(entity),
    ));

    let mut add_delta = Vec::new();
    let mut del_delta = Vec::new();
    for i in 0..2500usize {
        let a = ont.interner_mut().intern_individual(&format!("a_{i}"));
        let b = ont.interner_mut().intern_individual(&format!("b_{i}"));
        let w = ont.interner_mut().intern_individual(&format!("w_{i}"));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), a));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), b));
        let edge_a = Axiom::ObjectPropertyAssertion(Role::Atomic(key_p), a, w);
        let edge_b = Axiom::ObjectPropertyAssertion(Role::Atomic(key_p), b, w);
        ont.add_axiom(edge_a);
        ont.add_axiom(edge_b.clone());
        if i % 3 == 0 {
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(verified), a));
        }
        if i < 20 {
            del_delta.push(edge_b);
            add_delta.push(Axiom::SameIndividual(vec![a, b]));
        }
    }

    let run = |threads: usize| {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        pool.install(|| {
            let mut prog = RlProgram::from_ontology(&ont).unwrap();
            prog.saturate();
            let c1 = prog.class_membership_btree();
            let r1 = prog.role_assertions_btree();
            let _ = prog.apply_delta(&[], &del_delta);
            let c2 = prog.class_membership_btree();
            let _ = prog.apply_delta(&add_delta, &[]);
            let c3 = prog.class_membership_btree();
            let h = prog.classify_now(ont.interner().concept_count());
            let real = prog.realize_now(&h, ont.interner().concept_count());
            (c1, r1, c2, c3, real.assertions, prog.is_inconsistent())
        })
    };

    let baseline = run(1);
    for threads in [2, 4, 8] {
        let got = run(threads);
        assert_eq!(
            got, baseline,
            "parallel BSP equality diverged between 1 thread and {threads} threads"
        );
    }
}

#[test]
fn component_local_same_as_split_and_redundant_retraction_match_oracle_and_scale() {
    // TBox with NO equality-generating rules so Fast Path C1 (redundant sameAs)
    // and Fast Path C2 (component-local sameAs split & merged retraction) fire.
    let mut base_tbox = Ontology::new();
    let person = base_tbox.interner_mut().intern_concept("Person");
    let manager = base_tbox.interner_mut().intern_concept("Manager");
    let flagged = base_tbox.interner_mut().intern_concept("Flagged");
    let certified = base_tbox.interner_mut().intern_concept("Certified");
    let peer = base_tbox.interner_mut().intern_concept("Peer");
    let reports_to = base_tbox.interner_mut().intern_role("reportsTo");
    let manages = base_tbox.interner_mut().intern_role("manages");
    let knows = base_tbox.interner_mut().intern_role("knows");

    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::named(person),
    ));
    base_tbox.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(reports_to),
        Concept::named(person),
    ));
    base_tbox.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(reports_to),
        Concept::named(manager),
    ));
    base_tbox.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(reports_to),
        Role::Atomic(manages),
    ));
    base_tbox.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(reports_to)));
    base_tbox.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(knows)));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::forall(Role::Atomic(manages), Concept::named(flagged)),
    ));
    base_tbox.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(reports_to), Concept::named(certified)),
        Concept::named(peer),
    ));

    // 1. Differential parity across 60 randomized steps of SameIndividual merges,
    //    redundant retractions, component splits, and merged-node class/role deletions.
    let mut ont = base_tbox.clone();
    let inds: Vec<IndividualName> = (0..10)
        .map(|i| ont.interner_mut().intern_individual(&format!("ind_{i}")))
        .collect();
    let classes = [person, manager, flagged, certified, peer];
    let roles = [reports_to, manages, knows];
    let mut live_abox: Vec<Axiom> = vec![
        Axiom::ClassAssertion(Concept::named(certified), inds[0]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), inds[2], inds[1]),
        Axiom::SameIndividual(vec![inds[0], inds[1]]),
        Axiom::SameIndividual(vec![inds[1], inds[3]]),
        Axiom::SameIndividual(vec![inds[0], inds[3]]), // redundant triangle edge!
    ];
    for ax in &live_abox {
        ont.add_axiom(ax.clone());
    }
    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();

    // Remove the redundant triangle edge first (Fast Path C1).
    let redundant_edge = Axiom::SameIndividual(vec![inds[0], inds[3]]);
    live_abox.retain(|a| a != &redundant_edge);
    let out_c1 = prog.apply_delta(&[], &[redundant_edge]);
    assert!(out_c1.net_added_class.is_empty());
    assert!(out_c1.net_removed_class.is_empty());
    assert!(out_c1.net_added_role.is_empty());
    assert!(out_c1.net_removed_role.is_empty());
    assert!(prog.are_same_individual(inds[0], inds[3]));

    // Split {0, 1, 3} into {0} and {1, 3} by removing SameIndividual(0, 1) (Fast Path C2).
    let split_edge = Axiom::SameIndividual(vec![inds[0], inds[1]]);
    live_abox.retain(|a| a != &split_edge);
    let prev_cls = prog.class_membership_btree();
    let prev_role = prog.role_assertions_btree();
    let out_c2 = prog.apply_delta(&[], &[split_edge]);
    assert!(!prog.are_same_individual(inds[0], inds[1]));
    assert!(prog.are_same_individual(inds[1], inds[3]));
    // ind_2 no longer reportsTo a Certified individual after split!
    assert!(!prog.has_class_membership(peer, inds[2]));

    let mut fresh = RlProgram::from_ontology(&rebuild_from_multiset(&ont_with_inds(&base_tbox, &inds), &live_abox)).unwrap();
    fresh.saturate();
    assert_eq!(prog.class_membership_btree(), fresh.class_membership_btree());
    assert_eq!(prog.role_assertions_btree(), fresh.role_assertions_btree());
    assert_eq!(prog.is_inconsistent(), fresh.is_inconsistent());

    // Verify exact net diff matches set difference between prev and fresh.
    let new_cls = fresh.class_membership_btree();
    let exp_rem_cls: BTreeSet<_> = prev_cls.difference(&new_cls).copied().collect();
    let act_rem_cls: BTreeSet<_> = out_c2.net_removed_class.iter().copied().collect();
    assert_eq!(act_rem_cls, exp_rem_cls);
    let new_role = fresh.role_assertions_btree();
    let exp_rem_role: BTreeSet<_> = prev_role
        .iter()
        .flat_map(|(&r, set)| {
            let new_role_ref = &new_role;
            set.iter()
                .filter(move |p| !new_role_ref.get(&r).is_some_and(|s| s.contains(p)))
                .map(move |&(a, b)| (r, a, b))
        })
        .collect();
    let act_rem_role: BTreeSet<_> = out_c2.net_removed_role.iter().copied().collect();
    assert_eq!(act_rem_role, exp_rem_role);

    // Randomized 60-step parity loop exercising merges, splits, and mixed deletions.
    let mut rng: u64 = 0x5A17_C0DE_BEEF_1234;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let tbox_with_inds = ont_with_inds(&base_tbox, &inds);
    for step in 0..60usize {
        let mut adds = Vec::new();
        let mut removes = Vec::new();
        let n_ops = (next_u64() % 3) as usize + 1;
        for _ in 0..n_ops {
            let pick = next_u64() % 10;
            if pick < 4 && !live_abox.is_empty() {
                let idx = (next_u64() as usize) % live_abox.len();
                let ax = live_abox.swap_remove(idx);
                removes.push(ax);
            } else if pick < 6 {
                let c = classes[(next_u64() as usize) % classes.len()];
                let a = inds[(next_u64() as usize) % inds.len()];
                let ax = Axiom::ClassAssertion(Concept::named(c), a);
                live_abox.push(ax.clone());
                adds.push(ax);
            } else if pick < 8 {
                let r = roles[(next_u64() as usize) % roles.len()];
                let a = inds[(next_u64() as usize) % inds.len()];
                let b = inds[(next_u64() as usize) % inds.len()];
                let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b);
                live_abox.push(ax.clone());
                adds.push(ax);
            } else {
                let a = inds[(next_u64() as usize) % inds.len()];
                let b = inds[(next_u64() as usize) % inds.len()];
                if a != b {
                    let ax = Axiom::SameIndividual(vec![a, b]);
                    live_abox.push(ax.clone());
                    adds.push(ax);
                }
            }
        }
        let before_cls = prog.class_membership_btree();
        let before_role = prog.role_assertions_btree();
        let outcome = prog.apply_delta(&adds, &removes);

        let mut oracle =
            RlProgram::from_ontology(&rebuild_from_multiset(&tbox_with_inds, &live_abox)).unwrap();
        oracle.saturate();
        let after_cls = oracle.class_membership_btree();
        let after_role = oracle.role_assertions_btree();

        assert_eq!(
            prog.class_membership_btree(),
            after_cls,
            "step {step}: class mismatch after local sameAs split/delta"
        );
        assert_eq!(
            prog.role_assertions_btree(),
            after_role,
            "step {step}: role mismatch after local sameAs split/delta"
        );
        assert_eq!(
            prog.is_inconsistent(),
            oracle.is_inconsistent(),
            "step {step}: inconsistency mismatch"
        );

        let exp_add_cls: BTreeSet<_> = after_cls.difference(&before_cls).copied().collect();
        let exp_rem_cls: BTreeSet<_> = before_cls.difference(&after_cls).copied().collect();
        assert_eq!(
            outcome.net_added_class.iter().copied().collect::<BTreeSet<_>>(),
            exp_add_cls,
            "step {step}: net_added_class mismatch"
        );
        assert_eq!(
            outcome.net_removed_class.iter().copied().collect::<BTreeSet<_>>(),
            exp_rem_cls,
            "step {step}: net_removed_class mismatch"
        );

        let exp_add_role: BTreeSet<_> = after_role
            .iter()
            .flat_map(|(&r, s)| {
                let before_ref = &before_role;
                s.iter()
                    .filter(move |p| !before_ref.get(&r).is_some_and(|b| b.contains(p)))
                    .map(move |&(a, b)| (r, a, b))
            })
            .collect();
        let exp_rem_role: BTreeSet<_> = before_role
            .iter()
            .flat_map(|(&r, s)| {
                let after_ref = &after_role;
                s.iter()
                    .filter(move |p| !after_ref.get(&r).is_some_and(|a| a.contains(p)))
                    .map(move |&(a, b)| (r, a, b))
            })
            .collect();
        assert_eq!(
            outcome.net_added_role.iter().copied().collect::<BTreeSet<_>>(),
            exp_add_role,
            "step {step}: net_added_role mismatch"
        );
        assert_eq!(
            outcome.net_removed_role.iter().copied().collect::<BTreeSet<_>>(),
            exp_rem_role,
            "step {step}: net_removed_role mismatch"
        );
    }

    // 2. Scale verification: local split on a 10,000-individual graph touches
    //    only the local equivalence component, not O(N) unrelated individuals.
    let mut big = base_tbox.clone();
    let mut big_inds = Vec::with_capacity(10_000);
    for i in 0..10_000usize {
        let ind = big.interner_mut().intern_individual(&format!("big_{i}"));
        big_inds.push(ind);
        big.add_axiom(Axiom::ClassAssertion(Concept::named(person), ind));
        if i > 0 && i % 5 == 0 {
            big.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(knows),
                big_inds[i - 1],
                ind,
            ));
        }
    }
    let same_pair = Axiom::SameIndividual(vec![big_inds[0], big_inds[1]]);
    big.add_axiom(Axiom::ClassAssertion(Concept::named(certified), big_inds[0]));
    big.add_axiom(same_pair.clone());
    let mut big_prog = RlProgram::from_ontology(&big).unwrap();
    big_prog.saturate();
    assert!(big_prog.has_class_membership(certified, big_inds[1]));

    let split_outcome = big_prog.apply_delta(&[], &[same_pair]);
    assert!(!big_prog.has_class_membership(certified, big_inds[1]));
    assert!(big_prog.has_class_membership(certified, big_inds[0]));
    // Only the local cluster (~2 facts) was over-deleted, NOT 10,000 facts!
    assert!(
        split_outcome.overdeleted_class <= 16,
        "expected component-local over-deletion, got {}",
        split_outcome.overdeleted_class
    );
}

fn ont_with_inds(base_tbox: &Ontology, inds: &[IndividualName]) -> Ontology {
    let mut o = base_tbox.clone();
    for (i, &ind) in inds.iter().enumerate() {
        let got = o.interner_mut().intern_individual(&format!("ind_{i}"));
        assert_eq!(got, ind);
    }
    o
}

#[test]
fn binary_snapshot_roundtrip_post_reload_fbf_and_corruption_rejection() {
    let mut ont = Ontology::new();
    let person = ont.interner_mut().intern_concept("http://ex.org/Person");
    let student = ont.interner_mut().intern_concept("http://ex.org/Student");
    let grad = ont.interner_mut().intern_concept("http://ex.org/GradStudent");
    let course = ont.interner_mut().intern_concept("http://ex.org/Course");
    let active = ont.interner_mut().intern_concept("http://ex.org/Active");
    let takes = ont.interner_mut().intern_role("http://ex.org/takes");
    let enrolled = ont.interner_mut().intern_role("http://ex.org/enrolledIn");
    let dp = ont.interner_mut().intern_data_property("http://ex.org/age");
    let _ = ont.interner_mut().intern_literal(
        sroiq_syntax::datatype::Literal::typed("42", sroiq_syntax::datatype::Datatype::Integer),
    );
    let _anon = ont.interner_mut().intern_anonymous_individual_with_label("b0");

    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(grad),
        Concept::named(student),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(student),
        Concept::named(person),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(takes)),
        Role::Atomic(enrolled),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::exists(Role::Atomic(enrolled), Concept::named(course)),
        Concept::named(active),
    ));

    let alice = ont.interner_mut().intern_individual("http://ex.org/alice");
    let alice_alias = ont
        .interner_mut()
        .intern_individual("http://ex.org/alice_alias");
    let bob = ont.interner_mut().intern_individual("http://ex.org/bob");
    let cs101 = ont.interner_mut().intern_individual("http://ex.org/cs101");

    ont.add_axiom(Axiom::ClassAssertion(Concept::named(grad), alice));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(course), cs101));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(takes),
        alice_alias,
        cs101,
    ));
    ont.add_axiom(Axiom::SameIndividual(vec![alice, alice_alias]));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(student), bob));

    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();
    let orig_classes = prog.class_membership_btree();
    let orig_roles = prog.role_assertions_btree();

    // Serialize to memory twice -> must be byte-identical (deterministic snapshot!).
    let mut bytes_a = Vec::new();
    let mut bytes_b = Vec::new();
    prog.save_snapshot(ont.interner(), &mut bytes_a).unwrap();
    prog.save_snapshot(ont.interner(), &mut bytes_b).unwrap();
    assert_eq!(bytes_a, bytes_b, "snapshot output must be byte-deterministic");

    // Round-trip load and verify exact vocabulary, materialized facts, and equivalence classes.
    let (mut restored, restored_interner) =
        RlProgram::load_snapshot(&mut std::io::Cursor::new(&bytes_a)).unwrap();
    assert_eq!(restored_interner.get_concept("http://ex.org/Active"), Some(active));
    assert_eq!(restored_interner.get_role("http://ex.org/enrolledIn"), Some(enrolled));
    assert_eq!(restored_interner.get_individual("http://ex.org/alice"), Some(alice));
    assert_eq!(restored_interner.get_data_property("http://ex.org/age"), Some(dp));
    assert_eq!(restored_interner.literal_count(), ont.interner().literal_count());
    assert_eq!(restored.class_membership_btree(), orig_classes);
    assert_eq!(restored.role_assertions_btree(), orig_roles);
    assert!(restored.are_same_individual(alice, alice_alias));
    assert!(restored.has_class_membership(active, alice));

    // Verify post-reload FBF incremental updates (both local split AND normal ADD/DEL) work identically!
    let split_ax = Axiom::SameIndividual(vec![alice, alice_alias]);
    let add_bob = Axiom::ObjectPropertyAssertion(Role::Atomic(takes), bob, cs101);
    let out_orig = prog.apply_delta(&[add_bob.clone()], &[split_ax.clone()]);
    let out_restored = restored.apply_delta(&[add_bob], &[split_ax]);
    assert_eq!(out_restored.net_added_class, out_orig.net_added_class);
    assert_eq!(out_restored.net_removed_class, out_orig.net_removed_class);
    assert_eq!(restored.class_membership_btree(), prog.class_membership_btree());
    assert_eq!(restored.role_assertions_btree(), prog.role_assertions_btree());
    assert!(restored.has_class_membership(active, bob));
    assert!(!restored.has_class_membership(active, alice));

    // Corruption rejection: bad magic, bad version, bit flip (checksum mismatch), and truncation.
    let mut bad_magic = bytes_a.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(
        RlProgram::load_snapshot(&mut std::io::Cursor::new(&bad_magic)),
        Err(rl::SnapshotError::InvalidMagic)
    ));

    let mut bad_version = bytes_a.clone();
    bad_version[8] = 99;
    assert!(matches!(
        RlProgram::load_snapshot(&mut std::io::Cursor::new(&bad_version)),
        Err(rl::SnapshotError::UnsupportedVersion(99))
    ));

    let mut flipped = bytes_a.clone();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x01;
    assert!(
        RlProgram::load_snapshot(&mut std::io::Cursor::new(&flipped)).is_err(),
        "bit-flipped snapshot must be rejected"
    );

    let truncated = &bytes_a[..bytes_a.len() - 4];
    assert!(
        RlProgram::load_snapshot(&mut std::io::Cursor::new(truncated)).is_err(),
        "truncated snapshot must be rejected"
    );
}

#[test]
fn horn_shif_parallel_hasse_classification_byte_identical_across_threads() {
    let mut ont = Ontology::new();
    let r = ont.interner_mut().intern_role("urn:shif:hasPart");
    let f = ont.interner_mut().intern_role("urn:shif:primaryOf");
    ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(f)));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(r)),
        Role::Atomic(f),
    ));

    let n = 700usize;
    let mut cs = Vec::with_capacity(n);
    for i in 0..n {
        cs.push(ont.interner_mut().intern_concept(&format!("urn:shif:C{i}")));
    }
    for i in 1..n {
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(cs[i]),
            Concept::named(cs[i / 2]),
        ));
        if i % 10 == 0 {
            // Equivalence class pair
            ont.add_axiom(Axiom::SubClassOf(
                Concept::named(cs[i - 1]),
                Concept::named(cs[i]),
            ));
            ont.add_axiom(Axiom::SubClassOf(
                Concept::named(cs[i]),
                Concept::named(cs[i - 1]),
            ));
        }
        if i % 7 == 0 && i + 1 < n {
            ont.add_axiom(Axiom::SubClassOf(
                Concept::named(cs[i]),
                Concept::exists(Role::Atomic(r), Concept::named(cs[i - 1])),
            ));
            ont.add_axiom(Axiom::SubClassOf(
                Concept::exists(Role::Atomic(f), Concept::named(cs[i / 2])),
                Concept::named(cs[0]),
            ));
        }
    }

    let run = |threads: usize| {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        pool.install(|| sroiq_tableau::shif::classify(&ont).unwrap())
    };
    let baseline = run(1);
    assert!(!baseline.direct_subsumptions.is_empty());
    assert!(!baseline.equivalence_classes.is_empty());
    for threads in [2, 4, 8] {
        let got = run(threads);
        assert_eq!(got.direct_subsumptions, baseline.direct_subsumptions);
        assert_eq!(got.equivalence_classes, baseline.equivalence_classes);
        assert_eq!(got.unsatisfiable, baseline.unsatisfiable);
    }
}

#[test]
fn horn_abox_realization_with_defined_classes_matches_sroiq_oracle() {
    let mut ont = Ontology::new();
    let dept = ont.interner_mut().intern_concept("urn:horn:Department");
    let emp = ont.interner_mut().intern_concept("urn:horn:Employee");
    let eng = ont.interner_mut().intern_concept("urn:horn:Engineer");
    let contrib = ont.interner_mut().intern_concept("urn:horn:ActiveContributor");
    let works_in = ont.interner_mut().intern_role("urn:horn:worksIn");
    let reports_to = ont.interner_mut().intern_role("urn:horn:reportsTo");

    ont.add_axiom(Axiom::SubClassOf(Concept::named(eng), Concept::named(emp)));
    ont.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(dept),
        Concept::named(emp),
    ]));
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(contrib),
        Concept::and([
            Concept::named(eng),
            Concept::exists(Role::Atomic(works_in), Concept::named(dept)),
        ]),
    ]));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
        Role::Atomic(works_in),
    ));

    let org = ont.interner_mut().intern_individual("urn:horn:org0");
    let mgr = ont.interner_mut().intern_individual("urn:horn:mgr0");
    let e1 = ont.interner_mut().intern_individual("urn:horn:e1");
    let e2 = ont.interner_mut().intern_individual("urn:horn:e2");
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(dept), org));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(emp), mgr));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(works_in), mgr, org));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(eng), e1));
    ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), e1, mgr));
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(eng), e2));

    let session = ReasonerSession::from_ontology(ont.clone()).unwrap();
    assert!(session.compiled().is_syntactically_horn());
    let actual = session.realize().unwrap();
    assert!(actual.assertions.contains(&(contrib, e1)));
    assert!(!actual.assertions.contains(&(contrib, e2)));
    assert_realization_matches_oracle("horn_defined_classes", &ont, &actual);
}

#[test]
fn o1_different_individuals_incremental_clash_and_scale() {
    // 10,000 unrelated DifferentIndividuals pairs + local merges/splits/self-clashes.
    let mut ont = Ontology::new();
    let c = ont.interner_mut().intern_concept("urn:diff:C");
    let mut pairs = Vec::with_capacity(10_000);
    for i in 0..10_000usize {
        let a = ont.interner_mut().intern_individual(&format!("urn:diff:a{i}"));
        let b = ont.interner_mut().intern_individual(&format!("urn:diff:b{i}"));
        ont.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        pairs.push((a, b));
    }
    let x = ont.interner_mut().intern_individual("urn:diff:x");
    let y = ont.interner_mut().intern_individual("urn:diff:y");
    let z = ont.interner_mut().intern_individual("urn:diff:z");
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(c), x));

    let mut prog = RlProgram::from_ontology(&ont).unwrap();
    prog.saturate();
    assert!(!prog.is_inconsistent());

    // 1. Merge pair 0 -> immediate O(1) clash detected!
    let same0 = Axiom::SameIndividual(vec![pairs[0].0, pairs[0].1]);
    let out1 = prog.apply_delta(&[same0.clone()], &[]);
    assert!(out1.now_inconsistent);
    assert!(prog.is_inconsistent());

    // 2. Snapshot while clashing, reload, and verify post-reload split resolves clash!
    let mut snap = Vec::new();
    prog.save_snapshot(ont.interner(), &mut snap).unwrap();
    let (mut restored, _) = RlProgram::load_snapshot(&mut std::io::Cursor::new(&snap)).unwrap();
    assert!(restored.is_inconsistent());

    let out2 = prog.apply_delta(&[], &[same0.clone()]);
    let out2_r = restored.apply_delta(&[], &[same0]);
    assert!(!out2.now_inconsistent);
    assert!(!out2_r.now_inconsistent);
    assert!(!prog.is_inconsistent());
    assert!(!restored.is_inconsistent());

    // 3. Add a 3-way DifferentIndividuals + overlapping pair + self-clash, then unwind cleanly.
    let same_xy = Axiom::SameIndividual(vec![x, y]);
    let same_yz = Axiom::SameIndividual(vec![y, z]);
    let diff_xyz = Axiom::DifferentIndividuals(vec![x, y, z]);
    let diff_xz = Axiom::DifferentIndividuals(vec![x, z]);
    let self_diff = Axiom::DifferentIndividuals(vec![x, x]);

    prog.apply_delta(&[same_xy.clone(), same_yz.clone()], &[]);
    assert!(!prog.is_inconsistent());

    // Adding diff_xyz creates 3 active clashes ({x,y}, {y,z}, {x,z}).
    prog.apply_delta(&[diff_xyz.clone(), diff_xz.clone()], &[]);
    assert!(prog.is_inconsistent());

    // Removing diff_xyz still leaves diff_xz clashing!
    prog.apply_delta(&[], &[diff_xyz]);
    assert!(prog.is_inconsistent());

    // Splitting {x,y,z} via removing same_xy resolves diff_xz (x != z now)!
    prog.apply_delta(&[], &[same_xy]);
    assert!(!prog.is_inconsistent());

    // Self-pair DifferentIndividuals([x, x]) causes immediate clash even without SameIndividual!
    prog.apply_delta(&[self_diff.clone()], &[]);
    assert!(prog.is_inconsistent());
    prog.apply_delta(&[], &[self_diff, diff_xz, same_yz]);
    assert!(!prog.is_inconsistent());

    // 4. Add & remove 200 DifferentIndividuals axioms in Fast Path A with 10k pairs live.
    for i in 0..200usize {
        let ax = Axiom::DifferentIndividuals(vec![pairs[i].0, pairs[i + 1].1]);
        let o_add = prog.apply_delta(&[ax.clone()], &[]);
        assert!(!o_add.now_inconsistent);
        let o_del = prog.apply_delta(&[], &[ax]);
        assert!(!o_del.now_inconsistent);
    }
}

#[test]
fn datalog_unified_snapshot_roundtrip_post_reload_delta_and_corruption() {
    use sroiq_syntax::datatype::{Datatype, Literal};
    use sroiq_tableau::datalog::{
        AggregateAtom, BodyLiteral, BuiltinOp, DatalogAggregate, DatalogDeltaInput, DatalogHead,
        DatalogRule, DatalogTerm, DatalogValue, SourceAtom, StratifiedProgram,
    };

    let mut ont = Ontology::new();
    let person = ont.interner_mut().intern_concept("http://ex.org/Person");
    let student = ont.interner_mut().intern_concept("http://ex.org/Student");
    let honors = ont.interner_mut().intern_concept("http://ex.org/Honors");
    let takes = ont.interner_mut().intern_role("http://ex.org/takes");
    let score = ont.interner_mut().intern_data_property("http://ex.org/score");
    let alice = ont.interner_mut().intern_individual("http://ex.org/alice");
    let bob = ont.interner_mut().intern_individual("http://ex.org/bob");
    let c1 = ont.interner_mut().intern_individual("http://ex.org/c1");
    let c2 = ont.interner_mut().intern_individual("http://ex.org/c2");

    ont.extend_axioms([
        Axiom::SubClassOf(Concept::named(student), Concept::named(person)),
        Axiom::ClassAssertion(Concept::named(student), alice),
        Axiom::ClassAssertion(Concept::named(student), bob),
        Axiom::ObjectPropertyAssertion(Role::Atomic(takes), alice, c1),
        Axiom::ObjectPropertyAssertion(Role::Atomic(takes), alice, c2),
        Axiom::ObjectPropertyAssertion(Role::Atomic(takes), bob, c1),
        Axiom::DataPropertyAssertion(score, alice, Literal::int_literal("95")),
        Axiom::DataPropertyAssertion(score, bob, Literal::int_literal("72")),
    ]);

    let mut prog = StratifiedProgram::from_ontology(&ont).unwrap();
    let overloaded = prog.intern_predicate("overloaded", 2).unwrap();
    let non_honors = prog.intern_predicate("non_honors", 1).unwrap();

    // SWRL rule (Stratum 0 RL head): Student(x) ∧ score(x, s) ∧ s >= 90 -> Honors(x)
    prog.add_rule(DatalogRule {
        name: Some("honors_rule".into()),
        head: DatalogHead::RlClass(honors, DatalogTerm::var(0)),
        body: vec![
            BodyLiteral::Pos(SourceAtom::RlClass(student, DatalogTerm::var(0))),
            BodyLiteral::Pos(SourceAtom::DataProp(
                score,
                DatalogTerm::var(0),
                DatalogTerm::var(1),
            )),
            BodyLiteral::Builtin(BuiltinOp::HasDatatype(
                DatalogTerm::var(1),
                Datatype::Integer,
            )),
            BodyLiteral::Builtin(BuiltinOp::Ge(DatalogTerm::var(1), DatalogTerm::int(90))),
        ],
    });

    // Stratified aggregate rule: Student(x) ∧ cnt = COUNT(c : takes(x, c)) ∧ cnt >= 2 -> overloaded(x, cnt)
    prog.add_rule(DatalogRule {
        name: Some("overload_agg".into()),
        head: DatalogHead::Rel(overloaded, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::RlClass(student, DatalogTerm::var(0))),
            BodyLiteral::Aggregate(AggregateAtom {
                op: DatalogAggregate::Count,
                source: SourceAtom::RlRole(
                    Role::Atomic(takes),
                    DatalogTerm::var(0),
                    DatalogTerm::var(1),
                ),
                group_by: vec![0],
                agg_var: Some(1),
                target: 2,
                emit_on_empty: true,
            }),
            BodyLiteral::Builtin(BuiltinOp::Ge(DatalogTerm::var(2), DatalogTerm::int(2))),
        ],
    });

    // Stratified NAF rule: Student(x) ∧ NOT Honors(x) -> non_honors(x)
    prog.add_rule(DatalogRule {
        name: Some("non_honors_naf".into()),
        head: DatalogHead::Rel(non_honors, vec![DatalogTerm::var(0)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::RlClass(student, DatalogTerm::var(0))),
            BodyLiteral::Not(SourceAtom::RlClass(honors, DatalogTerm::var(0))),
        ],
    });

    prog.evaluate().unwrap();
    assert!(prog.rl().has_class_membership(honors, alice));
    assert!(!prog.rl().has_class_membership(honors, bob));
    assert_eq!(prog.relation_tuples(overloaded).unwrap().len(), 1);
    assert_eq!(prog.relation_tuples(non_honors).unwrap().len(), 1);

    // Byte-deterministic serialization.
    let mut bytes_a = Vec::new();
    let mut bytes_b = Vec::new();
    prog.save_snapshot(&mut bytes_a).unwrap();
    prog.save_snapshot(&mut bytes_b).unwrap();
    assert_eq!(bytes_a, bytes_b, "SROIQDL1 snapshot must be byte-deterministic");

    // Round-trip reload + verify exact state.
    let mut restored =
        StratifiedProgram::load_snapshot(&mut std::io::Cursor::new(&bytes_a)).unwrap();
    assert_eq!(
        restored.rl().class_membership_btree(),
        prog.rl().class_membership_btree()
    );
    assert_eq!(
        restored.relation_tuples(overloaded),
        prog.relation_tuples(overloaded)
    );
    assert_eq!(
        restored.relation_tuples(non_honors),
        prog.relation_tuples(non_honors)
    );
    assert!(restored.plan().is_some());

    // Post-reload incremental delta parity: boost bob's score to 96 and add bob takes c2!
    let delta = DatalogDeltaInput {
        rl_adds: vec![Axiom::ObjectPropertyAssertion(
            Role::Atomic(takes),
            bob,
            c2,
        )],
        data_adds: vec![(score, bob, Literal::int_literal("96"))],
        ..DatalogDeltaInput::default()
    };
    let out_orig = prog.apply_delta(&delta).unwrap();
    let out_restored = restored.apply_delta(&delta).unwrap();
    assert_eq!(out_restored.added_tuples, out_orig.added_tuples);
    assert_eq!(out_restored.removed_tuples, out_orig.removed_tuples);
    assert!(restored.rl().has_class_membership(honors, bob));
    assert!(restored.relation_tuples(non_honors).unwrap().is_empty());
    assert_eq!(restored.relation_tuples(overloaded).unwrap().len(), 2);

    // Corruption rejection (magic, version, bit-flip, truncation).
    let mut bad_magic = bytes_a.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(
        StratifiedProgram::load_snapshot(&mut std::io::Cursor::new(&bad_magic)),
        Err(rl::SnapshotError::InvalidMagic)
    ));
    let mut bad_ver = bytes_a.clone();
    bad_ver[8] = 77;
    assert!(matches!(
        StratifiedProgram::load_snapshot(&mut std::io::Cursor::new(&bad_ver)),
        Err(rl::SnapshotError::UnsupportedVersion(77))
    ));
    let mut flipped = bytes_a.clone();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x40;
    assert!(StratifiedProgram::load_snapshot(&mut std::io::Cursor::new(&flipped)).is_err());
    assert!(
        StratifiedProgram::load_snapshot(&mut std::io::Cursor::new(&bytes_a[..bytes_a.len() - 3]))
            .is_err()
    );

    // Keep DatalogValue imported/checked cleanly via tuple lookup.
    assert!(restored.contains_tuple(
        overloaded,
        &smallvec::smallvec![DatalogValue::Individual(bob), DatalogValue::Int(2)]
    ));
}

#[test]
fn hybrid_unified_snapshot_roundtrip_post_reload_delta_and_corruption() {
    use sroiq_tableau::hybrid::HybridReasoner;

    let mut ont = Ontology::new();
    let device = ont.interner_mut().intern_concept("http://ex.org/Device");
    let sensor = ont.interner_mut().intern_concept("http://ex.org/Sensor");
    let patient = ont.interner_mut().intern_concept("http://ex.org/Patient");
    let low = ont.interner_mut().intern_concept("http://ex.org/Low");
    let high = ont.interner_mut().intern_concept("http://ex.org/High");
    let monitored = ont.interner_mut().intern_concept("http://ex.org/Monitored");
    let link = ont.interner_mut().intern_role("http://ex.org/link");

    ont.extend_axioms([
        Axiom::SubClassOf(Concept::named(sensor), Concept::named(device)),
        Axiom::SubClassOf(
            Concept::named(patient),
            Concept::or(vec![Concept::named(low), Concept::named(high)]),
        ),
        Axiom::SubClassOf(Concept::named(low), Concept::named(monitored)),
        Axiom::SubClassOf(Concept::named(high), Concept::named(monitored)),
    ]);

    let mut sensors = Vec::new();
    for i in 0..100usize {
        let s = ont
            .interner_mut()
            .intern_individual(&format!("http://ex.org/s{i}"));
        sensors.push(s);
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(sensor), s));
    }
    let p1 = ont.interner_mut().intern_individual("http://ex.org/p1");
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(patient), p1));

    let mut hybrid = HybridReasoner::from_ontology(ont).unwrap();
    assert_eq!(hybrid.stats().rl_pure_individuals, 100);
    assert_eq!(hybrid.stats().escalated_individuals, 1);

    // Byte-deterministic serialization.
    let mut bytes_a = Vec::new();
    let mut bytes_b = Vec::new();
    hybrid.save_snapshot(&mut bytes_a).unwrap();
    hybrid.save_snapshot(&mut bytes_b).unwrap();
    assert_eq!(bytes_a, bytes_b, "SROIQHB1 snapshot must be byte-deterministic");

    // Round-trip load + verify parity across stats, classify, realize, and queries.
    let mut restored =
        HybridReasoner::load_snapshot(&mut std::io::Cursor::new(&bytes_a)).unwrap();
    assert_eq!(restored.stats(), hybrid.stats());
    assert_eq!(restored.check_consistency(), hybrid.check_consistency());
    assert_eq!(
        restored.realize().unwrap().assertions,
        hybrid.realize().unwrap().assertions
    );
    assert!(restored.is_instance_of(p1, &Concept::named(monitored)).unwrap());
    assert!(restored.is_instance_of(sensors[0], &Concept::named(device)).unwrap());

    // Post-reload incremental RL-pure edit + incremental escalation edit (zero rebuild!).
    let rl_edit = Axiom::ObjectPropertyAssertion(Role::Atomic(link), sensors[0], sensors[1]);
    let esc_edit = Axiom::ClassAssertion(Concept::named(patient), sensors[50]);

    let o_rl_orig = hybrid.apply_abox_delta(&[rl_edit.clone()], &[]).unwrap();
    let o_rl_rest = restored.apply_abox_delta(&[rl_edit], &[]).unwrap();
    assert!(o_rl_rest.pure_rl_fast_path);
    assert_eq!(o_rl_rest, o_rl_orig);

    let o_esc_orig = hybrid.apply_abox_delta(&[esc_edit.clone()], &[]).unwrap();
    let o_esc_rest = restored.apply_abox_delta(&[esc_edit], &[]).unwrap();
    assert!(!o_esc_rest.pure_rl_fast_path);
    assert!(o_esc_rest.escalated_session_updated);
    assert!(!o_esc_rest.escalated_session_rebuilt);
    assert_eq!(o_esc_rest, o_esc_orig);
    assert_eq!(
        restored.realize().unwrap().assertions,
        hybrid.realize().unwrap().assertions
    );
    assert!(
        restored
            .is_instance_of(sensors[50], &Concept::named(monitored))
            .unwrap()
    );

    // Corruption rejection (magic, version, bit-flip, truncation).
    let mut bad_magic = bytes_a.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(
        HybridReasoner::load_snapshot(&mut std::io::Cursor::new(&bad_magic)),
        Err(rl::SnapshotError::InvalidMagic)
    ));
    let mut bad_ver = bytes_a.clone();
    bad_ver[8] = 42;
    assert!(matches!(
        HybridReasoner::load_snapshot(&mut std::io::Cursor::new(&bad_ver)),
        Err(rl::SnapshotError::UnsupportedVersion(42))
    ));
    let mut flipped = bytes_a.clone();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x80;
    assert!(HybridReasoner::load_snapshot(&mut std::io::Cursor::new(&flipped)).is_err());
    assert!(
        HybridReasoner::load_snapshot(&mut std::io::Cursor::new(&bytes_a[..bytes_a.len() - 4]))
            .is_err()
    );
}

#[test]
fn incremental_rl_tbox_delta_60_step_randomized_differential_parity_and_snapshot() {
    let mut base = Ontology::new();
    let interner = base.interner_mut();
    let cs: Vec<ConceptName> = (0..8)
        .map(|i| interner.intern_concept(&format!("C{i}")))
        .collect();
    let rs: Vec<sroiq_syntax::RoleName> = (0..5)
        .map(|i| interner.intern_role(&format!("r{i}")))
        .collect();
    let inds: Vec<IndividualName> = (0..7)
        .map(|i| interner.intern_individual(&format!("x{i}")))
        .collect();

    // Rich pool of OWL 2 RL TBox/RBox axioms covering all 16 rule families:
    // SubClassOf, EquivalentClasses/Intersection, compound And/Or/Exists LHS,
    // nested Forall RHS, 2-hop & 3-hop property chains, Transitive, Symmetric,
    // Inverse, Domain, Range, HasValue RHS/LHS, DisjointClasses, Asymmetric,
    // Irreflexive, DisjointObjectProperties, AtMost(0), Functional,
    // InverseFunctional, AtMost(1), HasKey.
    let tbox_pool: Vec<Axiom> = vec![
        Axiom::SubClassOf(Concept::named(cs[0]), Concept::named(cs[1])),
        Axiom::SubClassOf(Concept::named(cs[1]), Concept::named(cs[2])),
        Axiom::SubClassOf(
            Concept::and([Concept::named(cs[1]), Concept::named(cs[3])]),
            Concept::named(cs[4]),
        ),
        Axiom::EquivalentClasses(vec![
            Concept::named(cs[5]),
            Concept::and([Concept::named(cs[0]), Concept::named(cs[3])]),
        ]),
        Axiom::SubClassOf(
            Concept::or([Concept::named(cs[2]), Concept::named(cs[6])]),
            Concept::named(cs[7]),
        ),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(rs[0]), Concept::named(cs[1])),
            Concept::named(cs[6]),
        ),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(rs[1]), Concept::Top),
            Concept::named(cs[3]),
        ),
        Axiom::SubClassOf(
            Concept::named(cs[0]),
            Concept::forall(
                Role::Atomic(rs[0]),
                Concept::forall(Role::Atomic(rs[1]), Concept::named(cs[2])),
            ),
        ),
        Axiom::SubClassOf(
            Concept::named(cs[2]),
            Concept::exists(Role::Atomic(rs[2]), Concept::Nominal(inds[6])),
        ),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(rs[2]), Concept::Nominal(inds[6])),
            Concept::named(cs[4]),
        ),
        Axiom::ObjectPropertyDomain(Role::Atomic(rs[0]), Concept::named(cs[0])),
        Axiom::ObjectPropertyRange(Role::Atomic(rs[1]), Concept::named(cs[1])),
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(rs[0])),
            Role::Atomic(rs[1]),
        ),
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![
                Role::Atomic(rs[0]),
                Role::Atomic(rs[1]),
                Role::Atomic(rs[2]),
            ]),
            Role::Atomic(rs[3]),
        ),
        Axiom::TransitiveObjectProperty(Role::Atomic(rs[1])),
        Axiom::SymmetricObjectProperty(Role::Atomic(rs[2])),
        Axiom::InverseObjectProperties(Role::Atomic(rs[0]), Role::Atomic(rs[4])),
        Axiom::DisjointClasses(vec![Concept::named(cs[4]), Concept::named(cs[6])]),
        Axiom::IrreflexiveObjectProperty(Role::Atomic(rs[3])),
        Axiom::AsymmetricObjectProperty(Role::Atomic(rs[4])),
        Axiom::DisjointObjectProperties(vec![Role::Atomic(rs[2]), Role::Atomic(rs[3])]),
        Axiom::SubClassOf(
            Concept::named(cs[3]),
            Concept::at_most(0, Role::Atomic(rs[3]), Concept::named(cs[7])),
        ),
        Axiom::FunctionalObjectProperty(Role::Atomic(rs[2])),
        Axiom::InverseFunctionalObjectProperty(Role::Atomic(rs[4])),
        Axiom::SubClassOf(
            Concept::named(cs[0]),
            Concept::at_most(1, Role::Atomic(rs[1]), Concept::named(cs[2])),
        ),
        Axiom::HasKey(
            Concept::named(cs[1]),
            vec![Role::Atomic(rs[0])],
            Vec::new(),
        ),
    ];

    let abox_pool: Vec<Axiom> = vec![
        Axiom::ClassAssertion(Concept::named(cs[0]), inds[0]),
        Axiom::ClassAssertion(Concept::named(cs[3]), inds[0]),
        Axiom::ClassAssertion(Concept::named(cs[1]), inds[1]),
        Axiom::ClassAssertion(Concept::named(cs[2]), inds[2]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(rs[0]), inds[0], inds[1]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(rs[1]), inds[1], inds[2]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(rs[2]), inds[2], inds[3]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(rs[0]), inds[3], inds[4]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(rs[1]), inds[4], inds[5]),
        Axiom::SameIndividual(vec![inds[0], inds[5]]),
        Axiom::DifferentIndividuals(vec![inds[1], inds[4]]),
    ];

    let mut live_tbox: Vec<Axiom> = vec![
        tbox_pool[0].clone(),
        tbox_pool[10].clone(),
        tbox_pool[14].clone(),
    ];
    let mut live_abox: Vec<Axiom> = abox_pool[..6].to_vec();

    for ax in live_tbox.iter().chain(&live_abox) {
        base.add_axiom(ax.clone());
    }

    let mut prog = RlProgram::from_ontology(&base).unwrap();
    prog.saturate();

    // Deterministic xorshift64 PRNG.
    let mut rng = 0x5eed_cafe_1234_9876u64;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    for step in 0..60 {
        // Test snapshot round-trip mid-sequence and keep mutating post-reload!
        if step == 25 {
            let mut buf = Vec::new();
            prog.save_snapshot(base.interner(), &mut buf).unwrap();
            let (reloaded, _) =
                RlProgram::load_snapshot(&mut std::io::Cursor::new(&buf)).unwrap();
            prog = reloaded;
        }

        // Test cancellation rollback on step 15 before applying real delta.
        if step == 15 {
            let pre_c = prog.class_membership_btree();
            let pre_r = prog.role_assertions_btree();
            let pre_inc = prog.is_inconsistent();
            let tok = sroiq_tableau::cancel::CancellationToken::new();
            tok.cancel();
            let err = prog.apply_tbox_delta_with_cancel(
                &[tbox_pool[2].clone()],
                &live_tbox[..1],
                Some(&tok),
            );
            assert!(matches!(err, Err(sroiq_tableau::ReasonerError::Cancelled)));
            assert_eq!(prog.class_membership_btree(), pre_c);
            assert_eq!(prog.role_assertions_btree(), pre_r);
            assert_eq!(prog.is_inconsistent(), pre_inc);
        }

        let mode = next_u64() % 4;
        if mode == 3 {
            // Interleaved ABox delta
            let mut adds = Vec::new();
            let mut rems = Vec::new();
            let idx = (next_u64() as usize) % abox_pool.len();
            if next_u64() % 2 == 0 {
                adds.push(abox_pool[idx].clone());
                live_abox.push(abox_pool[idx].clone());
            } else if !live_abox.is_empty() {
                let ridx = (next_u64() as usize) % live_abox.len();
                rems.push(live_abox.remove(ridx));
            }
            let _ = prog.apply_delta(&adds, &rems);
        } else {
            // TBox/RBox delta: 0 = pure add, 1 = pure remove, 2 = mixed add+remove
            let mut adds = Vec::new();
            let mut rems = Vec::new();
            if mode == 0 || mode == 2 {
                let n = 1 + (next_u64() as usize) % 2;
                for _ in 0..n {
                    let ax = tbox_pool[(next_u64() as usize) % tbox_pool.len()].clone();
                    adds.push(ax.clone());
                    live_tbox.push(ax);
                }
            }
            if (mode == 1 || mode == 2) && !live_tbox.is_empty() {
                let n = (1 + (next_u64() as usize) % 2).min(live_tbox.len());
                for _ in 0..n {
                    let ridx = (next_u64() as usize) % live_tbox.len();
                    rems.push(live_tbox.remove(ridx));
                }
            }
            let before_c = prog.class_membership_btree();
            let before_r = prog.role_assertions_btree();
            let out = prog.apply_tbox_delta(&adds, &rems).unwrap();

            // Verify exact net_added / net_removed diffs match before/after BTree diffs.
            let after_c = prog.class_membership_btree();
            let after_r = prog.role_assertions_btree();
            let exp_add_c: BTreeSet<_> = after_c.difference(&before_c).copied().collect();
            let exp_rem_c: BTreeSet<_> = before_c.difference(&after_c).copied().collect();
            let got_add_c: BTreeSet<_> = out.net_added_class.iter().copied().collect();
            let got_rem_c: BTreeSet<_> = out.net_removed_class.iter().copied().collect();
            assert_eq!(got_add_c, exp_add_c, "step {step} net_added_class mismatch");
            assert_eq!(got_rem_c, exp_rem_c, "step {step} net_removed_class mismatch");

            let mut exp_add_r = BTreeSet::new();
            let mut exp_rem_r = BTreeSet::new();
            for (r, pairs) in &after_r {
                let old_p = before_r.get(r);
                for &(a, b) in pairs {
                    if !old_p.is_some_and(|s| s.contains(&(a, b))) {
                        exp_add_r.insert((*r, a, b));
                    }
                }
            }
            for (r, pairs) in &before_r {
                let new_p = after_r.get(r);
                for &(a, b) in pairs {
                    if !new_p.is_some_and(|s| s.contains(&(a, b))) {
                        exp_rem_r.insert((*r, a, b));
                    }
                }
            }
            let got_add_r: BTreeSet<_> = out.net_added_role.iter().copied().collect();
            let got_rem_r: BTreeSet<_> = out.net_removed_role.iter().copied().collect();
            assert_eq!(got_add_r, exp_add_r, "step {step} net_added_role mismatch");
            assert_eq!(got_rem_r, exp_rem_r, "step {step} net_removed_role mismatch");
        }

        // Build fresh oracle RlProgram from scratch and assert 100% parity.
        let mut oracle_ont = Ontology::with_interner(base.interner().clone());
        for ax in live_tbox.iter().chain(&live_abox) {
            oracle_ont.add_axiom(ax.clone());
        }
        let mut oracle = RlProgram::from_ontology(&oracle_ont).unwrap();
        oracle.saturate();

        assert_eq!(
            prog.is_inconsistent(),
            oracle.is_inconsistent(),
            "step {step} inconsistent mismatch"
        );
        assert_eq!(
            prog.class_membership_btree(),
            oracle.class_membership_btree(),
            "step {step} class_membership mismatch"
        );
        assert_eq!(
            prog.role_assertions_btree(),
            oracle.role_assertions_btree(),
            "step {step} role_assertions mismatch"
        );
        for &a in &inds {
            for &b in &inds {
                assert_eq!(
                    prog.are_same_individual(a, b),
                    oracle.are_same_individual(a, b),
                    "step {step} sameAs({a:?}, {b:?}) mismatch"
                );
            }
        }
        if !oracle.is_inconsistent() {
            let c_cnt = base.interner().concept_count();
            let i_cnt = base.interner().individual_count();
            let h_prog = prog.classify_now(c_cnt);
            let h_oracle = oracle.classify_now(c_cnt);
            assert_eq!(
                h_prog.direct_subsumptions, h_oracle.direct_subsumptions,
                "step {step} classify direct_subsumptions mismatch"
            );
            assert_eq!(
                h_prog.equivalence_classes, h_oracle.equivalence_classes,
                "step {step} classify equivalence_classes mismatch"
            );
            assert_eq!(
                h_prog.unsatisfiable, h_oracle.unsatisfiable,
                "step {step} classify unsatisfiable mismatch"
            );
            let r_prog = prog.realize_now(&h_prog, i_cnt);
            let r_oracle = oracle.realize_now(&h_oracle, i_cnt);
            assert_eq!(
                r_prog.assertions, r_oracle.assertions,
                "step {step} realize mismatch"
            );
        }
    }
}

#[test]
fn hybrid_and_stratified_incremental_tbox_and_rule_delta_parity() {
    use sroiq_tableau::datalog::{
        BodyLiteral, DatalogHead, DatalogRule, DatalogTerm, DatalogValue, SourceAtom,
        StratifiedProgram, Tuple,
    };
    use sroiq_tableau::hybrid::HybridReasoner;
    use sroiq_tableau::services::OntologyDelta;

    // 1. HybridReasoner::apply_tbox_delta + apply_ontology_delta parity.
    let mut ont = Ontology::new();
    let interner = ont.interner_mut();
    let sensor = interner.intern_concept("Sensor");
    let device = interner.intern_concept("Device");
    let asset = interner.intern_concept("Asset");
    let critical = interner.intern_concept("Critical");
    let backup = interner.intern_concept("Backup");
    let alert_a = interner.intern_concept("AlertA");
    let alert_b = interner.intern_concept("AlertB");
    let has_backup = interner.intern_role("hasBackup");
    let s1 = interner.intern_individual("s1");
    let s2 = interner.intern_individual("s2");

    let ax_s_d = Axiom::SubClassOf(Concept::named(sensor), Concept::named(device));
    let ax_d_a = Axiom::SubClassOf(Concept::named(device), Concept::named(asset));
    let ax_dl_exist = Axiom::SubClassOf(
        Concept::named(critical),
        Concept::exists(Role::Atomic(has_backup), Concept::named(backup)),
    );
    let ax_dl_disj = Axiom::SubClassOf(
        Concept::named(critical),
        Concept::or([Concept::named(alert_a), Concept::named(alert_b)]),
    );
    let ax_s1 = Axiom::ClassAssertion(Concept::named(sensor), s1);
    let ax_s2 = Axiom::ClassAssertion(Concept::named(critical), s2);

    ont.add_axiom(ax_s_d.clone());
    ont.add_axiom(ax_dl_exist.clone());
    ont.add_axiom(ax_s1.clone());
    ont.add_axiom(ax_s2.clone());

    let mut hybrid = HybridReasoner::from_ontology(ont.clone()).unwrap();
    assert!(hybrid.is_rl_pure_individual(s1));
    assert!(!hybrid.is_rl_pure_individual(s2));

    // Add RL TBox axiom `Device ⊑ Asset` incrementally -> s1 becomes Asset, no session rebuild!
    let out1 = hybrid
        .apply_tbox_delta(std::slice::from_ref(&ax_d_a), &[])
        .unwrap();
    assert!(!out1.escalated_session_rebuilt);
    assert!(hybrid.is_instance_of(s1, &Concept::named(asset)).unwrap());
    assert!(hybrid.is_rl_pure_individual(s1));

    // Add DL TBox disjunction `Critical ⊑ AlertA ⊔ AlertB` and remove `Device ⊑ Asset`.
    let out2 = hybrid
        .apply_tbox_delta(
            std::slice::from_ref(&ax_dl_disj),
            std::slice::from_ref(&ax_d_a),
        )
        .unwrap();
    assert!(!out2.escalated_session_rebuilt);
    assert!(!hybrid.is_instance_of(s1, &Concept::named(asset)).unwrap());
    assert!(
        hybrid
            .is_instance_of(
                s2,
                &Concept::or([Concept::named(alert_a), Concept::named(alert_b)])
            )
            .unwrap()
    );

    // Mixed `apply_ontology_delta` re-adding `Device ⊑ Asset` and `Critical(s1)` (dynamic escalation).
    let out3 = hybrid
        .apply_ontology_delta(
            &OntologyDelta::new()
                .with_add(ax_d_a.clone())
                .with_add(Axiom::ClassAssertion(Concept::named(critical), s1)),
        )
        .unwrap();
    assert!(!out3.escalated_session_rebuilt);
    assert!(!hybrid.is_rl_pure_individual(s1));
    assert!(hybrid.is_instance_of(s1, &Concept::named(asset)).unwrap());
    assert!(
        hybrid
            .is_instance_of(
                s1,
                &Concept::or([Concept::named(alert_a), Concept::named(alert_b)])
            )
            .unwrap()
    );

    // Remove all DL TBox axioms -> drops escalated session cleanly back to pure RL!
    let out4 = hybrid
        .apply_tbox_delta(&[], &[ax_dl_exist.clone(), ax_dl_disj.clone()])
        .unwrap();
    assert!(out4.pure_rl_fast_path);
    assert!(hybrid.is_rl_pure_individual(s1));
    assert!(hybrid.is_rl_pure_individual(s2));

    // 2. StratifiedProgram::apply_rule_delta & apply_rl_tbox_delta with stratum skipping + rollback.
    let mut rl_ont = Ontology::with_interner(ont.interner().clone());
    rl_ont.add_axiom(ax_s_d.clone());
    rl_ont.add_axiom(ax_s1.clone());
    let mut sp = StratifiedProgram::from_ontology(&rl_ont).unwrap();
    let p_base = sp.intern_predicate("base_flag", 1).unwrap();
    let p_derived = sp.intern_predicate("derived_flag", 1).unwrap();
    let p_blocker = sp.intern_predicate("blocker", 1).unwrap();
    let p_unrelated = sp.intern_predicate("unrelated", 1).unwrap();
    let s1_tup: Tuple = smallvec::smallvec![DatalogValue::Individual(s1)];
    sp.add_fact(p_unrelated, s1_tup.clone()).unwrap();

    let r_base = DatalogRule {
        name: Some("r_base".into()),
        head: DatalogHead::Rel(p_base, vec![DatalogTerm::Var(0)]),
        body: vec![BodyLiteral::Pos(SourceAtom::RlClass(
            device,
            DatalogTerm::Var(0),
        ))],
    };
    let r_derived = DatalogRule {
        name: Some("r_derived".into()),
        head: DatalogHead::Rel(p_derived, vec![DatalogTerm::Var(0)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::Rel(p_base, vec![DatalogTerm::Var(0)])),
            BodyLiteral::Not(SourceAtom::Rel(p_blocker, vec![DatalogTerm::Var(0)])),
        ],
    };
    // Add an unrelated Stratum 1 predicate so removing `Sensor ⊑ Device` skips it!
    let p_high_unrel = sp.intern_predicate("high_unrel", 1).unwrap();
    let r_high_unrel = DatalogRule {
        name: Some("r_high_unrel".into()),
        head: DatalogHead::Rel(p_high_unrel, vec![DatalogTerm::Var(0)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::Rel(p_unrelated, vec![DatalogTerm::Var(0)])),
            BodyLiteral::Not(SourceAtom::Rel(p_blocker, vec![DatalogTerm::Var(0)])),
        ],
    };
    sp.add_rule(r_base.clone());
    sp.add_rule(r_high_unrel);
    sp.evaluate().unwrap();
    assert!(sp.contains_tuple(p_base, &s1_tup));
    assert!(!sp.contains_tuple(p_derived, &s1_tup));

    // Add `r_derived` in Stratum 1: Stratum 0 (`p_base`, `p_unrelated`, `p_blocker`) is skipped!
    let rd1 = sp
        .apply_rule_delta(std::slice::from_ref(&r_derived), &[])
        .unwrap();
    assert!(sp.contains_tuple(p_derived, &s1_tup));
    assert!(rd1.strata_skipped > 0);
    assert_eq!(rd1.added_tuples.get(&p_derived).map(BTreeSet::len), Some(1));

    // Attempt unstratifiable negative self-loop -> must error & roll back atomically!
    let bad_rule = DatalogRule {
        name: Some("bad_neg".into()),
        head: DatalogHead::Rel(p_derived, vec![DatalogTerm::Var(0)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::Rel(p_base, vec![DatalogTerm::Var(0)])),
            BodyLiteral::Not(SourceAtom::Rel(p_derived, vec![DatalogTerm::Var(0)])),
        ],
    };
    assert!(sp.apply_rule_delta(&[bad_rule], &[]).is_err());
    assert!(sp.contains_tuple(p_derived, &s1_tup));

    // Remove `Sensor ⊑ Device` via `apply_rl_tbox_delta` -> cascades retraction cleanly!
    let _td1 = sp
        .apply_rl_tbox_delta(&[], std::slice::from_ref(&ax_s_d))
        .unwrap();
    assert!(!sp.rl().has_class_membership(device, s1));
    assert!(!sp.contains_tuple(p_base, &s1_tup));
    assert!(!sp.contains_tuple(p_derived, &s1_tup));
    assert!(sp.contains_tuple(p_unrelated, &s1_tup));
    assert!(sp.contains_tuple(p_high_unrel, &s1_tup));

    // 3. ReasonerSession::apply_ontology_delta preserves incremental `rl_program`.
    let mut sess = ReasonerSession::from_ontology(rl_ont).unwrap();
    assert!(sess.is_instance_of(s1, &Concept::named(device)).unwrap());
    let _ = sess
        .apply_ontology_delta(&OntologyDelta::new().with_add(ax_d_a.clone()))
        .unwrap();
    assert!(sess.is_instance_of(s1, &Concept::named(asset)).unwrap());
    let _ = sess
        .apply_ontology_delta(&OntologyDelta::new().with_remove(ax_s_d))
        .unwrap();
    assert!(!sess.is_instance_of(s1, &Concept::named(device)).unwrap());
    assert!(!sess.is_instance_of(s1, &Concept::named(asset)).unwrap());
}

/// Pillar 5C-1: 150-step randomized stateful differential parity + 10k-node
/// locality test for equality-rule-aware component-local `owl:sameAs` splits
/// with ALL four equality-generating rule families simultaneously active:
/// `FunctionalObjectProperty`, `InverseFunctionalObjectProperty`,
/// `ObjectMaxCardinality(1, r, C)`, and `HasKey`.
#[test]
fn rule_aware_local_equality_split_150_step_differential_and_scale() {
    let mut base = Ontology::new();
    let c_ent = base.interner_mut().intern_concept("urn:t5eq:Entity");
    let c_keyed = base.interner_mut().intern_concept("urn:t5eq:Keyed");
    let c_max_subj = base.interner_mut().intern_concept("urn:t5eq:UniqueOwner");
    let c_filler = base.interner_mut().intern_concept("urn:t5eq:Badge");
    let c_vip = base.interner_mut().intern_concept("urn:t5eq:Vip");
    let c_cert = base.interner_mut().intern_concept("urn:t5eq:Certified");

    let r_func = base.interner_mut().intern_role("urn:t5eq:hasManager");
    let r_ifp = base.interner_mut().intern_role("urn:t5eq:ownsPassport");
    let r_max = base.interner_mut().intern_role("urn:t5eq:holdsBadge");
    let r_key = base.interner_mut().intern_role("urn:t5eq:hasKeyObj");
    let r_sub = base.interner_mut().intern_role("urn:t5eq:directManager");

    base.extend_axioms([
        Axiom::FunctionalObjectProperty(Role::Atomic(r_func)),
        Axiom::InverseFunctionalObjectProperty(Role::Atomic(r_ifp)),
        Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r_sub)),
            Role::Atomic(r_func),
        ),
        Axiom::SubClassOf(
            Concept::named(c_max_subj),
            Concept::at_most(1, Role::Atomic(r_max), Concept::named(c_filler)),
        ),
        Axiom::HasKey(
            Concept::named(c_keyed),
            vec![Role::Atomic(r_key)],
            vec![],
        ),
        Axiom::SubClassOf(Concept::named(c_vip), Concept::named(c_ent)),
        Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r_func), Concept::named(c_vip)),
            Concept::named(c_cert),
        ),
        Axiom::ObjectPropertyDomain(Role::Atomic(r_ifp), Concept::named(c_ent)),
    ]);

    let n_inds = 14usize;
    let mut inds = Vec::with_capacity(n_inds);
    for i in 0..n_inds {
        inds.push(
            base.interner_mut()
                .intern_individual(&format!("urn:t5eq:i{i}")),
        );
    }

    let concepts = [c_ent, c_keyed, c_max_subj, c_filler, c_vip, c_cert];
    let roles = [r_func, r_ifp, r_max, r_key, r_sub];

    let mut prog = RlProgram::from_ontology(&base).unwrap();
    prog.saturate();
    let mut live_axioms: Vec<Axiom> = Vec::new();

    // Deterministic xorshift64 PRNG
    let mut rng: u64 = 0x5EED_5C01_CAFE_BABEu64;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    for step in 0..150 {
        let mut adds = Vec::new();
        let mut removes = Vec::new();
        let n_add = (next_u64() % 3) as usize;
        let n_rem = if live_axioms.is_empty() {
            0
        } else {
            (next_u64() % 3) as usize
        };

        for _ in 0..n_add {
            let kind = next_u64() % 5;
            let ax = match kind {
                0 => {
                    let c = concepts[(next_u64() as usize) % concepts.len()];
                    let a = inds[(next_u64() as usize) % n_inds];
                    Axiom::ClassAssertion(Concept::named(c), a)
                }
                1 | 2 => {
                    let r = roles[(next_u64() as usize) % roles.len()];
                    let a = inds[(next_u64() as usize) % n_inds];
                    let b = inds[(next_u64() as usize) % n_inds];
                    Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b)
                }
                3 => {
                    let a = inds[(next_u64() as usize) % n_inds];
                    let b = inds[(next_u64() as usize) % n_inds];
                    if a != b {
                        Axiom::SameIndividual(vec![a, b])
                    } else {
                        Axiom::ClassAssertion(Concept::named(c_keyed), a)
                    }
                }
                _ => {
                    let a = inds[(next_u64() as usize) % n_inds];
                    let b = inds[(next_u64() as usize) % n_inds];
                    if a != b {
                        Axiom::DifferentIndividuals(vec![a, b])
                    } else {
                        Axiom::ClassAssertion(Concept::named(c_max_subj), a)
                    }
                }
            };
            adds.push(ax);
        }

        for _ in 0..n_rem {
            if !live_axioms.is_empty() {
                let idx = (next_u64() as usize) % live_axioms.len();
                removes.push(live_axioms.swap_remove(idx));
            }
        }
        live_axioms.extend(adds.iter().cloned());

        let pre_cls = prog.class_membership_btree();
        let pre_roles = prog.role_assertions_btree();

        // Test cancellation rollback atomicity every 25th step!
        if step % 25 == 12 {
            let cancel = sroiq_tableau::CancellationToken::new();
            cancel.cancel();
            let err = prog.apply_delta_with_cancel(&adds, &removes, Some(&cancel));
            assert!(err.is_err(), "step {step}: pre-tripped token must cancel");
            assert_eq!(prog.class_membership_btree(), pre_cls);
            assert_eq!(prog.role_assertions_btree(), pre_roles);
        }

        let outcome = prog.apply_delta(&adds, &removes);

        // Fresh cold oracle
        let mut oracle_ont = base.clone();
        oracle_ont.extend_axioms(live_axioms.iter().cloned());
        let mut oracle = RlProgram::from_ontology(&oracle_ont).unwrap();
        oracle.saturate();

        let post_cls = prog.class_membership_btree();
        let post_roles = prog.role_assertions_btree();
        assert_eq!(
            prog.is_inconsistent(),
            oracle.is_inconsistent(),
            "step {step}: inconsistency mismatch"
        );
        assert_eq!(
            post_cls,
            oracle.class_membership_btree(),
            "step {step}: class closure mismatch"
        );
        assert_eq!(
            post_roles,
            oracle.role_assertions_btree(),
            "step {step}: role closure mismatch"
        );

        // Verify exact public diff projection (`net_added_*` / `net_removed_*`)!
        let expected_add_cls: BTreeSet<_> = post_cls.difference(&pre_cls).copied().collect();
        let expected_rem_cls: BTreeSet<_> = pre_cls.difference(&post_cls).copied().collect();
        let actual_add_cls: BTreeSet<_> = outcome.net_added_class.into_iter().collect();
        let actual_rem_cls: BTreeSet<_> = outcome.net_removed_class.into_iter().collect();
        assert_eq!(actual_add_cls, expected_add_cls, "step {step}: net_added_class mismatch");
        assert_eq!(actual_rem_cls, expected_rem_cls, "step {step}: net_removed_class mismatch");

        let mut expected_add_role = BTreeSet::new();
        for (&r, pairs) in &post_roles {
            let pre_p = pre_roles.get(&r);
            for &(u, v) in pairs {
                if !pre_p.is_some_and(|s| s.contains(&(u, v))) {
                    expected_add_role.insert((r, u, v));
                }
            }
        }
        let mut expected_rem_role = BTreeSet::new();
        for (&r, pairs) in &pre_roles {
            let post_p = post_roles.get(&r);
            for &(u, v) in pairs {
                if !post_p.is_some_and(|s| s.contains(&(u, v))) {
                    expected_rem_role.insert((r, u, v));
                }
            }
        }
        let actual_add_role: BTreeSet<_> = outcome.net_added_role.into_iter().collect();
        let actual_rem_role: BTreeSet<_> = outcome.net_removed_role.into_iter().collect();
        assert_eq!(actual_add_role, expected_add_role, "step {step}: net_added_role mismatch");
        assert_eq!(actual_rem_role, expected_rem_role, "step {step}: net_removed_role mismatch");
    }

    // Large-graph locality proof: 10,000 individuals with active Functional + HasKey
    // rules; retracting ONE functional edge splits ONLY the 3-node cluster, NOT 10,000 nodes!
    let mut big = Ontology::new();
    let b_keyed = big.interner_mut().intern_concept("urn:big:Keyed");
    let b_vip = big.interner_mut().intern_concept("urn:big:Vip");
    let b_func = big.interner_mut().intern_role("urn:big:hasOwner");
    let b_key = big.interner_mut().intern_role("urn:big:keyId");
    big.extend_axioms([
        Axiom::FunctionalObjectProperty(Role::Atomic(b_func)),
        Axiom::HasKey(Concept::named(b_keyed), vec![Role::Atomic(b_key)], vec![]),
    ]);
    let mut big_inds = Vec::with_capacity(10_000);
    for i in 0..10_000 {
        let ind = big.interner_mut().intern_individual(&format!("urn:big:n{i}"));
        big_inds.push(ind);
        big.add_axiom(Axiom::ClassAssertion(Concept::named(b_keyed), ind));
    }
    // Create one 3-node functional merge cluster `{n1, n2, n3}` under `n0`:
    // `hasOwner(n0, n1)`, `hasOwner(n0, n2)`, `hasOwner(n0, n3)` + `Vip(n1)`.
    let e01 = Axiom::ObjectPropertyAssertion(Role::Atomic(b_func), big_inds[0], big_inds[1]);
    let e02 = Axiom::ObjectPropertyAssertion(Role::Atomic(b_func), big_inds[0], big_inds[2]);
    let e03 = Axiom::ObjectPropertyAssertion(Role::Atomic(b_func), big_inds[0], big_inds[3]);
    big.extend_axioms([
        e01,
        e02,
        e03.clone(),
        Axiom::ClassAssertion(Concept::named(b_vip), big_inds[1]),
    ]);
    let mut big_prog = RlProgram::from_ontology(&big).unwrap();
    big_prog.saturate();
    assert!(big_prog.are_same_individual(big_inds[1], big_inds[2]));
    assert!(big_prog.are_same_individual(big_inds[1], big_inds[3]));
    assert!(big_prog.has_class_membership(b_vip, big_inds[3]));

    // Retract `hasOwner(n0, n3)`: `n1` and `n2` MUST remain functionally merged
    // while `n3` splits cleanly — touching only O(1) facts on a 10,000-node graph!
    let split_out = big_prog.apply_delta(&[], &[e03]);
    assert!(big_prog.are_same_individual(big_inds[1], big_inds[2]));
    assert!(!big_prog.are_same_individual(big_inds[1], big_inds[3]));
    assert!(big_prog.has_class_membership(b_vip, big_inds[2]));
    assert!(!big_prog.has_class_membership(b_vip, big_inds[3]));
    assert!(
        split_out.overdeleted_class <= 16,
        "expected O(1) rule-aware local split on 10k-node graph, overdeleted {} classes",
        split_out.overdeleted_class
    );
}
