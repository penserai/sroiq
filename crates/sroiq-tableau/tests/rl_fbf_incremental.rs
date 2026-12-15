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

    // 2. Inconsistent OWL 2 QL ontology (QL-only via DifferentIndividuals + DisjointClasses clash).
    {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("A");
        let b = ont.interner_mut().intern_concept("B");
        let c = ont.interner_mut().intern_concept("C");
        let d = ont.interner_mut().intern_concept("D");
        let x = ont.interner_mut().intern_individual("x");
        let y = ont.interner_mut().intern_individual("y");
        ont.add_axiom(Axiom::DifferentIndividuals(vec![x, y]));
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
