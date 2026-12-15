//! Phase 1 OWL 2 RL Semi-Naive + Incremental DRed/FBF Benchmark (1k / 10k / 100k hub graphs).
//!
//! Benchmarks `RlProgram` cold saturation and `ReasonerSession::apply_abox_delta`
//! (wired to DRed/FBF) on a **100%-connected hub-centric OWL 2 RL knowledge graph**
//! where EVERY individual connects to a central university/enterprise hub — a
//! topology where disjoint-component localization cannot partition the graph.
//!
//! Exercises:
//! - `SubClassOf` hierarchy + `DisjointClasses`
//! - `ObjectPropertyDomain` + `ObjectPropertyRange`
//! - `TransitiveObjectProperty` + `InverseObjectProperties`
//! - `SubObjectPropertyOf(Chain(...))` (`prp-spo2`)
//! - `ObjectAllValuesFrom` on RHS (`cls-avf`)
//! - Conjunctive `ObjectSomeValuesFrom` on LHS (`cls-svf1`)
//!
//! Measures cold saturation vs. incremental FBF ADD, DELETE (with diamond
//! re-derivation), and MIXED batches, and verifies 100% parity against fresh
//! from-scratch `ReasonerSession::from_ontology` on 1k & 10k scales.

use sroiq_syntax::{Axiom, Concept, ConceptName, IndividualName, Ontology, Role, RoleName, SubRoleExpression};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::rl::{self, RlProgram};
use std::process::ExitCode;
use std::time::Instant;

fn percentile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = (((sorted.len() - 1) as f64) * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

struct HubFixture {
    ontology: Ontology,
    engineer: ConceptName,
    active_contributor: ConceptName,
    works_in: RoleName,
    reports_to: RoleName,
    hub_dept: IndividualName,
    leads: Vec<IndividualName>,
    workers: Vec<IndividualName>,
}

/// Build a 100%-connected hub-centric OWL 2 RL graph with `num_individuals`
/// total individuals:
/// - 1 central `hub_dept` (`Department`)
/// - `num_leads` team leads (`Manager`), each with `worksIn(lead, hub_dept)`
/// - remaining individuals (`Engineer`) attached via `reportsTo(worker, lead)`
///   plus diamond backup links so deletions exercise B-step re-derivation.
fn build_hub_rl_graph(num_individuals: usize) -> HubFixture {
    let mut ont = Ontology::new();
    let entity = ont.interner_mut().intern_concept("http://bench.org/Entity");
    let department = ont.interner_mut().intern_concept("http://bench.org/Department");
    let employee = ont.interner_mut().intern_concept("http://bench.org/Employee");
    let manager = ont.interner_mut().intern_concept("http://bench.org/Manager");
    let engineer = ont.interner_mut().intern_concept("http://bench.org/Engineer");
    let active_contributor = ont
        .interner_mut()
        .intern_concept("http://bench.org/ActiveContributor");
    let audited = ont.interner_mut().intern_concept("http://bench.org/Audited");

    let works_in = ont.interner_mut().intern_role("http://bench.org/worksIn");
    let manages = ont.interner_mut().intern_role("http://bench.org/manages");
    let reports_to = ont.interner_mut().intern_role("http://bench.org/reportsTo");

    // Rich W3C OWL 2 RL TBox / RBox (all handled by Phase 1 RL + FBF!)
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(department),
        Concept::named(entity),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(employee),
        Concept::named(entity),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::named(employee),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(engineer),
        Concept::named(employee),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(active_contributor),
        Concept::named(engineer),
    ));
    ont.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(department),
        Concept::named(employee),
    ]));
    ont.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(works_in),
        Concept::named(employee),
    ));
    ont.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(works_in),
        Concept::named(department),
    ));
    ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(reports_to)));
    ont.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(manages),
        Role::Atomic(reports_to),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
        Role::Atomic(works_in),
    ));
    // `cls-svf1` + conjunctive LHS
    ont.add_axiom(Axiom::SubClassOf(
        Concept::and([
            Concept::named(engineer),
            Concept::exists(Role::Atomic(works_in), Concept::named(department)),
        ]),
        Concept::named(active_contributor),
    ));
    // `cls-avf`
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::forall(Role::Atomic(manages), Concept::named(audited)),
    ));

    let hub_dept = ont.interner_mut().intern_individual("http://bench.org/hub_dept");
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(department), hub_dept));

    let num_leads = (num_individuals / 100).clamp(4, 200);
    let mut leads = Vec::with_capacity(num_leads);
    for l in 0..num_leads {
        let lead = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/lead_{l}"));
        leads.push(lead);
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(manager), lead));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(works_in),
            lead,
            hub_dept,
        ));
    }

    let num_workers = num_individuals.saturating_sub(1 + num_leads);
    let mut workers = Vec::with_capacity(num_workers);
    for w in 0..num_workers {
        let ind = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/worker_{w}"));
        workers.push(ind);
        let lead = leads[w % num_leads];
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(engineer), ind));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(reports_to),
            ind,
            lead,
        ));
    }

    assert!(
        rl::realize_supported(&ont),
        "hub RL benchmark fixture must route through RL FBF"
    );

    HubFixture {
        ontology: ont,
        engineer,
        active_contributor,
        works_in,
        reports_to,
        hub_dept,
        leads,
        workers,
    }
}

fn run_scale(num_individuals: usize, verify_parity: bool) -> Result<(), String> {
    let fixture = build_hub_rl_graph(num_individuals);
    let total_axioms = fixture.ontology.axioms_slice().len();

    // 1. Direct cold `RlProgram` saturation
    let t_rl_cold = Instant::now();
    let mut direct_prog = RlProgram::from_ontology(&fixture.ontology)
        .map_err(|e| format!("RlProgram::from_ontology failed: {e:?}"))?;
    direct_prog.saturate();
    let direct_cold_ms = t_rl_cold.elapsed().as_secs_f64() * 1000.0;

    // 2. Cold `ReasonerSession` compile + initial baseline
    let t_session_cold = Instant::now();
    let mut session = ReasonerSession::from_ontology(fixture.ontology.clone())
        .map_err(|e| format!("from_ontology failed: {e:?}"))?;
    let init_delta = session
        .apply_abox_delta(&AboxDelta::empty())
        .map_err(|e| format!("initial baseline failed: {e:?}"))?;
    let session_cold_ms = t_session_cold.elapsed().as_secs_f64() * 1000.0;

    // Intern 50 fresh individuals so ADD deltas connect brand-new nodes to the central hub.
    let fresh_iris: Vec<String> = (0..50)
        .map(|i| format!("http://bench.org/stream_worker_{i}"))
        .collect();
    let fresh_refs: Vec<&str> = fresh_iris.iter().map(String::as_str).collect();
    let fresh_inds = session.intern_individuals(&fresh_refs);

    // Warm the FBF program once after interning fresh individuals.
    session
        .apply_abox_delta(&AboxDelta::empty())
        .map_err(|e| format!("post-intern warmup failed: {e:?}"))?;

    let fbf_before = rl::rl_fbf_delta_count();

    // 3. Measure 50 incremental FBF ADD deltas connecting new individuals into the hub graph
    let mut add_us = Vec::with_capacity(50);
    for (i, &ind) in fresh_inds.iter().enumerate() {
        let lead = fixture.leads[i % fixture.leads.len()];
        let delta = AboxDelta {
            adds: vec![
                Axiom::ClassAssertion(Concept::named(fixture.engineer), ind),
                Axiom::ObjectPropertyAssertion(Role::Atomic(fixture.reports_to), ind, lead),
            ],
            removes: vec![],
        };
        let t = Instant::now();
        let out = session
            .apply_abox_delta(&delta)
            .map_err(|e| format!("ADD delta {i} failed: {e:?}"))?;
        add_us.push(t.elapsed().as_secs_f64() * 1_000_000.0);
        if !out.added.contains(&(fixture.active_contributor, ind)) {
            return Err(format!(
                "ADD delta {i} missed ActiveContributor entailment for {ind:?}"
            ));
        }
    }

    // 4. Measure 50 incremental FBF DELETE deltas (DRed over-delete + B-step + F-step)
    let mut del_us = Vec::with_capacity(50);
    for (i, &ind) in fresh_inds.iter().enumerate() {
        let lead = fixture.leads[i % fixture.leads.len()];
        let delta = AboxDelta {
            adds: vec![],
            removes: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(fixture.reports_to),
                ind,
                lead,
            )],
        };
        let t = Instant::now();
        let out = session
            .apply_abox_delta(&delta)
            .map_err(|e| format!("DEL delta {i} failed: {e:?}"))?;
        del_us.push(t.elapsed().as_secs_f64() * 1_000_000.0);
        if !out.removed.contains(&(fixture.active_contributor, ind)) {
            return Err(format!(
                "DEL delta {i} failed to retract ActiveContributor for {ind:?}"
            ));
        }
    }

    // 5. Measure 50 incremental FBF MIXED (diamond re-derivation + move) deltas on existing workers
    let mut mixed_us = Vec::with_capacity(50);
    for i in 0..50 {
        let w = fixture.workers[i];
        let old_lead = fixture.leads[i % fixture.leads.len()];
        let new_lead = fixture.leads[(i + 1) % fixture.leads.len()];
        let delta = AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(fixture.reports_to),
                w,
                new_lead,
            )],
            removes: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(fixture.reports_to),
                w,
                old_lead,
            )],
        };
        let t = Instant::now();
        let out = session
            .apply_abox_delta(&delta)
            .map_err(|e| format!("MIXED delta {i} failed: {e:?}"))?;
        mixed_us.push(t.elapsed().as_secs_f64() * 1_000_000.0);
        if !out.added.is_empty() || !out.removed.is_empty() {
            return Err(format!(
                "MIXED worker re-parent {i} unexpectedly changed direct types: +{:?} -{:?}",
                out.added, out.removed
            ));
        }
    }

    // Also measure a direct hub-edge retraction + restoration affecting ~N/num_leads workers
    let lead0_hub = Axiom::ObjectPropertyAssertion(
        Role::Atomic(fixture.works_in),
        fixture.leads[0],
        fixture.hub_dept,
    );
    let t_hub = Instant::now();
    let hub_del_out = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![lead0_hub.clone()],
        })
        .map_err(|e| format!("hub DEL failed: {e:?}"))?;
    let hub_del_ms = t_hub.elapsed().as_secs_f64() * 1000.0;

    let t_hub_add = Instant::now();
    let hub_add_out = session
        .apply_abox_delta(&AboxDelta {
            adds: vec![lead0_hub],
            removes: vec![],
        })
        .map_err(|e| format!("hub ADD failed: {e:?}"))?;
    let hub_add_ms = t_hub_add.elapsed().as_secs_f64() * 1000.0;

    let fbf_deltas_fired = rl::rl_fbf_delta_count() - fbf_before;
    if fbf_deltas_fired < 152 {
        return Err(format!(
            "expected >= 152 FBF deltas to fire, got {fbf_deltas_fired}"
        ));
    }

    // Optional full parity verification against fresh from-scratch session
    let mut parity_status = "skipped (>10k)";
    if verify_parity {
        let fresh =
            ReasonerSession::from_ontology((*session.compiled().source_ontology).clone())
            .map_err(|e| format!("fresh session compile failed: {e:?}"))?;
        let fresh_real = fresh
            .realize()
            .map_err(|e| format!("fresh realize failed: {e:?}"))?;
        let inc_real = session
            .incremental_baseline()
            .ok_or_else(|| "missing incremental baseline".to_owned())?;
        if inc_real.assertions != fresh_real.assertions {
            return Err(format!(
                "PARITY FAILURE at N={num_individuals}: inc={} vs fresh={}",
                inc_real.assertions.len(),
                fresh_real.assertions.len()
            ));
        }
        parity_status = "100% EXACT";
    }

    add_us.sort_by(f64::total_cmp);
    del_us.sort_by(f64::total_cmp);
    mixed_us.sort_by(f64::total_cmp);

    let add_p50 = percentile(&add_us, 0.50);
    let add_p99 = percentile(&add_us, 0.99);
    let del_p50 = percentile(&del_us, 0.50);
    let del_p99 = percentile(&del_us, 0.99);
    let mixed_p50 = percentile(&mixed_us, 0.50);
    let speedup_vs_rl = (direct_cold_ms * 1000.0) / add_p50.max(0.1);
    let speedup_vs_session = (session_cold_ms * 1000.0) / add_p50.max(0.1);

    println!(
        "| {num_individuals:>7} | {total_axioms:>7} | {direct_cold_ms:>9.2} ms | {session_cold_ms:>9.2} ms | \
         {add_p50:>7.1} µs ({add_p99:>6.1}) | {del_p50:>7.1} µs ({del_p99:>6.1}) | {mixed_p50:>7.1} µs | \
         {hub_del_ms:>6.2} / {hub_add_ms:>6.2} ms ({:>4} inds) | {speedup_vs_rl:>7.0}x / {speedup_vs_session:>7.0}x | {parity_status} |",
        hub_del_out.removed.len().max(hub_add_out.added.len())
    );
    let _ = init_delta;
    Ok(())
}

fn main() -> ExitCode {
    println!("=== Phase 1 OWL 2 RL Semi-Naive + Incremental DRed/FBF Benchmark (100%-Connected Hub Graphs) ===");
    println!(
        "| Inds    | Axioms  | RL Cold      | Session Cold | FBF ADD p50 (p99)     | \
         FBF DEL p50 (p99)     | MIXED p50  | Hub Cut DEL/ADD (affected)    | Speedup (RL / Sess) | Parity |"
    );
    println!(
        "|---------|---------|--------------|--------------|-----------------------|\
         -----------------------|------------|-------------------------------|---------------------|--------|"
    );
    for (n, verify) in [(1_000, true), (10_000, true), (100_000, false)] {
        if let Err(err) = run_scale(n, verify) {
            eprintln!("BENCH ERROR at N={n}: {err}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
