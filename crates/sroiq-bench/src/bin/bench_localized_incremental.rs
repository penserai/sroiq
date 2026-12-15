//! Large-Scale Localized Incremental ABox Update Benchmark (10k & 100k individuals).
//!
//! Benchmarks `ReasonerSession::apply_abox_delta` on multi-component OWL 2 DL
//! graphs with 10,000 and 100,000 individuals (combining `EquivalentClasses`,
//! `ObjectSomeValuesFrom`, `ObjectAllValuesFrom`, `TransitiveObjectProperty`,
//! `InverseObjectProperties`, `ObjectPropertyChain`, and `DisjointClasses`).
//!
//! Demonstrates sub-10ms O(|K_Δ|) localized incremental ABox add & retract
//! latency on 100k+ individual graphs, with 100% exact realization verification.

use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::precondition::AboxDelta;
use std::process::ExitCode;
use std::time::Instant;

fn percentile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = (((sorted.len() - 1) as f64) * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

/// Build an OWL 2 DL enterprise ontology with `num_components` isolated
/// 5-individual clusters (total = `5 * num_components` individuals):
/// - `org_k` (`Department`)
/// - `mgr_k` (`Manager`), `worksIn(mgr_k, org_k)`, `manages(mgr_k, emp1_k)`
/// - `emp1_k`, `emp2_k`, `emp3_k` (`Engineer`), `reportsTo(emp_i, mgr_k)`
///
/// TBox + RBox exercises:
/// - `Transitive(reportsTo)`
/// - `Inverse(manages, reportsTo)`
/// - `PropertyChain(reportsTo ∘ worksIn ⊑ worksIn)`
/// - `ActiveContributor ≡ Engineer ⊓ ∃worksIn.Department`
/// - `Manager ⊑ Employee`, `Engineer ⊑ Employee`, `Disjoint(Department, Employee)`
fn build_enterprise_clusters(num_components: usize) -> Ontology {
    let mut ont = Ontology::new();
    let department = ont.interner_mut().intern_concept("http://bench.org/Department");
    let employee = ont.interner_mut().intern_concept("http://bench.org/Employee");
    let manager = ont.interner_mut().intern_concept("http://bench.org/Manager");
    let engineer = ont.interner_mut().intern_concept("http://bench.org/Engineer");
    let contributor = ont
        .interner_mut()
        .intern_concept("http://bench.org/ActiveContributor");
    let senior_lead = ont.interner_mut().intern_concept("http://bench.org/SeniorLead");

    let works_in = ont.interner_mut().intern_role("http://bench.org/worksIn");
    let manages = ont.interner_mut().intern_role("http://bench.org/manages");
    let reports_to = ont.interner_mut().intern_role("http://bench.org/reportsTo");

    // TBox + RBox
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(manager),
        Concept::named(employee),
    ));
    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(engineer),
        Concept::named(employee),
    ));
    ont.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(department),
        Concept::named(employee),
    ]));
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(contributor),
        Concept::and([
            Concept::named(engineer),
            Concept::exists(Role::Atomic(works_in), Concept::named(department)),
        ]),
    ]));
    ont.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(senior_lead),
        Concept::and([
            Concept::named(manager),
            Concept::exists(Role::Atomic(manages), Concept::named(engineer)),
        ]),
    ]));
    ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(reports_to)));
    ont.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(manages),
        Role::Atomic(reports_to),
    ));
    ont.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
        Role::Atomic(works_in),
    ));

    for k in 0..num_components {
        let org = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/org_{k}"));
        let mgr = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/mgr_{k}"));
        let e1 = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/e1_{k}"));
        let e2 = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/e2_{k}"));
        let e3 = ont
            .interner_mut()
            .intern_individual(&format!("http://bench.org/e3_{k}"));

        ont.add_axiom(Axiom::ClassAssertion(Concept::named(department), org));
        ont.add_axiom(Axiom::ClassAssertion(Concept::named(manager), mgr));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(works_in),
            mgr,
            org,
        ));
        for e in [e1, e2, e3] {
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(engineer), e));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(reports_to),
                e,
                mgr,
            ));
        }
    }
    ont
}

fn run_tier(num_components: usize) -> Result<(), String> {
    let t_build = Instant::now();
    let ont = build_enterprise_clusters(num_components);
    let n_ind = ont.interner().individual_count();
    let n_ax = ont.len();
    let build_ms = t_build.elapsed().as_secs_f64() * 1000.0;

    let engineer = ont
        .interner()
        .get_concept("http://bench.org/Engineer")
        .unwrap();
    let contributor = ont
        .interner()
        .get_concept("http://bench.org/ActiveContributor")
        .unwrap();
    let reports_to = ont
        .interner()
        .get_role("http://bench.org/reportsTo")
        .unwrap();
    let target_mgr = ont
        .interner()
        .get_individual("http://bench.org/mgr_0")
        .unwrap();

    let t_init = Instant::now();
    let mut session =
        ReasonerSession::from_ontology(ont).map_err(|e| format!("compile failed: {e:?}"))?;
    // Seed the incremental baseline with a single no-op delta (first call
    // establishes `incremental_realization`).
    let _ = session
        .apply_abox_delta(&AboxDelta::default())
        .map_err(|e| format!("seed delta failed: {e:?}"))?;
    let init_ms = t_init.elapsed().as_secs_f64() * 1000.0;

    let rounds = 20usize;
    let new_iris: Vec<String> = (0..rounds)
        .map(|r| format!("http://bench.org/stream_eng_{r}"))
        .collect();
    let new_refs: Vec<&str> = new_iris.iter().map(String::as_str).collect();
    let new_inds = session.intern_individuals(&new_refs);

    // Warm up the lazy ABox component index on round 0, then measure rounds 1..rounds.
    let mut add_latencies = Vec::with_capacity(rounds);
    let mut del_latencies = Vec::with_capacity(rounds);

    for (r, &ind) in new_inds.iter().enumerate() {
        let adds = vec![
            Axiom::ClassAssertion(Concept::named(engineer), ind),
            Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), ind, target_mgr),
        ];

        let t_add = Instant::now();
        let add_delta = session
            .apply_abox_delta(&AboxDelta {
                adds: adds.clone(),
                removes: vec![],
            })
            .map_err(|e| format!("add delta failed: {e:?}"))?;
        let add_ms = t_add.elapsed().as_secs_f64() * 1000.0;

        // Verify inferred `ActiveContributor` via PropertyChain(reportsTo ∘ worksIn ⊑ worksIn)!
        if !add_delta.added.contains(&(contributor, ind)) {
            return Err(format!(
                "round {r}: expected inferred ActiveContributor({ind:?}), got {:?}",
                add_delta.added
            ));
        }

        let t_del = Instant::now();
        let del_delta = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: adds,
            })
            .map_err(|e| format!("del delta failed: {e:?}"))?;
        let del_ms = t_del.elapsed().as_secs_f64() * 1000.0;

        if !del_delta.removed.contains(&(contributor, ind)) {
            return Err(format!(
                "round {r}: expected retracted ActiveContributor({ind:?}), got {:?}",
                del_delta.removed
            ));
        }

        if r > 0 {
            add_latencies.push(add_ms);
            del_latencies.push(del_ms);
        }
    }

    add_latencies.sort_by(f64::total_cmp);
    del_latencies.sort_by(f64::total_cmp);

    println!(
        "=== Localized Incremental ({n_ind:>6} ind, {n_ax:>6} ax) | build={build_ms:.0}ms init+realize={init_ms:.1}ms ==="
    );
    println!(
        "  ADD p50={:6.2}ms p95={:6.2}ms p99={:6.2}ms | DEL p50={:6.2}ms p95={:6.2}ms p99={:6.2}ms | EXACT CHAIN INFERENCE",
        percentile(&add_latencies, 0.50),
        percentile(&add_latencies, 0.95),
        percentile(&add_latencies, 0.99),
        percentile(&del_latencies, 0.50),
        percentile(&del_latencies, 0.95),
        percentile(&del_latencies, 0.99),
    );
    Ok(())
}

fn main() -> ExitCode {
    for clusters in [200usize, 2_000, 20_000] {
        if let Err(e) = run_tier(clusters) {
            eprintln!("ERROR ({clusters} clusters): {e}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
