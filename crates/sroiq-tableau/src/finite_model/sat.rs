//! The only unsafe boundary of the candidate implementation.
#![allow(unsafe_code)]
use super::costs::PhaseTimer;
use super::{Budget, CandidateMiss, Phase, native};
use std::ffi::{c_int, c_void};

/// Maximum guarded queries retained by one native owner. Every prior guard is
/// explicitly disabled on the next solve, so this also bounds assumptions.
pub(super) const MAX_RETAINED_ASSUMPTIONS: usize = 128;

unsafe extern "C" {
    fn sroiq_candidate_sat(
        clauses: *const c_int,
        count: usize,
        variables: c_int,
        propagations: u64,
        memory: usize,
        context: *mut c_void,
        interrupted: extern "C" fn(*mut c_void) -> c_int,
        assignment: *mut i8,
        phase: extern "C" fn(*mut c_void, c_int),
        used: *mut u64,
    ) -> c_int;
    fn sroiq_candidate_reuse(
        owner: *mut *mut c_void,
        clauses: *const c_int,
        count: usize,
        variables: c_int,
        assumptions: *const c_int,
        assumption_count: usize,
        overlay: *const c_int,
        overlay_count: usize,
        propagations: u64,
        memory: usize,
        context: *mut c_void,
        interrupted: extern "C" fn(*mut c_void) -> c_int,
        assignment: *mut i8,
        phase: extern "C" fn(*mut c_void, c_int),
        used: *mut u64,
        fault: c_int,
    ) -> c_int;
    fn sroiq_candidate_destroy(owner: *mut c_void);
}

extern "C" fn interrupted(context: *mut c_void) -> c_int {
    // SAFETY: solve passes a live shared Budget for this synchronous call.
    // The C adapter neither retains it nor uses another thread. No panic or
    // Rust allocation occurs here; longjmp is confined to the C allocator.
    let trace = unsafe { &*context.cast::<NativeTrace<'_, '_>>() };
    c_int::from(trace.budget.check().is_err())
}

// C retains this stack pointer only for the synchronous entry. Callbacks never
// overlap, allocate, panic, or retain borrowed state. A longjmp stays in C and
// the teardown transition closes whichever phase was interrupted.
struct NativeTrace<'a, 'b> {
    budget: &'a Budget<'b>,
    timer: Option<PhaseTimer<'a>>,
}

extern "C" fn phase(context: *mut c_void, stage: c_int) {
    // SAFETY: the adapter calls this exclusively with its live stack context.
    let trace = unsafe { &mut *context.cast::<NativeTrace<'_, '_>>() };
    drop(trace.timer.take());
    trace.timer = match stage {
        1 => Some(trace.budget.phase(Phase::NativeSearch)),
        2 => Some(trace.budget.phase(Phase::NativeExtract)),
        3 => Some(trace.budget.phase(Phase::NativeTeardown)),
        _ => None,
    };
}

pub(super) fn solve(
    clauses: &[i32],
    variables: usize,
    budget: &Budget<'_>,
) -> Result<Vec<i8>, CandidateMiss> {
    let input_phase = budget.phase(Phase::SatInput);
    budget.check()?;
    if variables > budget.limits.variables
        || clauses.len() > budget.limits.cnf_literals
        || variables >= i32::MAX as usize
        || clauses.last() != Some(&0)
        || clauses
            .iter()
            .any(|&lit| lit == i32::MIN || lit.unsigned_abs() as usize > variables)
    {
        return Err(CandidateMiss::Rejected);
    }
    budget.charge(
        clauses
            .len()
            .checked_add(variables)
            .ok_or(CandidateMiss::Budget)?,
    )?;
    budget.allocate(variables.checked_add(1).ok_or(CandidateMiss::Budget)?)?;
    let mut assignment = Vec::new();
    assignment
        .try_reserve_exact(variables + 1)
        .map_err(|_| CandidateMiss::Budget)?;
    assignment.resize(variables + 1, 0i8);
    let propagations = budget.reserve_sat_propagations()?;
    let _native = if let Some(pool) = budget.native_pool {
        pool.admit_stateless_with_budget(
            budget.limits.sat_bytes,
            budget.native_idle_eviction.get(),
            budget,
        )?
    } else {
        native::admit_process(budget.limits.sat_bytes, budget)?
    };
    let _cpu = if let Some(pool) = budget.native_pool {
        pool.admit_cpu(budget)?
    } else {
        native::admit_global_cpu(budget)?
    };
    let mut used = propagations;
    drop(input_phase);
    let mut trace = NativeTrace {
        budget,
        timer: Some(budget.phase(Phase::NativeLoad)),
    };
    // SAFETY: flat clauses end in zero, every variable is in range; both
    // slices remain live for this synchronous call and are not retained.
    // The output has variables+1 elements; C writes only indices 1..=vars.
    let result = unsafe {
        sroiq_candidate_sat(
            clauses.as_ptr(),
            clauses.len(),
            variables as i32,
            propagations,
            budget.limits.sat_bytes,
            (&mut trace as *mut NativeTrace<'_, '_>).cast(),
            interrupted,
            assignment.as_mut_ptr(),
            phase,
            &mut used,
        )
    };
    drop(trace);
    budget.record_sat_work(used);
    budget.check()?;
    match result {
        10 => Ok(assignment),
        20 => Err(CandidateMiss::BoundedUnsat),
        -1 => Err(CandidateMiss::Budget),
        _ => Err(CandidateMiss::SolverUnknown),
    }
}

/// Solve one immutable base plus an ephemeral query overlay with a fresh
/// native owner. Admission covers the owner's full native byte reservation and
/// CPU slot; owner destruction happens before either permit is released.
pub(super) fn solve_overlay_once(
    clauses: &[i32],
    base_variables: usize,
    overlay: &[i32],
    variables: usize,
    budget: &Budget<'_>,
) -> Result<Vec<i8>, CandidateMiss> {
    let _native = if let Some(pool) = budget.native_pool {
        pool.admit_stateless_with_budget(
            budget.limits.sat_bytes,
            budget.native_idle_eviction.get(),
            budget,
        )?
    } else {
        native::admit_process(budget.limits.sat_bytes, budget)?
    };
    let _cpu = if let Some(pool) = budget.native_pool {
        pool.admit_cpu(budget)?
    } else {
        native::admit_global_cpu(budget)?
    };
    let mut solver = RetainedSolver::default();
    solver.solve_overlay(clauses, base_variables, overlay, variables, &[], budget)
}

/// Inactive heap-owned solver state. Exclusive &mut access is required for every
/// entry; Cell prevents Sync. No Rust pointer remains in C between entries.
#[derive(Debug, Default)]
pub(super) struct RetainedSolver {
    owner: *mut c_void,
    not_sync: std::marker::PhantomData<std::cell::Cell<()>>,
    base: Option<(*const i32, usize, usize, usize)>,
    variables: usize,
}
// SAFETY: PicoSAT's mutable state and allocation manager are per instance. Its
// only file-scope data is read-only (the prime table is never assigned). We use
// no signals, process-global tracing, FILE writes, or concurrent entry. C clears
// both callback contexts on every retained return; every entry installs a fresh
// C jump buffer before allocating/polling. Drop uses only ledger releases.
unsafe impl Send for RetainedSolver {}

impl Drop for RetainedSolver {
    fn drop(&mut self) {
        // SAFETY: sole owner, inactive and unborrowed. The ledger destructor
        // neither calls PicoSAT nor allocates/polls, and accepts null.
        unsafe {
            sroiq_candidate_destroy(self.owner);
        }
    }
}
impl RetainedSolver {
    pub(super) fn is_live(&self) -> bool {
        !self.owner.is_null()
    }
    #[cfg(test)]
    pub(super) fn solve(
        &mut self,
        clauses: &[i32],
        variables: usize,
        assumptions: &[i32],
        budget: &Budget<'_>,
    ) -> Result<Vec<i8>, CandidateMiss> {
        self.solve_impl(clauses, variables, assumptions, budget, 0)
    }
    #[cfg(test)]
    fn solve_impl(
        &mut self,
        clauses: &[i32],
        variables: usize,
        assumptions: &[i32],
        budget: &Budget<'_>,
        fault: c_int,
    ) -> Result<Vec<i8>, CandidateMiss> {
        self.solve_overlay_impl(
            clauses,
            variables,
            &[],
            variables,
            assumptions,
            budget,
            fault,
        )
    }
    pub(super) fn solve_overlay(
        &mut self,
        clauses: &[i32],
        base_variables: usize,
        overlay: &[i32],
        variables: usize,
        assumptions: &[i32],
        budget: &Budget<'_>,
    ) -> Result<Vec<i8>, CandidateMiss> {
        self.solve_overlay_impl(
            clauses,
            base_variables,
            overlay,
            variables,
            assumptions,
            budget,
            0,
        )
    }
    #[allow(clippy::too_many_arguments)]
    fn solve_overlay_impl(
        &mut self,
        clauses: &[i32],
        base_variables: usize,
        overlay: &[i32],
        variables: usize,
        assumptions: &[i32],
        budget: &Budget<'_>,
        fault: c_int,
    ) -> Result<Vec<i8>, CandidateMiss> {
        let input = budget.phase(Phase::SatInput);
        budget.check()?;
        if variables > 500_000
            || variables >= i32::MAX as usize
            || clauses.len() > 12_000_000
            || clauses.last() != Some(&0)
            || base_variables > variables
            || (self.is_live() && variables < self.variables)
            || assumptions.len() > MAX_RETAINED_ASSUMPTIONS
            || (!overlay.is_empty() && overlay.last() != Some(&0))
            || overlay
                .iter()
                .any(|&l| l == i32::MIN || l.unsigned_abs() as usize > variables)
            || assumptions
                .iter()
                .any(|&l| l == 0 || l == i32::MIN || l.unsigned_abs() as usize > variables)
        {
            return Err(CandidateMiss::Rejected);
        }
        let key = (
            clauses.as_ptr(),
            clauses.len(),
            base_variables,
            budget.limits.sat_bytes,
        );
        if self.is_live() && self.base != Some(key) {
            return Err(CandidateMiss::Rejected);
        }
        // Immutable base clauses are checked/charged once per native owner.
        if !self.is_live() {
            self.base = Some(key);
            budget.charge(clauses.len())?;
            if clauses
                .iter()
                .any(|&l| l == i32::MIN || l.unsigned_abs() as usize > base_variables)
            {
                return Err(CandidateMiss::Rejected);
            }
        }
        budget.charge(overlay.len())?;
        budget.charge(
            variables
                .checked_add(assumptions.len())
                .ok_or(CandidateMiss::Budget)?,
        )?;
        let len = variables.checked_add(1).ok_or(CandidateMiss::Budget)?;
        budget.allocate(len)?;
        let mut assignment = Vec::new();
        assignment
            .try_reserve_exact(len)
            .map_err(|_| CandidateMiss::Budget)?;
        assignment.resize(len, 0i8);
        let propagations = budget.reserve_sat_propagations()?;
        let mut used = propagations;
        drop(input);
        let mut trace = NativeTrace {
            budget,
            timer: Some(budget.phase(Phase::NativeLoad)),
        };
        // SAFETY: validated slices stay live synchronously. C stores only its
        // own heap state; it clears both callback contexts before retention.
        // On every failed entry C frees the entire ledger and nulls owner.
        let result = unsafe {
            sroiq_candidate_reuse(
                &mut self.owner,
                clauses.as_ptr(),
                clauses.len(),
                variables as c_int,
                assumptions.as_ptr(),
                assumptions.len(),
                overlay.as_ptr(),
                overlay.len(),
                propagations,
                budget.limits.sat_bytes,
                (&mut trace as *mut NativeTrace<'_, '_>).cast(),
                interrupted,
                assignment.as_mut_ptr(),
                phase,
                &mut used,
                fault,
            )
        };
        drop(trace);
        if self.is_live() {
            self.variables = variables;
        } else {
            self.variables = 0;
        }
        budget.record_sat_work(used);
        budget.check()?;
        match result {
            10 => Ok(assignment),
            20 => Err(CandidateMiss::BoundedUnsat),
            -1 => Err(CandidateMiss::Budget),
            _ => Err(CandidateMiss::SolverUnknown),
        }
    }
}

#[cfg(test)]
mod retained_tests {
    use super::*;
    use crate::finite_model::CandidateLimits;

    #[test]
    fn exhaustive_incremental_assumptions_match_independent_boolean_oracle() {
        let pool = [
            vec![2],
            vec![-2],
            vec![3],
            vec![-3],
            vec![2, 3],
            vec![-2, 3],
            vec![2, -3],
            vec![-2, -3],
        ];
        let mut queries = vec![vec![]];
        for a in [-3, -2, 2, 3] {
            queries.push(vec![a]);
            for b in [-3, -2, 2, 3] {
                queries.push(vec![a, b]);
            }
        }
        let limits = CandidateLimits::default();
        let mut checked = 0;
        for mask in 0..256 {
            let mut flat = vec![1, 0];
            let chosen: Vec<_> = pool
                .iter()
                .enumerate()
                .filter(|(k, _)| mask & (1 << k) != 0)
                .map(|(_, c)| c)
                .collect();
            for c in &chosen {
                flat.extend(c.iter().copied());
                flat.push(0);
            }
            let mut solver = RetainedSolver::default();
            for assumptions in queries.iter().chain(queries.iter().rev()) {
                let truth = |mask: usize, l: i32| {
                    l == 1 || (l != -1 && ((mask & (1 << (l.unsigned_abs() - 2)) != 0) == (l > 0)))
                };
                let allowed = (0..4).any(|v| {
                    chosen.iter().all(|c| c.iter().any(|&l| truth(v, l)))
                        && assumptions.iter().all(|&l| truth(v, l))
                });
                let answer = solver.solve(&flat, 3, assumptions, &Budget::new(&limits, None));
                assert_eq!(
                    answer.is_ok(),
                    allowed,
                    "formula={mask} assumptions={assumptions:?}"
                );
                match answer {
                    Ok(m) => {
                        assert!(m[1] > 0);
                        assert!(chosen.iter().all(|c| {
                            c.iter()
                                .any(|&l| (m[l.unsigned_abs() as usize] > 0) == (l > 0))
                        }));
                        assert!(
                            assumptions
                                .iter()
                                .all(|&l| (m[l.unsigned_abs() as usize] > 0) == (l > 0))
                        );
                    }
                    Err(miss) => assert_eq!(miss, CandidateMiss::BoundedUnsat),
                }
                assert!(solver.is_live());
                checked += 1;
            }
        }
        assert_eq!(checked, 10_752);
    }

    #[test]
    fn retained_faults_poison_complete_owner_and_retry_is_fresh() {
        let limits = CandidateLimits::default();
        for fault in 1..=7 {
            for warm in [false, true] {
                if warm && fault <= 2 {
                    continue;
                }
                let mut solver = RetainedSolver::default();
                if warm {
                    assert!(
                        solver
                            .solve(&[1, 0, 2, 3, 0], 3, &[2], &Budget::new(&limits, None))
                            .is_ok()
                    );
                }
                assert!(
                    solver
                        .solve_impl(
                            &[1, 0, 2, 3, 0],
                            3,
                            &[2],
                            &Budget::new(&limits, None),
                            fault
                        )
                        .is_err(),
                    "fault={fault} warm={warm}"
                );
                assert!(!solver.is_live(), "fault={fault} warm={warm}");
                assert!(
                    solver
                        .solve(&[1, 0, 2, 3, 0], 3, &[-2], &Budget::new(&limits, None))
                        .is_ok()
                );
            }
        }
    }

    #[test]
    fn inactive_owner_moves_between_threads_and_drops_without_callbacks() {
        fn send<T: Send>() {}
        send::<RetainedSolver>();
        let limits = CandidateLimits::default();
        let clauses = std::sync::Arc::new(vec![1, 0, 2, 3, 0]);
        let mut solver = RetainedSolver::default();
        assert!(
            solver
                .solve(&clauses, 3, &[2], &Budget::new(&limits, None))
                .is_ok()
        );
        std::thread::spawn(move || {
            assert!(
                solver
                    .solve(&clauses, 3, &[-2], &Budget::new(&limits, None))
                    .is_ok()
            );
            drop(solver);
        })
        .join()
        .unwrap();
    }

    #[test]
    fn shared_propagation_work_never_renews_an_exhausted_request() {
        let limits = CandidateLimits {
            propagations: 10,
            ..CandidateLimits::default()
        };
        let budget = Budget::new(&limits, None);
        budget.share_sat_work();
        assert_eq!(budget.reserve_sat_propagations(), Ok(10));
        budget.record_sat_work(3);
        // A nested portfolio may request sharing too; it must not renew the
        // propagation allowance already consumed by its caller.
        budget.share_sat_work();
        assert_eq!(budget.reserve_sat_propagations(), Ok(7));
        budget.record_sat_work(7);
        assert_eq!(
            budget.reserve_sat_propagations(),
            Err(CandidateMiss::Budget)
        );
    }
}
