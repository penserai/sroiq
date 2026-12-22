//! Bounded exact-program execution owners. The pool lock never covers solving.
use super::{Budget, CandidateMiss, ModelQuery, ModelWitness, PreparedCandidate, sat};
use sroiq_syntax::Ontology;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, Weak};
use std::time::{Duration, Instant};

const OWNERS: usize = 8;
// Eight 256 MiB native attempts across base + prefix-specialized carriers so
// prefix retained solvers never evict base-carrier learned state.
const BYTES: usize = 2 * 1024 * 1024 * 1024;

// Independent sessions previously each received the full lineage allowance,
// which made aggregate native memory unbounded in a multi-tenant process. Keep
// the narrow per-lineage cap above and add one process authority for every
// retained and stateless candidate solver. Admission failure is an optimization
// miss; the complete tableau remains available to callers.
const DEFAULT_PROCESS_OWNERS: usize = 12;
const MAX_PROCESS_OWNERS: usize = 64;
const DEFAULT_PROCESS_BYTES: usize = 3 * 1024 * 1024 * 1024;
const MAX_PROCESS_BYTES_U64: u64 = 16 * 1024 * 1024 * 1024;
const DEFAULT_PROCESS_WAIT_MS: u64 = 10;
const MAX_PROCESS_WAIT_MS: u64 = 1_000;
const MAX_PROCESS_WAITERS: usize = 256;
const PROCESS_WAIT_POLL: Duration = Duration::from_millis(1);
const MAX_GUARDED_SLOTS: usize = sat::MAX_RETAINED_ASSUMPTIONS;
const MAX_GUARDED_PRIVATE_VARIABLES: usize = 32_768;
// Unit tests execute unrelated pools concurrently. Tests that exercise the
// process boundary inject a private production-sized authority below.
#[cfg(test)]
const PROCESS_OWNERS: usize = 1_024;
#[cfg(test)]
const PROCESS_BYTES: usize = usize::MAX;

#[derive(Debug, Default)]
struct Usage {
    owners: usize,
    bytes: usize,
    peak_owners: usize,
    peak_bytes: usize,
    busy: u64,
    waiters: VecDeque<u64>,
    next_waiter: u64,
    wait_id_exhausted: bool,
    generation: u64,
    queued: u64,
    wait_admitted: u64,
    wait_timed_out: u64,
    wait_cancelled: u64,
    wait_budget_exhausted: u64,
    wait_lineage_busy: u64,
    wait_queue_full: u64,
    wait_ns: u64,
}
#[derive(Debug)]
struct Admission {
    owners: usize,
    bytes: usize,
    usage: Mutex<Usage>,
    available: Condvar,
    wait: Duration,
    idle_pools: Mutex<VecDeque<IdlePool>>,
    idle_evicted: AtomicU64,
}
impl Admission {
    fn new(owners: usize, bytes: usize) -> Self {
        Self::with_wait(owners, bytes, Duration::ZERO)
    }

    fn with_wait(owners: usize, bytes: usize, wait: Duration) -> Self {
        Self {
            owners,
            bytes,
            usage: Mutex::new(Usage::default()),
            available: Condvar::new(),
            wait,
            idle_pools: Mutex::new(VecDeque::new()),
            idle_evicted: AtomicU64::new(0),
        }
    }

    fn register_idle_pool(&self, state: &Arc<Mutex<State>>, counts: &Arc<Counts>) {
        let mut pools = self.idle_pools.lock().unwrap_or_else(|p| p.into_inner());
        // Session churn must not turn the process registry into an unbounded
        // list of dead weak entries when admission pressure is otherwise low.
        pools.retain(|pool| pool.state.strong_count() != 0);
        pools.push_back(IdlePool {
            state: Arc::downgrade(state),
            counts: Arc::downgrade(counts),
        });
    }

    fn fits(&self, usage: &Usage, bytes: usize) -> bool {
        usage.owners < self.owners
            && usage
                .bytes
                .checked_add(bytes)
                .is_some_and(|total| total <= self.bytes)
    }

    fn reserve(&self, usage: &mut Usage, bytes: usize) {
        debug_assert!(self.fits(usage, bytes));
        usage.owners += 1;
        usage.bytes += bytes;
        usage.peak_owners = usage.peak_owners.max(usage.owners);
        usage.peak_bytes = usage.peak_bytes.max(usage.bytes);
    }

    fn note_change(&self, usage: &mut Usage) {
        usage.generation = usage.generation.wrapping_add(1);
    }

    fn enqueue(&self) -> Result<u64, ()> {
        let mut usage = self.usage.lock().unwrap_or_else(|p| p.into_inner());
        if self.wait.is_zero()
            || usage.waiters.len() >= MAX_PROCESS_WAITERS
            || usage.wait_id_exhausted
        {
            usage.wait_queue_full = usage.wait_queue_full.saturating_add(1);
            return Err(());
        }
        let id = usage.next_waiter;
        let Some(next) = id.checked_add(1) else {
            usage.wait_id_exhausted = true;
            usage.wait_queue_full = usage.wait_queue_full.saturating_add(1);
            return Err(());
        };
        usage.next_waiter = next;
        usage.waiters.push_back(id);
        usage.queued = usage.queued.saturating_add(1);
        self.note_change(&mut usage);
        drop(usage);
        self.available.notify_all();
        Ok(id)
    }

    fn leave_waiter(&self, id: u64, outcome: WaitOutcome, started: Instant) {
        let mut usage = self.usage.lock().unwrap_or_else(|p| p.into_inner());
        let position = usage.waiters.iter().position(|queued| *queued == id);
        debug_assert!(position.is_some(), "departing waiter must still be queued");
        if let Some(position) = position {
            usage.waiters.remove(position);
        }
        match outcome {
            WaitOutcome::TimedOut => {
                usage.wait_timed_out = usage.wait_timed_out.saturating_add(1);
                usage.busy = usage.busy.saturating_add(1);
            }
            WaitOutcome::Cancelled => {
                usage.wait_cancelled = usage.wait_cancelled.saturating_add(1);
            }
            WaitOutcome::Budget => {
                usage.wait_budget_exhausted = usage.wait_budget_exhausted.saturating_add(1);
            }
            WaitOutcome::LineageBusy => {
                usage.wait_lineage_busy = usage.wait_lineage_busy.saturating_add(1);
            }
        }
        usage.wait_ns = usage.wait_ns.saturating_add(elapsed_ns(started));
        self.note_change(&mut usage);
        drop(usage);
        self.available.notify_all();
    }

    fn wait_for_change(&self, observed: u64, duration: Duration) {
        let usage = self.usage.lock().unwrap_or_else(|p| p.into_inner());
        if usage.generation != observed {
            return;
        }
        match self.available.wait_timeout(usage, duration) {
            Ok((usage, _)) => drop(usage),
            Err(poisoned) => drop(poisoned.into_inner().0),
        }
    }

    /// Reclaim one retained but unused solver in round-robin pool order.
    ///
    /// Callers hold neither admission authority while entering this method.
    /// The execution is removed under its pool lock and destroyed afterwards,
    /// so ticket teardown can safely acquire lineage then process authority.
    fn evict_idle_owner(&self) -> bool {
        let victim = {
            let mut pools = self.idle_pools.lock().unwrap_or_else(|p| p.into_inner());
            let candidates = pools.len();
            let mut victim = None;
            for _ in 0..candidates {
                let Some(pool) = pools.pop_front() else {
                    break;
                };
                let Some(state) = pool.state.upgrade() else {
                    continue;
                };
                let execution = state.lock().unwrap_or_else(|p| p.into_inner()).idle.pop();
                let counts = pool.counts.upgrade();
                pools.push_back(pool);
                if let Some(execution) = execution {
                    victim = Some((execution, counts));
                    break;
                }
            }
            victim
        };
        let Some((victim, counts)) = victim else {
            return false;
        };
        if let Some(counts) = counts {
            counts.evicted.fetch_add(1, Ordering::Relaxed);
        }
        drop(victim);
        self.idle_evicted.fetch_add(1, Ordering::Relaxed);
        true
    }
}

#[derive(Clone, Copy, Debug)]
enum WaitOutcome {
    TimedOut,
    Cancelled,
    Budget,
    LineageBusy,
}

fn elapsed_ns(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX)
}

#[derive(Debug)]
struct IdlePool {
    state: Weak<Mutex<State>>,
    counts: Weak<Counts>,
}

#[derive(Debug)]
struct NativeIdleReclaimer {
    state: Weak<Mutex<State>>,
    counts: Weak<Counts>,
}

impl crate::admission::IdleReclaimer for NativeIdleReclaimer {
    fn reclaim_one(&self) -> bool {
        let Some(state) = self.state.upgrade() else {
            return false;
        };
        let evicted = state.lock().unwrap_or_else(|p| p.into_inner()).idle.pop();
        let Some(evicted) = evicted else {
            return false;
        };
        if let Some(counts) = self.counts.upgrade() {
            counts.evicted.fetch_add(1, Ordering::Relaxed);
        }
        drop(evicted);
        true
    }
}

fn map_shared_reject(
    reject: crate::admission::AdmissionReject,
    requested_bytes: usize,
    max_bytes: usize,
    budget: Option<&Budget<'_>>,
) -> CandidateMiss {
    match reject {
        crate::admission::AdmissionReject::Cancelled => {
            if budget.is_some_and(|b| {
                b.token()
                    .is_some_and(crate::CancellationToken::is_cancelled)
            }) {
                CandidateMiss::Cancelled
            } else {
                CandidateMiss::Budget
            }
        }
        crate::admission::AdmissionReject::MemoryExhausted => {
            if requested_bytes > max_bytes {
                CandidateMiss::Budget
            } else {
                CandidateMiss::SolverUnknown
            }
        }
        crate::admission::AdmissionReject::CpuExhausted => CandidateMiss::SolverUnknown,
    }
}

fn configured_process_limits(
    mut value: impl FnMut(&str) -> Option<String>,
) -> (usize, usize, Duration) {
    let owners = value("SROIQ_NATIVE_PROCESS_OWNERS")
        .and_then(|value| value.parse().ok())
        .unwrap_or(DEFAULT_PROCESS_OWNERS)
        .min(MAX_PROCESS_OWNERS);
    let bytes = value("SROIQ_NATIVE_PROCESS_BYTES")
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(DEFAULT_PROCESS_BYTES as u64)
        .min(MAX_PROCESS_BYTES_U64)
        .try_into()
        .unwrap_or(usize::MAX);
    let wait = Duration::from_millis(
        value("SROIQ_NATIVE_PROCESS_WAIT_MS")
            .and_then(|value| value.parse().ok())
            .unwrap_or(DEFAULT_PROCESS_WAIT_MS)
            .min(MAX_PROCESS_WAIT_MS),
    );
    (owners, bytes, wait)
}

fn process_admission() -> Arc<Admission> {
    static PROCESS: OnceLock<Arc<Admission>> = OnceLock::new();
    Arc::clone(PROCESS.get_or_init(|| {
        #[cfg(test)]
        let limits = (PROCESS_OWNERS, PROCESS_BYTES);
        #[cfg(not(test))]
        let limits = configured_process_limits(|name| std::env::var(name).ok());
        #[cfg(test)]
        let limits = (limits.0, limits.1, Duration::ZERO);
        Arc::new(Admission::with_wait(limits.0, limits.1, limits.2))
    }))
}

#[derive(Debug)]
pub(crate) struct Ticket {
    admission: Option<Arc<Admission>>,
    process: Arc<Admission>,
    bytes: usize,
    // Dropped after `Drop::drop` releases `admission` and `process`.
    shared: Option<crate::admission::MemoryReservation>,
}
impl Drop for Ticket {
    fn drop(&mut self) {
        if let Some(admission) = &self.admission {
            // All multi-authority operations use lineage then process order.
            let mut lineage = admission.usage.lock().unwrap_or_else(|p| p.into_inner());
            let mut process = self.process.usage.lock().unwrap_or_else(|p| p.into_inner());
            debug_assert!(lineage.owners > 0 && lineage.bytes >= self.bytes);
            debug_assert!(process.owners > 0 && process.bytes >= self.bytes);
            lineage.owners -= 1;
            lineage.bytes -= self.bytes;
            process.owners -= 1;
            process.bytes -= self.bytes;
            self.process.note_change(&mut process);
            drop(process);
            drop(lineage);
            self.process.available.notify_all();
        } else {
            let mut process = self.process.usage.lock().unwrap_or_else(|p| p.into_inner());
            debug_assert!(process.owners > 0 && process.bytes >= self.bytes);
            process.owners -= 1;
            process.bytes -= self.bytes;
            self.process.note_change(&mut process);
            drop(process);
            self.process.available.notify_all();
        }
    }
}

/// Reserve the aggregate authority for a direct stateless solve that has no
/// session lineage. This closes the low-level API path around `NativePool`.
pub(super) fn admit_process(bytes: usize, budget: &Budget<'_>) -> Result<Ticket, CandidateMiss> {
    let shared_authority = crate::admission::ProcessAdmission::global();
    let max_bytes = shared_authority.policy().max_memory_bytes;
    let shared = shared_authority
        .reserve_memory_until(
            crate::admission::AllocationDomain::Native,
            bytes,
            budget.token(),
            Some(budget.deadline()),
        )
        .map_err(|r| map_shared_reject(r, bytes, max_bytes, Some(budget)))?;
    let mut ticket = admit_process_with_budget(process_admission(), bytes, budget)?;
    ticket.shared = Some(shared);
    Ok(ticket)
}

pub(super) fn admit_global_cpu(
    budget: &Budget<'_>,
) -> Result<crate::admission::CpuPermit, CandidateMiss> {
    let shared_authority = crate::admission::ProcessAdmission::global();
    let max_bytes = shared_authority.policy().max_memory_bytes;
    shared_authority
        .admit_cpu_until(budget.token(), Some(budget.deadline()))
        .map_err(|r| map_shared_reject(r, 0, max_bytes, Some(budget)))
}

#[cfg(test)]
fn admit_process_with(process: Arc<Admission>, bytes: usize) -> Result<Ticket, CandidateMiss> {
    admit_process_impl(process, bytes, None)
}

fn admit_process_with_budget(
    process: Arc<Admission>,
    bytes: usize,
    budget: &Budget<'_>,
) -> Result<Ticket, CandidateMiss> {
    admit_process_impl(process, bytes, Some(budget))
}

fn admit_process_impl(
    process: Arc<Admission>,
    bytes: usize,
    budget: Option<&Budget<'_>>,
) -> Result<Ticket, CandidateMiss> {
    if bytes > process.bytes {
        return Err(CandidateMiss::Budget);
    }
    let mut waiter: Option<(u64, Instant)> = None;
    loop {
        if let Some((id, started)) = waiter {
            if let Some(budget) = budget {
                if let Err(miss) = budget.check() {
                    let outcome = if miss == CandidateMiss::Cancelled {
                        WaitOutcome::Cancelled
                    } else {
                        WaitOutcome::Budget
                    };
                    process.leave_waiter(id, outcome, started);
                    return Err(miss);
                }
            }
            if started.elapsed() >= process.wait {
                process.leave_waiter(id, WaitOutcome::TimedOut, started);
                return Err(CandidateMiss::SolverUnknown);
            }
        }
        let mut usage = process.usage.lock().unwrap_or_else(|p| p.into_inner());
        let queue_eligible = waiter.map_or_else(
            || usage.waiters.is_empty(),
            |(id, _)| usage.waiters.front() == Some(&id),
        );
        if queue_eligible && process.fits(&usage, bytes) {
            if let Some((id, started)) = waiter {
                debug_assert_eq!(usage.waiters.front(), Some(&id));
                usage.waiters.pop_front();
                usage.wait_admitted = usage.wait_admitted.saturating_add(1);
                usage.wait_ns = usage.wait_ns.saturating_add(elapsed_ns(started));
                process.note_change(&mut usage);
            }
            process.reserve(&mut usage, bytes);
            drop(usage);
            process.available.notify_all();
            return Ok(Ticket {
                admission: None,
                process,
                bytes,
                shared: None,
            });
        }
        let observed = usage.generation;
        let queue_blocked = !usage.waiters.is_empty();
        let process_fits = process.fits(&usage, bytes);
        drop(usage);

        if waiter.is_none() && !queue_blocked && process.evict_idle_owner() {
            continue;
        }
        if waiter.is_some() && queue_eligible && !process_fits && process.evict_idle_owner() {
            continue;
        }

        if waiter.is_none() {
            if budget.is_some() && !process.wait.is_zero() {
                match process.enqueue() {
                    Ok(id) => {
                        waiter = Some((id, Instant::now()));
                        continue;
                    }
                    Err(()) => {
                        let mut usage = process.usage.lock().unwrap_or_else(|p| p.into_inner());
                        usage.busy = usage.busy.saturating_add(1);
                        return Err(CandidateMiss::SolverUnknown);
                    }
                }
            }
            let mut usage = process.usage.lock().unwrap_or_else(|p| p.into_inner());
            // An active owner may have returned while the idle registry was
            // scanned. Linearize one final admission check with the busy verdict.
            if usage.waiters.is_empty() && process.fits(&usage, bytes) {
                process.reserve(&mut usage, bytes);
                drop(usage);
                return Ok(Ticket {
                    admission: None,
                    process,
                    bytes,
                    shared: None,
                });
            }
            usage.busy = usage.busy.saturating_add(1);
            return Err(CandidateMiss::SolverUnknown);
        }

        let (_, started) = waiter.unwrap();
        let remaining = process.wait.saturating_sub(started.elapsed());
        process.wait_for_change(observed, PROCESS_WAIT_POLL.min(remaining));
    }
}
#[derive(Debug)]
struct Execution {
    // Solver drops before its byte reservation is released.
    solver: sat::RetainedSolver,
    _ticket: Ticket,
    program: Arc<PreparedCandidate>,
    guards: [i32; MAX_GUARDED_SLOTS],
    slots: usize,
    variables: usize,
    clauses: usize,
    literals: usize,
}
impl Execution {
    fn witness(
        &mut self,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> (Result<ModelWitness, CandidateMiss>, bool) {
        let (base_vars, base_clauses, base_literals) = self.program.base_shape();
        if let Ok((assumptions, n)) = self.program.cell_assumptions(query) {
            let result = (|| {
                self.program.check_native_request(source, budget)?;
                let solving = Instant::now();
                let assignment = self.solver.solve_overlay(
                    self.program.base_clauses(),
                    base_vars,
                    &[],
                    base_vars,
                    &assumptions[..n],
                    budget,
                )?;
                self.program.accept_native_assignment(
                    source,
                    query,
                    &assignment,
                    base_vars,
                    base_clauses,
                    solving.elapsed(),
                    budget,
                )
            })();
            return (result, false);
        }
        let next_bound = self
            .variables
            .checked_sub(base_vars)
            .and_then(|n| n.checked_add(self.program.stats().objects))
            .and_then(|n| n.checked_add(2));
        let rebuilt = self.slots == MAX_GUARDED_SLOTS
            || next_bound.is_none_or(|n| n > MAX_GUARDED_PRIVATE_VARIABLES);
        if rebuilt {
            self.solver = sat::RetainedSolver::default();
            self.slots = 0;
            self.variables = base_vars;
            self.clauses = base_clauses;
            self.literals = base_literals;
        }
        let result = (|| {
            self.program.check_native_request(source, budget)?;
            let overlay = self.program.guarded_overlay(
                self.variables,
                self.clauses,
                self.literals,
                query,
                budget,
            )?;
            if overlay
                .variables
                .checked_sub(base_vars)
                .is_none_or(|n| n > MAX_GUARDED_PRIVATE_VARIABLES)
            {
                return Err(CandidateMiss::Budget);
            }
            let mut assumptions = [0i32; MAX_GUARDED_SLOTS];
            for (out, &guard) in assumptions.iter_mut().zip(&self.guards[..self.slots]) {
                *out = -guard;
            }
            assumptions[self.slots] = overlay.guard;
            let solving = Instant::now();
            let answer = self.solver.solve_overlay(
                self.program.base_clauses(),
                base_vars,
                &overlay.flat,
                overlay.variables,
                &assumptions[..=self.slots],
                budget,
            );
            // Commit private IDs on BOTH SAT and finite UNSAT. A poisoned owner
            // is discarded, so a partially appended overlay can never be reused.
            if self.solver.is_live() {
                self.guards[self.slots] = overlay.guard;
                self.slots += 1;
                self.variables = overlay.variables;
                self.clauses = overlay.clauses;
                self.literals = overlay.literals;
            }
            let assignment = answer?;
            self.program.accept_native_assignment(
                source,
                query,
                &assignment,
                self.variables,
                self.clauses,
                solving.elapsed(),
                budget,
            )
        })();
        (result, rebuilt)
    }
}

#[derive(Debug)]
struct State {
    source_epoch: Option<u64>,
    program_epoch: u64,
    program: Option<Arc<PreparedCandidate>>,
    prefix_program: Option<Arc<PreparedCandidate>>,
    prefix2_program: Option<Arc<PreparedCandidate>>,
    idle: Vec<Execution>,
}
impl State {
    fn matches_program(&self, program: &Arc<PreparedCandidate>) -> bool {
        self.program
            .as_ref()
            .is_some_and(|p| Arc::ptr_eq(p, program))
            || self
                .prefix_program
                .as_ref()
                .is_some_and(|p| Arc::ptr_eq(p, program))
            || self
                .prefix2_program
                .as_ref()
                .is_some_and(|p| Arc::ptr_eq(p, program))
    }
}
impl Default for State {
    fn default() -> Self {
        Self {
            source_epoch: Some(0),
            program_epoch: 0,
            program: None,
            prefix_program: None,
            prefix2_program: None,
            idle: Vec::new(),
        }
    }
}

/// Fixed-size lineage diagnostics. Owners and reservations are aggregate;
/// idle owners belong to the current source pool. All three are instantaneous.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct NativeReuseStats {
    pub created: u64,
    pub reused: u64,
    pub solves: u64,
    pub witnesses: u64,
    pub bounded_unsat: u64,
    pub discarded: u64,
    pub busy: u64,
    /// Aggregate admission misses across all sessions and direct solves.
    pub process_busy: u64,
    /// Retained idle owners reclaimed across independent session lineages.
    pub process_idle_evicted: u64,
    /// Requests currently waiting in the bounded process FIFO.
    pub process_waiting: usize,
    /// Frozen per-request process admission wait bound in milliseconds.
    pub process_wait_limit_ms: u64,
    /// Maximum requests retained by the process admission FIFO.
    pub process_waiter_limit: usize,
    pub process_queued: u64,
    pub process_wait_admitted: u64,
    pub process_wait_timed_out: u64,
    pub process_wait_cancelled: u64,
    pub process_wait_budget_exhausted: u64,
    pub process_wait_lineage_busy: u64,
    pub process_wait_queue_full: u64,
    pub process_wait_ns: u64,
    pub stale: u64,
    pub evicted: u64,
    pub rebuilt: u64,
    pub owners: usize,
    pub reserved_bytes: usize,
    /// Native owners across all independent sessions in this process.
    pub process_owners: usize,
    /// Native allocator bytes reserved across all independent sessions.
    pub process_reserved_bytes: usize,
    pub process_peak_owners: usize,
    pub process_peak_reserved_bytes: usize,
    pub process_owner_limit: usize,
    pub process_byte_limit: usize,
    pub idle: usize,
}
#[derive(Debug, Default)]
struct Counts {
    created: AtomicU64,
    reused: AtomicU64,
    solves: AtomicU64,
    witnesses: AtomicU64,
    bounded_unsat: AtomicU64,
    discarded: AtomicU64,
    busy: AtomicU64,
    stale: AtomicU64,
    evicted: AtomicU64,
    rebuilt: AtomicU64,
}
#[derive(Debug)]
pub(crate) struct NativePool {
    admission: Arc<Admission>,
    process: Arc<Admission>,
    shared_process: Arc<crate::admission::ProcessAdmission>,
    state: Arc<Mutex<State>>,
    available: Arc<Condvar>,
    counts: Arc<Counts>,
    _reclaimer: Arc<dyn crate::admission::IdleReclaimer>,
}
impl Default for NativePool {
    fn default() -> Self {
        Self::with_all_authorities(
            Arc::new(Admission::new(OWNERS, BYTES)),
            process_admission(),
            crate::admission::ProcessAdmission::global(),
        )
    }
}
impl NativePool {
    pub(crate) fn with_shared_admission(
        shared_process: Arc<crate::admission::ProcessAdmission>,
    ) -> Self {
        Self::with_all_authorities(
            Arc::new(Admission::new(OWNERS, BYTES)),
            process_admission(),
            shared_process,
        )
    }

    pub(crate) fn admit_cpu(
        &self,
        budget: &Budget<'_>,
    ) -> Result<crate::admission::CpuPermit, CandidateMiss> {
        let max_bytes = self.shared_process.policy().max_memory_bytes;
        self.shared_process
            .admit_cpu_until(budget.token(), Some(budget.deadline()))
            .map_err(|r| map_shared_reject(r, 0, max_bytes, Some(budget)))
    }

    #[cfg(test)]
    fn with_authorities(admission: Arc<Admission>, process: Arc<Admission>) -> Self {
        Self::with_all_authorities(
            admission,
            process,
            crate::admission::ProcessAdmission::global(),
        )
    }

    fn with_all_authorities(
        admission: Arc<Admission>,
        process: Arc<Admission>,
        shared_process: Arc<crate::admission::ProcessAdmission>,
    ) -> Self {
        let state = Arc::new(Mutex::new(State::default()));
        let counts = Arc::new(Counts::default());
        process.register_idle_pool(&state, &counts);
        let reclaimer: Arc<dyn crate::admission::IdleReclaimer> = Arc::new(NativeIdleReclaimer {
            state: Arc::downgrade(&state),
            counts: Arc::downgrade(&counts),
        });
        shared_process.register_idle_reclaimer(Arc::downgrade(&reclaimer));
        Self {
            admission,
            process,
            shared_process,
            state,
            available: Arc::new(Condvar::new()),
            counts,
            _reclaimer: reclaimer,
        }
    }

    /// A fresh source owns its program and lease epochs. Only reservation
    /// admission and cumulative diagnostics belong to the session lineage.
    /// Release old idle owners before admitting the new source; active owners
    /// keep their tickets and are discarded on return by the lease epoch.
    pub(crate) fn fork_source(&self) -> Self {
        self.release_idle();
        let source_epoch = self
            .state
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .source_epoch;
        let state = Arc::new(Mutex::new(State {
            source_epoch,
            ..State::default()
        }));
        self.process.register_idle_pool(&state, &self.counts);
        let reclaimer: Arc<dyn crate::admission::IdleReclaimer> = Arc::new(NativeIdleReclaimer {
            state: Arc::downgrade(&state),
            counts: Arc::downgrade(&self.counts),
        });
        self.shared_process
            .register_idle_reclaimer(Arc::downgrade(&reclaimer));
        Self {
            admission: Arc::clone(&self.admission),
            process: Arc::clone(&self.process),
            shared_process: Arc::clone(&self.shared_process),
            state,
            available: Arc::new(Condvar::new()),
            counts: Arc::clone(&self.counts),
            _reclaimer: reclaimer,
        }
    }

    #[cfg(test)]
    pub(crate) fn shares_admission(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.admission, &other.admission)
    }
    #[cfg(test)]
    fn with_process_admission(process: Arc<Admission>) -> Self {
        Self::with_authorities(Arc::new(Admission::new(OWNERS, BYTES)), process)
    }
    #[cfg(test)]
    fn shares_process_admission(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.process, &other.process)
    }
    /// Reset this source pool across edits/policy changes. A new source pool
    /// shares admission, but cannot change another pool's epochs or program.
    /// Checked epoch exhaustion permanently disables reuse in its descendants.
    pub(crate) fn reset(&self) -> u64 {
        let (old, epoch) = {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            s.source_epoch = s.source_epoch.and_then(|n| n.checked_add(1));
            s.program = None;
            s.prefix_program = None;
            s.prefix2_program = None;
            (
                std::mem::take(&mut s.idle),
                s.source_epoch.unwrap_or(u64::MAX),
            )
        };
        drop(old);
        self.available.notify_all();
        epoch
    }
    /// Release idle learned state without dropping the immutable program.
    /// Advancing the lease epoch also discards older active owners on return.
    pub(crate) fn release_idle(&self) -> usize {
        let old = {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            if let Some(next) = s.program_epoch.checked_add(1) {
                s.program_epoch = next;
            } else {
                s.source_epoch = None;
                s.program = None;
                s.prefix_program = None;
                s.prefix2_program = None;
            }
            std::mem::take(&mut s.idle)
        };
        let count = old.len();
        self.counts
            .evicted
            .fetch_add(count as u64, Ordering::Relaxed);
        drop(old); // Ledger destruction holds neither pool nor admission lock.
        self.available.notify_all();
        count
    }
    pub(crate) fn install(&self, epoch: u64, program: Option<Arc<PreparedCandidate>>) {
        let old = {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            if s.source_epoch != Some(epoch) {
                return;
            }
            if s.program
                .as_ref()
                .zip(program.as_ref())
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
            {
                return;
            }
            if let Some(next) = s.program_epoch.checked_add(1) {
                s.program_epoch = next;
                s.program = program;
            } else {
                s.source_epoch = None;
                s.program = None;
                s.prefix_program = None;
                s.prefix2_program = None;
            }
            std::mem::take(&mut s.idle)
        };
        drop(old);
        self.available.notify_all();
    }
    pub(crate) fn install_prefix(&self, epoch: u64, program: Option<Arc<PreparedCandidate>>) {
        let old = {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            if s.source_epoch != Some(epoch) {
                return;
            }
            if s.prefix_program
                .as_ref()
                .zip(program.as_ref())
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
            {
                return;
            }
            if let Some(next) = s.program_epoch.checked_add(1) {
                s.program_epoch = next;
                s.prefix_program = program;
            } else {
                s.source_epoch = None;
                s.program = None;
                s.prefix_program = None;
                s.prefix2_program = None;
            }
            let mut evicted = Vec::new();
            let mut i = 0;
            while i < s.idle.len() {
                if s.matches_program(&s.idle[i].program) {
                    i += 1;
                } else {
                    evicted.push(s.idle.swap_remove(i));
                }
            }
            evicted
        };
        drop(old);
        self.available.notify_all();
    }
    pub(crate) fn install_prefix2(&self, epoch: u64, program: Option<Arc<PreparedCandidate>>) {
        let old = {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            if s.source_epoch != Some(epoch) {
                return;
            }
            if s.prefix2_program
                .as_ref()
                .zip(program.as_ref())
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
            {
                return;
            }
            if let Some(next) = s.program_epoch.checked_add(1) {
                s.program_epoch = next;
                s.prefix2_program = program;
            } else {
                s.source_epoch = None;
                s.program = None;
                s.prefix_program = None;
                s.prefix2_program = None;
            }
            let mut evicted = Vec::new();
            let mut i = 0;
            while i < s.idle.len() {
                if s.matches_program(&s.idle[i].program) {
                    i += 1;
                } else {
                    evicted.push(s.idle.swap_remove(i));
                }
            }
            evicted
        };
        drop(old);
        self.available.notify_all();
    }
    // Every stateless fallback uses this same owner/byte admission. Evict idle
    // owners when necessary. Ticket Drop occurs after native ledger destruction.
    #[cfg(test)]
    pub(crate) fn admit(&self, bytes: usize) -> Result<Ticket, CandidateMiss> {
        self.admit_stateless_impl(bytes, true, None)
    }
    fn admit_with_budget(
        &self,
        bytes: usize,
        budget: &Budget<'_>,
    ) -> Result<Ticket, CandidateMiss> {
        self.admit_stateless_impl(bytes, true, Some(budget))
    }
    #[cfg(test)]
    pub(crate) fn admit_stateless(
        &self,
        bytes: usize,
        evict_idle: bool,
    ) -> Result<Ticket, CandidateMiss> {
        self.admit_stateless_impl(bytes, evict_idle, None)
    }
    pub(crate) fn admit_stateless_with_budget(
        &self,
        bytes: usize,
        evict_idle: bool,
        budget: &Budget<'_>,
    ) -> Result<Ticket, CandidateMiss> {
        self.admit_stateless_impl(bytes, evict_idle, Some(budget))
    }
    fn admit_stateless_impl(
        &self,
        bytes: usize,
        evict_idle: bool,
        budget: Option<&Budget<'_>>,
    ) -> Result<Ticket, CandidateMiss> {
        let shared_max = self.shared_process.policy().max_memory_bytes;
        if bytes > self.admission.bytes || bytes > self.process.bytes || bytes > shared_max {
            return Err(CandidateMiss::Budget);
        }
        let shared = match self.shared_process.reserve_memory_until(
            crate::admission::AllocationDomain::Native,
            bytes,
            budget.and_then(Budget::token),
            budget.map(Budget::deadline),
        ) {
            Ok(reservation) => reservation,
            Err(reject) => {
                let miss = map_shared_reject(reject, bytes, shared_max, budget);
                if miss == CandidateMiss::SolverUnknown {
                    self.counts.busy.fetch_add(1, Ordering::Relaxed);
                }
                return Err(miss);
            }
        };
        let mut waiter: Option<(u64, Instant)> = None;
        loop {
            if let Some((id, started)) = waiter {
                if let Some(budget) = budget {
                    if let Err(miss) = budget.check() {
                        let outcome = if miss == CandidateMiss::Cancelled {
                            WaitOutcome::Cancelled
                        } else {
                            WaitOutcome::Budget
                        };
                        self.process.leave_waiter(id, outcome, started);
                        return Err(miss);
                    }
                }
                if started.elapsed() >= self.process.wait {
                    self.process
                        .leave_waiter(id, WaitOutcome::TimedOut, started);
                    self.counts.busy.fetch_add(1, Ordering::Relaxed);
                    return Err(CandidateMiss::SolverUnknown);
                }
            }

            let (lineage_fits, process_fits, queue_eligible, queue_blocked, observed) = {
                // Keep the same lock order as Ticket::drop and snapshot.
                let mut lineage = self
                    .admission
                    .usage
                    .lock()
                    .unwrap_or_else(|p| p.into_inner());
                let mut process = self.process.usage.lock().unwrap_or_else(|p| p.into_inner());
                let lineage_fits = self.admission.fits(&lineage, bytes);
                let process_fits = self.process.fits(&process, bytes);
                let queue_eligible = waiter.map_or_else(
                    || process.waiters.is_empty(),
                    |(id, _)| process.waiters.front() == Some(&id),
                );
                if queue_eligible && lineage_fits && process_fits {
                    if let Some((id, started)) = waiter {
                        debug_assert_eq!(process.waiters.front(), Some(&id));
                        process.waiters.pop_front();
                        process.wait_admitted = process.wait_admitted.saturating_add(1);
                        process.wait_ns = process.wait_ns.saturating_add(elapsed_ns(started));
                        self.process.note_change(&mut process);
                    }
                    self.admission.reserve(&mut lineage, bytes);
                    self.process.reserve(&mut process, bytes);
                    drop(process);
                    drop(lineage);
                    self.process.available.notify_all();
                    return Ok(Ticket {
                        admission: Some(Arc::clone(&self.admission)),
                        process: Arc::clone(&self.process),
                        bytes,
                        shared: Some(shared),
                    });
                }
                (
                    lineage_fits,
                    process_fits,
                    queue_eligible,
                    !process.waiters.is_empty(),
                    process.generation,
                )
            };

            if !lineage_fits {
                if waiter.is_none() && evict_idle {
                    let evicted = self
                        .state
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .idle
                        .pop();
                    if let Some(evicted) = evicted {
                        self.counts.evicted.fetch_add(1, Ordering::Relaxed);
                        drop(evicted);
                        continue;
                    }
                }
                if let Some((id, started)) = waiter {
                    self.process
                        .leave_waiter(id, WaitOutcome::LineageBusy, started);
                }
                self.counts.busy.fetch_add(1, Ordering::Relaxed);
                return Err(CandidateMiss::SolverUnknown);
            }

            if waiter.is_some()
                && queue_eligible
                && !process_fits
                && self.process.evict_idle_owner()
            {
                continue;
            }

            if waiter.is_none() {
                // Queue fairness alone must not discard a retained solver. An
                // idle lineage owner is useful to reclaim only when its ticket
                // is part of the process-capacity shortfall.
                if evict_idle && !process_fits {
                    let evicted = self
                        .state
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .idle
                        .pop();
                    if let Some(evicted) = evicted {
                        self.counts.evicted.fetch_add(1, Ordering::Relaxed);
                        drop(evicted);
                        continue;
                    }
                }
                if !process_fits && !queue_blocked && self.process.evict_idle_owner() {
                    continue;
                }

                if budget.is_some() && !self.process.wait.is_zero() {
                    match self.process.enqueue() {
                        Ok(id) => {
                            waiter = Some((id, Instant::now()));
                            continue;
                        }
                        Err(()) => {
                            let mut process =
                                self.process.usage.lock().unwrap_or_else(|p| p.into_inner());
                            process.busy = process.busy.saturating_add(1);
                            self.counts.busy.fetch_add(1, Ordering::Relaxed);
                            return Err(CandidateMiss::SolverUnknown);
                        }
                    }
                }
                self.counts.busy.fetch_add(1, Ordering::Relaxed);
                if !process_fits {
                    let mut process = self.process.usage.lock().unwrap_or_else(|p| p.into_inner());
                    process.busy = process.busy.saturating_add(1);
                }
                return Err(CandidateMiss::SolverUnknown);
            }

            let (_, started) = waiter.unwrap();
            let remaining = self.process.wait.saturating_sub(started.elapsed());
            self.process
                .wait_for_change(observed, PROCESS_WAIT_POLL.min(remaining));
        }
    }
    pub(crate) fn witness(
        &self,
        epoch: u64,
        program: &Arc<PreparedCandidate>,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<ModelWitness, CandidateMiss> {
        budget.check()?;
        // Validate the original owner and syntax before any native reservation.
        program.check_native_request(source, budget)?;
        program.native_query_supported(query)?;
        let _cpu = self.admit_cpu(budget)?;
        let (key, mut execution) = self.lease(epoch, program, budget)?;
        self.counts.solves.fetch_add(1, Ordering::Relaxed);
        let (result, rebuilt) = execution.witness(source, query, budget);
        if rebuilt {
            self.counts.rebuilt.fetch_add(1, Ordering::Relaxed);
        }
        let retain = execution.solver.is_live()
            && matches!(&result, Ok(_) | Err(CandidateMiss::BoundedUnsat));
        match &result {
            Ok(_) => {
                self.counts.witnesses.fetch_add(1, Ordering::Relaxed);
            }
            Err(CandidateMiss::BoundedUnsat) => {
                self.counts.bounded_unsat.fetch_add(1, Ordering::Relaxed);
            }
            _ => {
                self.counts.discarded.fetch_add(1, Ordering::Relaxed);
            }
        }
        if retain {
            self.recycle(key, execution);
        } else {
            drop(execution);
            self.available.notify_one();
        }
        result
    }
    fn lease(
        &self,
        epoch: u64,
        program: &Arc<PreparedCandidate>,
        budget: &Budget<'_>,
    ) -> Result<((u64, u64), Execution), CandidateMiss> {
        loop {
            budget.check()?;
            let (key, execution, has_idle) = {
                let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
                if s.source_epoch != Some(epoch) || !s.matches_program(program) {
                    self.counts.stale.fetch_add(1, Ordering::Relaxed);
                    return Err(CandidateMiss::Unsupported);
                }
                let found = s
                    .idle
                    .iter()
                    .position(|e| {
                        Arc::ptr_eq(&e.program, program)
                            && e._ticket.bytes == budget.limits.sat_bytes
                    })
                    .map(|i| s.idle.swap_remove(i));
                ((epoch, s.program_epoch), found, !s.idle.is_empty())
            };
            if let Some(execution) = execution {
                self.counts.reused.fetch_add(1, Ordering::Relaxed);
                return Ok((key, execution));
            }
            let lineage_full = {
                let usage = self
                    .admission
                    .usage
                    .lock()
                    .unwrap_or_else(|p| p.into_inner());
                !self.admission.fits(&usage, budget.limits.sat_bytes)
            };
            if lineage_full && !has_idle {
                self.wait_for_lineage(epoch, program)?;
                continue;
            }
            match self.admit_with_budget(budget.limits.sat_bytes, budget) {
                Ok(ticket) => {
                    self.counts.created.fetch_add(1, Ordering::Relaxed);
                    return Ok((
                        key,
                        Execution {
                            solver: sat::RetainedSolver::default(),
                            _ticket: ticket,
                            program: Arc::clone(program),
                            guards: [0; MAX_GUARDED_SLOTS],
                            slots: 0,
                            variables: program.base_shape().0,
                            clauses: program.base_shape().1,
                            literals: program.base_shape().2,
                        },
                    ));
                }
                Err(CandidateMiss::SolverUnknown) => {
                    // The process authority has its own bounded FIFO. If this
                    // lineage alone is full, wait for one of its two owners to
                    // be recycled or discarded instead of converting ordinary
                    // parallelism into an inconclusive reasoning result.
                    let lineage_full = {
                        let usage = self
                            .admission
                            .usage
                            .lock()
                            .unwrap_or_else(|p| p.into_inner());
                        !self.admission.fits(&usage, budget.limits.sat_bytes)
                    };
                    if !lineage_full {
                        return Err(CandidateMiss::SolverUnknown);
                    }
                    self.wait_for_lineage(epoch, program)?;
                }
                Err(miss) => return Err(miss),
            }
        }
    }
    fn wait_for_lineage(
        &self,
        epoch: u64,
        program: &Arc<PreparedCandidate>,
    ) -> Result<(), CandidateMiss> {
        let state = self.state.lock().unwrap_or_else(|p| p.into_inner());
        if state.source_epoch != Some(epoch) || !state.matches_program(program) {
            self.counts.stale.fetch_add(1, Ordering::Relaxed);
            return Err(CandidateMiss::Unsupported);
        }
        match self.available.wait_timeout(state, PROCESS_WAIT_POLL) {
            Ok((state, _)) => drop(state),
            Err(poisoned) => drop(poisoned.into_inner().0),
        }
        Ok(())
    }
    fn recycle(&self, key: (u64, u64), execution: Execution) {
        let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        let is_prefix = s
            .prefix_program
            .as_ref()
            .is_some_and(|p| Arc::ptr_eq(p, &execution.program))
            || s.prefix2_program
                .as_ref()
                .is_some_and(|p| Arc::ptr_eq(p, &execution.program));
        let prefix_idle = if is_prefix {
            s.idle
                .iter()
                .filter(|e| Arc::ptr_eq(&e.program, &execution.program))
                .count()
        } else {
            0
        };
        if s.source_epoch == Some(key.0)
            && s.program_epoch == key.1
            && s.matches_program(&execution.program)
            && s.idle.len() < OWNERS
        {
            if !is_prefix || prefix_idle < 6 {
                s.idle.push(execution);
            }
        } else {
            self.counts.stale.fetch_add(1, Ordering::Relaxed);
        }
        drop(s);
        self.available.notify_one();
    }
    pub(crate) fn snapshot(&self) -> NativeReuseStats {
        // Same lock order as all other multi-lock operations: state, lineage,
        // process. Ticket teardown never needs state.
        let s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        let u = self
            .admission
            .usage
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        let process = self.process.usage.lock().unwrap_or_else(|p| p.into_inner());
        let c = &self.counts;
        NativeReuseStats {
            created: c.created.load(Ordering::Relaxed),
            reused: c.reused.load(Ordering::Relaxed),
            solves: c.solves.load(Ordering::Relaxed),
            witnesses: c.witnesses.load(Ordering::Relaxed),
            bounded_unsat: c.bounded_unsat.load(Ordering::Relaxed),
            discarded: c.discarded.load(Ordering::Relaxed),
            busy: c.busy.load(Ordering::Relaxed),
            process_busy: process.busy,
            process_idle_evicted: self.process.idle_evicted.load(Ordering::Relaxed),
            process_waiting: process.waiters.len(),
            process_wait_limit_ms: u64::try_from(self.process.wait.as_millis()).unwrap_or(u64::MAX),
            process_waiter_limit: MAX_PROCESS_WAITERS,
            process_queued: process.queued,
            process_wait_admitted: process.wait_admitted,
            process_wait_timed_out: process.wait_timed_out,
            process_wait_cancelled: process.wait_cancelled,
            process_wait_budget_exhausted: process.wait_budget_exhausted,
            process_wait_lineage_busy: process.wait_lineage_busy,
            process_wait_queue_full: process.wait_queue_full,
            process_wait_ns: process.wait_ns,
            stale: c.stale.load(Ordering::Relaxed),
            evicted: c.evicted.load(Ordering::Relaxed),
            rebuilt: c.rebuilt.load(Ordering::Relaxed),
            owners: u.owners,
            reserved_bytes: u.bytes,
            process_owners: process.owners,
            process_reserved_bytes: process.bytes,
            process_peak_owners: process.peak_owners,
            process_peak_reserved_bytes: process.peak_bytes,
            process_owner_limit: self.process.owners,
            process_byte_limit: self.process.bytes,
            idle: s.idle.len(),
        }
    }
}

#[cfg(test)]
mod tests;
