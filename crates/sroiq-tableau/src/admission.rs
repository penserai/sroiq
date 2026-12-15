//! Unified process-wide CPU and memory admission across Rust and native work.
//!
//! Commercial server deployments cannot rely on reactive RSS polling or
//! native-only solver caps: concurrent requests across `ReasonerSession`,
//! `AlchReasoner`, profile saturations (`el`, `rl`, `ql`, `shif`), session
//! caches, and native PicoSAT candidate solvers must share explicit,
//! pre-admitted CPU concurrency permits and memory reservations.
//!
//! ## Design invariants
//!
//! 1. **Pre-admission, not RSS polling**: every reservation is checked and
//!    recorded *before* work proceeds, and released deterministically via RAII
//!    (`CpuPermit` and `MemoryReservation`).
//! 2. **Cross-language byte pool**: `AllocationDomain::Rust` and
//!    `AllocationDomain::Native` charge one shared `max_memory_bytes` ceiling
//!    while also exposing per-domain live and peak byte breakdowns in
//!    [`ProcessAdmissionStats`].
//! 3. **Reentrant per-thread CPU permits**: synchronous nested calls on an OS
//!    thread that already holds a live [`CpuPermit`] for the same
//!    [`ProcessAdmission`] reuse that thread's active slot without consuming a
//!    second permit or self-deadlocking, while still honoring cooperative
//!    [`CancellationToken`] checks. Distinct worker threads (including Rayon
//!    pool workers) acquire independent permits.
//! 4. **Separate CPU and memory waiter FIFOs**: CPU admission never blocks
//!    behind a memory waiter, and in-progress [`MemoryReservation::try_resize`]
//!    growths never block behind newly arriving memory waiters when capacity
//!    fits, guaranteeing forward progress without head-of-line deadlock.
//! 5. **Lock-free round-robin idle reclamation**: registered idle caches and
//!    retained native solvers are evicted outside the admission state lock so
//!    teardown can release reservations in a strict DAG lock order.

use crate::cancel::CancellationToken;
use smallvec::SmallVec;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::marker::PhantomData;
use std::num::NonZeroUsize;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, Weak};
use std::time::{Duration, Instant};

/// Upper clamp for configured process CPU permits.
pub const MAX_PROCESS_CPU_PERMITS: usize = 256;
/// Default aggregate memory ceiling (4 GiB) when `SROIQ_PROCESS_MEMORY_BYTES` is unset.
pub const DEFAULT_PROCESS_MEMORY_BYTES: usize = 4 * 1024 * 1024 * 1024;
/// Upper clamp for configured process memory bytes (64 GiB).
pub const MAX_PROCESS_MEMORY_BYTES_U64: u64 = 64 * 1024 * 1024 * 1024;
/// Default bounded FIFO wait window in milliseconds.
pub const DEFAULT_PROCESS_WAIT_MS: u64 = 25;
/// Upper clamp for configured FIFO wait window in milliseconds.
pub const MAX_PROCESS_WAIT_MS: u64 = 5_000;
/// Default maximum queued waiters per resource class.
pub const DEFAULT_PROCESS_MAX_WAITERS: usize = 256;
/// Upper clamp for configured waiter queue depth.
pub const MAX_PROCESS_WAITERS_CAP: usize = 4_096;

const WAIT_POLL_INTERVAL: Duration = Duration::from_millis(1);

#[cfg(test)]
const TEST_GLOBAL_CPU_PERMITS: usize = 1_024;
#[cfg(test)]
const TEST_GLOBAL_MEMORY_BYTES: usize = usize::MAX / 2;

static NEXT_AUTHORITY_ID: AtomicU64 = AtomicU64::new(1);

thread_local! {
    static HELD_CPU_AUTHORITIES: RefCell<SmallVec<[(u64, usize); 4]>> =
        const { RefCell::new(SmallVec::new_const()) };
}

/// Subsystem charging bytes against [`ProcessAdmission`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum AllocationDomain {
    /// Rust reasoning state: tableau arenas, profile saturations, and session caches.
    Rust,
    /// Native FFI solver state: retained and stateless PicoSAT instances.
    Native,
}

/// Reason [`ProcessAdmission`] declined a CPU permit or memory reservation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum AdmissionReject {
    /// No CPU execution permit became available within the configured policy.
    CpuExhausted,
    /// Requested bytes exceeded the process memory cap or timed out waiting.
    MemoryExhausted,
    /// Cooperative [`CancellationToken`] or caller deadline expired.
    Cancelled,
}

/// Configuration for a [`ProcessAdmission`] authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProcessAdmissionPolicy {
    pub max_cpu_permits: usize,
    pub max_memory_bytes: usize,
    pub wait_timeout: Duration,
    pub max_waiters: usize,
}

impl ProcessAdmissionPolicy {
    /// Construct a policy with explicit CPU and byte caps and default wait bounds.
    #[must_use]
    pub fn new(max_cpu_permits: usize, max_memory_bytes: usize) -> Self {
        let clamped_bytes = u64::try_from(max_memory_bytes)
            .unwrap_or(u64::MAX)
            .min(MAX_PROCESS_MEMORY_BYTES_U64);
        Self {
            max_cpu_permits: max_cpu_permits.min(MAX_PROCESS_CPU_PERMITS),
            max_memory_bytes: usize::try_from(clamped_bytes).unwrap_or(usize::MAX),
            wait_timeout: Duration::from_millis(DEFAULT_PROCESS_WAIT_MS),
            max_waiters: DEFAULT_PROCESS_MAX_WAITERS,
        }
    }

    /// Override the bounded FIFO wait duration (clamped to `MAX_PROCESS_WAIT_MS`).
    #[must_use]
    pub fn with_wait_timeout(mut self, timeout: Duration) -> Self {
        let max = Duration::from_millis(MAX_PROCESS_WAIT_MS);
        self.wait_timeout = timeout.min(max);
        self
    }

    /// Override the per-queue waiter cap (clamped to `MAX_PROCESS_WAITERS_CAP`).
    #[must_use]
    pub fn with_max_waiters(mut self, max_waiters: usize) -> Self {
        self.max_waiters = max_waiters.min(MAX_PROCESS_WAITERS_CAP);
        self
    }

    /// Read production process admission limits from environment variables.
    ///
    /// Recognized variables:
    /// - `SROIQ_PROCESS_CPU_PERMITS`
    /// - `SROIQ_PROCESS_MEMORY_BYTES`
    /// - `SROIQ_PROCESS_WAIT_MS`
    /// - `SROIQ_PROCESS_MAX_WAITERS`
    #[must_use]
    pub fn from_env() -> Self {
        Self::from_lookup(|name| std::env::var(name).ok())
    }

    pub(crate) fn from_lookup(mut lookup: impl FnMut(&str) -> Option<String>) -> Self {
        let default_cpus = std::thread::available_parallelism()
            .map(NonZeroUsize::get)
            .unwrap_or(8)
            .clamp(1, MAX_PROCESS_CPU_PERMITS);
        let max_cpu_permits = lookup("SROIQ_PROCESS_CPU_PERMITS")
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or(default_cpus)
            .min(MAX_PROCESS_CPU_PERMITS);
        let max_memory_bytes = lookup("SROIQ_PROCESS_MEMORY_BYTES")
            .and_then(|v| v.parse::<u64>().ok())
            .unwrap_or(DEFAULT_PROCESS_MEMORY_BYTES as u64)
            .min(MAX_PROCESS_MEMORY_BYTES_U64)
            .try_into()
            .unwrap_or(usize::MAX);
        let wait_ms = lookup("SROIQ_PROCESS_WAIT_MS")
            .and_then(|v| v.parse::<u64>().ok())
            .unwrap_or(DEFAULT_PROCESS_WAIT_MS)
            .min(MAX_PROCESS_WAIT_MS);
        let max_waiters = lookup("SROIQ_PROCESS_MAX_WAITERS")
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or(DEFAULT_PROCESS_MAX_WAITERS)
            .min(MAX_PROCESS_WAITERS_CAP);
        Self {
            max_cpu_permits,
            max_memory_bytes,
            wait_timeout: Duration::from_millis(wait_ms),
            max_waiters,
        }
    }
}

impl Default for ProcessAdmissionPolicy {
    fn default() -> Self {
        Self::from_env()
    }
}

/// Snapshot of aggregate CPU and memory admission counters.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ProcessAdmissionStats {
    pub max_cpu_permits: usize,
    pub max_memory_bytes: usize,
    pub wait_timeout_ms: u64,
    pub max_waiters: usize,
    pub active_cpu_permits: usize,
    pub peak_cpu_permits: usize,
    pub reserved_bytes: usize,
    pub peak_reserved_bytes: usize,
    pub rust_reserved_bytes: usize,
    pub peak_rust_reserved_bytes: usize,
    pub native_reserved_bytes: usize,
    pub peak_native_reserved_bytes: usize,
    pub cpu_waiting_requests: usize,
    pub memory_waiting_requests: usize,
    pub cpu_acquisitions: u64,
    pub reentrant_cpu_reuses: u64,
    pub memory_reservations: u64,
    pub cpu_rejections: u64,
    pub memory_rejections: u64,
    pub queued_waiters: u64,
    pub wait_admitted: u64,
    pub wait_timed_out: u64,
    pub wait_cancelled: u64,
    pub wait_queue_full: u64,
    pub wait_ns: u64,
    pub idle_reclaimed: u64,
}

/// Internal hook implemented by subsystems retaining evictable idle memory.
pub(crate) trait IdleReclaimer: Send + Sync + std::fmt::Debug {
    /// Evict at most one idle retained item and release its reservation.
    /// Called with no [`ProcessAdmission`] locks held.
    fn reclaim_one(&self) -> bool;
}

#[derive(Debug, Default)]
struct AdmissionState {
    active_cpu_permits: usize,
    peak_cpu_permits: usize,
    rust_bytes: usize,
    peak_rust_bytes: usize,
    native_bytes: usize,
    peak_native_bytes: usize,
    peak_total_bytes: usize,
    cpu_waiters: VecDeque<u64>,
    mem_waiters: VecDeque<u64>,
    next_waiter_id: u64,
    waiter_id_exhausted: bool,
    generation: u64,
    cpu_acquisitions: u64,
    memory_reservations: u64,
    cpu_rejections: u64,
    memory_rejections: u64,
    queued_waiters: u64,
    wait_admitted: u64,
    wait_timed_out: u64,
    wait_cancelled: u64,
    wait_queue_full: u64,
    wait_ns: u64,
}

impl AdmissionState {
    fn total_bytes(&self) -> usize {
        self.rust_bytes.saturating_add(self.native_bytes)
    }

    fn fits_memory(&self, delta: usize, limit: usize) -> bool {
        self.total_bytes()
            .checked_add(delta)
            .is_some_and(|next| next <= limit)
    }

    fn add_memory(&mut self, domain: AllocationDomain, delta: usize) {
        match domain {
            AllocationDomain::Rust => {
                self.rust_bytes += delta;
                self.peak_rust_bytes = self.peak_rust_bytes.max(self.rust_bytes);
            }
            AllocationDomain::Native => {
                self.native_bytes += delta;
                self.peak_native_bytes = self.peak_native_bytes.max(self.native_bytes);
            }
        }
        let total = self.total_bytes();
        self.peak_total_bytes = self.peak_total_bytes.max(total);
    }

    fn sub_memory(&mut self, domain: AllocationDomain, delta: usize) {
        match domain {
            AllocationDomain::Rust => {
                debug_assert!(self.rust_bytes >= delta);
                self.rust_bytes = self.rust_bytes.saturating_sub(delta);
            }
            AllocationDomain::Native => {
                debug_assert!(self.native_bytes >= delta);
                self.native_bytes = self.native_bytes.saturating_sub(delta);
            }
        }
    }

    fn note_change(&mut self) {
        self.generation = self.generation.wrapping_add(1);
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum QueueKind {
    Cpu,
    Memory,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum LeaveReason {
    TimedOut,
    Cancelled,
}

fn elapsed_ns(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX)
}

/// Shared process-wide CPU and memory admission authority.
#[derive(Debug)]
pub struct ProcessAdmission {
    id: u64,
    policy: ProcessAdmissionPolicy,
    state: Mutex<AdmissionState>,
    available: Condvar,
    reclaimers: Mutex<VecDeque<Weak<dyn IdleReclaimer>>>,
    idle_reclaimed: AtomicU64,
    reentrant_cpu_reuses: AtomicU64,
}

impl ProcessAdmission {
    /// Create an isolated [`ProcessAdmission`] authority with `policy`.
    #[must_use]
    pub fn new(policy: ProcessAdmissionPolicy) -> Arc<Self> {
        let id = NEXT_AUTHORITY_ID.fetch_add(1, Ordering::Relaxed);
        Arc::new(Self {
            id,
            policy,
            state: Mutex::new(AdmissionState::default()),
            available: Condvar::new(),
            reclaimers: Mutex::new(VecDeque::new()),
            idle_reclaimed: AtomicU64::new(0),
            reentrant_cpu_reuses: AtomicU64::new(0),
        })
    }

    /// Return the default process-wide singleton authority.
    #[must_use]
    pub fn global() -> Arc<Self> {
        static GLOBAL: OnceLock<Arc<ProcessAdmission>> = OnceLock::new();
        Arc::clone(GLOBAL.get_or_init(|| {
            #[cfg(test)]
            let policy = ProcessAdmissionPolicy {
                max_cpu_permits: TEST_GLOBAL_CPU_PERMITS,
                max_memory_bytes: TEST_GLOBAL_MEMORY_BYTES,
                wait_timeout: Duration::ZERO,
                max_waiters: DEFAULT_PROCESS_MAX_WAITERS,
            };
            #[cfg(not(test))]
            let policy = ProcessAdmissionPolicy::from_env();
            Self::new(policy)
        }))
    }

    /// Unique identifier for this authority instance.
    #[must_use]
    pub const fn id(&self) -> u64 {
        self.id
    }

    /// Configured admission policy.
    #[must_use]
    pub const fn policy(&self) -> ProcessAdmissionPolicy {
        self.policy
    }

    /// Snapshot current usage, peaks, and cumulative queue/rejection counters.
    #[must_use]
    pub fn stats(&self) -> ProcessAdmissionStats {
        let s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        ProcessAdmissionStats {
            max_cpu_permits: self.policy.max_cpu_permits,
            max_memory_bytes: self.policy.max_memory_bytes,
            wait_timeout_ms: u64::try_from(self.policy.wait_timeout.as_millis())
                .unwrap_or(u64::MAX),
            max_waiters: self.policy.max_waiters,
            active_cpu_permits: s.active_cpu_permits,
            peak_cpu_permits: s.peak_cpu_permits,
            reserved_bytes: s.total_bytes(),
            peak_reserved_bytes: s.peak_total_bytes,
            rust_reserved_bytes: s.rust_bytes,
            peak_rust_reserved_bytes: s.peak_rust_bytes,
            native_reserved_bytes: s.native_bytes,
            peak_native_reserved_bytes: s.peak_native_bytes,
            cpu_waiting_requests: s.cpu_waiters.len(),
            memory_waiting_requests: s.mem_waiters.len(),
            cpu_acquisitions: s.cpu_acquisitions,
            reentrant_cpu_reuses: self.reentrant_cpu_reuses.load(Ordering::Relaxed),
            memory_reservations: s.memory_reservations,
            cpu_rejections: s.cpu_rejections,
            memory_rejections: s.memory_rejections,
            queued_waiters: s.queued_waiters,
            wait_admitted: s.wait_admitted,
            wait_timed_out: s.wait_timed_out,
            wait_cancelled: s.wait_cancelled,
            wait_queue_full: s.wait_queue_full,
            wait_ns: s.wait_ns,
            idle_reclaimed: self.idle_reclaimed.load(Ordering::Relaxed),
        }
    }

    pub(crate) fn register_idle_reclaimer(&self, reclaimer: Weak<dyn IdleReclaimer>) {
        let mut reclaimers = self.reclaimers.lock().unwrap_or_else(|p| p.into_inner());
        reclaimers.retain(|entry| entry.strong_count() != 0);
        reclaimers.push_back(reclaimer);
    }

    /// Reclaim up to one idle retained item across registered pools/caches.
    pub(crate) fn reclaim_one_idle(&self) -> bool {
        let candidate_count = self
            .reclaimers
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .len();
        for _ in 0..candidate_count {
            let upgraded = {
                let mut reclaimers = self.reclaimers.lock().unwrap_or_else(|p| p.into_inner());
                let Some(weak) = reclaimers.pop_front() else {
                    return false;
                };
                let Some(strong) = weak.upgrade() else {
                    continue;
                };
                reclaimers.push_back(weak);
                strong
            };
            if upgraded.reclaim_one() {
                self.idle_reclaimed.fetch_add(1, Ordering::Relaxed);
                return true;
            }
        }
        false
    }

    /// Reclaim every currently evictable idle solver and cache entry.
    pub fn reclaim_all_idle(&self) -> usize {
        let mut total = 0usize;
        while self.reclaim_one_idle() {
            total += 1;
        }
        total
    }

    fn enqueue(&self, kind: QueueKind) -> Result<u64, ()> {
        let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        let queue_len = match kind {
            QueueKind::Cpu => s.cpu_waiters.len(),
            QueueKind::Memory => s.mem_waiters.len(),
        };
        if self.policy.wait_timeout.is_zero()
            || queue_len >= self.policy.max_waiters
            || s.waiter_id_exhausted
        {
            s.wait_queue_full = s.wait_queue_full.saturating_add(1);
            return Err(());
        }
        let id = s.next_waiter_id;
        let Some(next) = id.checked_add(1) else {
            s.waiter_id_exhausted = true;
            s.wait_queue_full = s.wait_queue_full.saturating_add(1);
            return Err(());
        };
        s.next_waiter_id = next;
        match kind {
            QueueKind::Cpu => s.cpu_waiters.push_back(id),
            QueueKind::Memory => s.mem_waiters.push_back(id),
        }
        s.queued_waiters = s.queued_waiters.saturating_add(1);
        s.note_change();
        drop(s);
        self.available.notify_all();
        Ok(id)
    }

    fn leave_waiter(&self, kind: QueueKind, id: u64, reason: LeaveReason, started: Instant) {
        let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        let queue = match kind {
            QueueKind::Cpu => &mut s.cpu_waiters,
            QueueKind::Memory => &mut s.mem_waiters,
        };
        if let Some(pos) = queue.iter().position(|queued| *queued == id) {
            queue.remove(pos);
        }
        match reason {
            LeaveReason::TimedOut => {
                s.wait_timed_out = s.wait_timed_out.saturating_add(1);
                match kind {
                    QueueKind::Cpu => s.cpu_rejections = s.cpu_rejections.saturating_add(1),
                    QueueKind::Memory => {
                        s.memory_rejections = s.memory_rejections.saturating_add(1);
                    }
                }
            }
            LeaveReason::Cancelled => {
                s.wait_cancelled = s.wait_cancelled.saturating_add(1);
            }
        }
        s.wait_ns = s.wait_ns.saturating_add(elapsed_ns(started));
        s.note_change();
        drop(s);
        self.available.notify_all();
    }

    fn wait_for_change(&self, observed: u64, duration: Duration) {
        if duration.is_zero() {
            return;
        }
        let s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        if s.generation != observed {
            return;
        }
        match self.available.wait_timeout(s, duration) {
            Ok((guard, _)) => drop(guard),
            Err(poisoned) => drop(poisoned.into_inner().0),
        }
    }

    /// Acquire a CPU execution permit for the current OS thread.
    pub fn admit_cpu(
        self: &Arc<Self>,
        token: Option<&CancellationToken>,
    ) -> Result<CpuPermit, AdmissionReject> {
        self.admit_cpu_until(token, None)
    }

    /// Acquire a CPU execution permit with an optional caller deadline.
    pub fn admit_cpu_until(
        self: &Arc<Self>,
        token: Option<&CancellationToken>,
        deadline: Option<Instant>,
    ) -> Result<CpuPermit, AdmissionReject> {
        if deadline.is_some_and(|limit| Instant::now() >= limit) {
            return Err(AdmissionReject::Cancelled);
        }
        let reentrant = HELD_CPU_AUTHORITIES.with(|held| {
            let mut held = held.borrow_mut();
            if let Some((_, depth)) = held.iter_mut().find(|(id, _)| *id == self.id)
                && *depth > 0
            {
                *depth += 1;
                return true;
            }
            false
        });
        if reentrant {
            self.reentrant_cpu_reuses.fetch_add(1, Ordering::Relaxed);
            return Ok(CpuPermit {
                authority: Arc::clone(self),
                owns_slot: false,
                _not_send: PhantomData,
            });
        }

        if self.policy.max_cpu_permits == 0 {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            s.cpu_rejections = s.cpu_rejections.saturating_add(1);
            return Err(AdmissionReject::CpuExhausted);
        }

        let mut waiter: Option<(u64, Instant)> = None;
        loop {
            if waiter.is_some() && check_cancelled_or_expired(token, deadline) {
                if let Some((id, started)) = waiter {
                    self.leave_waiter(QueueKind::Cpu, id, LeaveReason::Cancelled, started);
                }
                return Err(AdmissionReject::Cancelled);
            }
            if let Some((id, started)) = waiter
                && started.elapsed() >= self.policy.wait_timeout
            {
                self.leave_waiter(QueueKind::Cpu, id, LeaveReason::TimedOut, started);
                return Err(AdmissionReject::CpuExhausted);
            }

            let observed = {
                let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
                let eligible = waiter.map_or_else(
                    || s.cpu_waiters.is_empty(),
                    |(id, _)| s.cpu_waiters.front() == Some(&id),
                );
                if eligible && s.active_cpu_permits < self.policy.max_cpu_permits {
                    if let Some((id, started)) = waiter {
                        debug_assert_eq!(s.cpu_waiters.front(), Some(&id));
                        s.cpu_waiters.pop_front();
                        s.wait_admitted = s.wait_admitted.saturating_add(1);
                        s.wait_ns = s.wait_ns.saturating_add(elapsed_ns(started));
                    }
                    s.active_cpu_permits += 1;
                    s.peak_cpu_permits = s.peak_cpu_permits.max(s.active_cpu_permits);
                    s.cpu_acquisitions = s.cpu_acquisitions.saturating_add(1);
                    s.note_change();
                    drop(s);
                    self.available.notify_all();
                    HELD_CPU_AUTHORITIES.with(|held| {
                        let mut held = held.borrow_mut();
                        if let Some((_, depth)) = held.iter_mut().find(|(id, _)| *id == self.id) {
                            *depth += 1;
                        } else {
                            held.push((self.id, 1));
                        }
                    });
                    return Ok(CpuPermit {
                        authority: Arc::clone(self),
                        owns_slot: true,
                        _not_send: PhantomData,
                    });
                }
                s.generation
            };

            // Capacity is contended; check cooperative cancellation before queueing.
            if check_cancelled_or_expired(token, deadline) {
                if let Some((id, started)) = waiter {
                    self.leave_waiter(QueueKind::Cpu, id, LeaveReason::Cancelled, started);
                }
                return Err(AdmissionReject::Cancelled);
            }

            if waiter.is_none() {
                if !self.policy.wait_timeout.is_zero()
                    && let Ok(id) = self.enqueue(QueueKind::Cpu)
                {
                    waiter = Some((id, Instant::now()));
                    continue;
                }
                let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
                if s.cpu_waiters.is_empty() && s.active_cpu_permits < self.policy.max_cpu_permits {
                    s.active_cpu_permits += 1;
                    s.peak_cpu_permits = s.peak_cpu_permits.max(s.active_cpu_permits);
                    s.cpu_acquisitions = s.cpu_acquisitions.saturating_add(1);
                    s.note_change();
                    drop(s);
                    self.available.notify_all();
                    HELD_CPU_AUTHORITIES.with(|held| {
                        let mut held = held.borrow_mut();
                        if let Some((_, depth)) = held.iter_mut().find(|(id, _)| *id == self.id) {
                            *depth += 1;
                        } else {
                            held.push((self.id, 1));
                        }
                    });
                    return Ok(CpuPermit {
                        authority: Arc::clone(self),
                        owns_slot: true,
                        _not_send: PhantomData,
                    });
                }
                s.cpu_rejections = s.cpu_rejections.saturating_add(1);
                return Err(AdmissionReject::CpuExhausted);
            }

            let (_, started) = waiter.expect("waiter installed above");
            let remaining = max_wait_slice(started, self.policy.wait_timeout, deadline);
            self.wait_for_change(observed, WAIT_POLL_INTERVAL.min(remaining));
        }
    }

    /// Reserve `bytes` in `domain` against the shared process byte budget.
    pub fn reserve_memory(
        self: &Arc<Self>,
        domain: AllocationDomain,
        bytes: usize,
        token: Option<&CancellationToken>,
    ) -> Result<MemoryReservation, AdmissionReject> {
        self.reserve_memory_until(domain, bytes, token, None)
    }

    /// Reserve `bytes` in `domain` with an optional caller deadline.
    pub fn reserve_memory_until(
        self: &Arc<Self>,
        domain: AllocationDomain,
        bytes: usize,
        token: Option<&CancellationToken>,
        deadline: Option<Instant>,
    ) -> Result<MemoryReservation, AdmissionReject> {
        self.reserve_delta(domain, bytes, false, token, deadline)?;
        Ok(MemoryReservation {
            authority: Arc::clone(self),
            domain,
            bytes,
        })
    }

    /// Non-blocking immediate memory reservation for optional caches.
    ///
    /// Never waits in the FIFO queue, never evicts idle items, and never bumps
    /// required-work `memory_rejections` on a miss.
    pub(crate) fn try_reserve_memory_immediate(
        self: &Arc<Self>,
        domain: AllocationDomain,
        bytes: usize,
    ) -> Option<MemoryReservation> {
        if bytes == 0 {
            return Some(MemoryReservation {
                authority: Arc::clone(self),
                domain,
                bytes: 0,
            });
        }
        if bytes > self.policy.max_memory_bytes {
            return None;
        }
        let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        if !s.mem_waiters.is_empty() || !s.fits_memory(bytes, self.policy.max_memory_bytes) {
            return None;
        }
        s.add_memory(domain, bytes);
        s.memory_reservations = s.memory_reservations.saturating_add(1);
        s.note_change();
        drop(s);
        Some(MemoryReservation {
            authority: Arc::clone(self),
            domain,
            bytes,
        })
    }

    fn reserve_delta(
        &self,
        domain: AllocationDomain,
        delta: usize,
        in_progress_growth: bool,
        token: Option<&CancellationToken>,
        deadline: Option<Instant>,
    ) -> Result<(), AdmissionReject> {
        if deadline.is_some_and(|limit| Instant::now() >= limit) {
            return Err(AdmissionReject::Cancelled);
        }
        if delta == 0 {
            return Ok(());
        }
        if delta > self.policy.max_memory_bytes {
            let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
            s.memory_rejections = s.memory_rejections.saturating_add(1);
            return Err(AdmissionReject::MemoryExhausted);
        }

        let mut waiter: Option<(u64, Instant)> = None;
        loop {
            if waiter.is_some() && check_cancelled_or_expired(token, deadline) {
                if let Some((id, started)) = waiter {
                    self.leave_waiter(QueueKind::Memory, id, LeaveReason::Cancelled, started);
                }
                return Err(AdmissionReject::Cancelled);
            }
            if let Some((id, started)) = waiter
                && started.elapsed() >= self.policy.wait_timeout
            {
                self.leave_waiter(QueueKind::Memory, id, LeaveReason::TimedOut, started);
                return Err(AdmissionReject::MemoryExhausted);
            }

            let (fits, eligible, queue_blocked, observed) = {
                let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
                let fits = s.fits_memory(delta, self.policy.max_memory_bytes);
                let eligible = in_progress_growth
                    || waiter.map_or_else(
                        || s.mem_waiters.is_empty(),
                        |(id, _)| s.mem_waiters.front() == Some(&id),
                    );
                if eligible && fits {
                    let mut should_notify = false;
                    if let Some((id, started)) = waiter {
                        if let Some(pos) = s.mem_waiters.iter().position(|q| *q == id) {
                            s.mem_waiters.remove(pos);
                        }
                        s.wait_admitted = s.wait_admitted.saturating_add(1);
                        s.wait_ns = s.wait_ns.saturating_add(elapsed_ns(started));
                        should_notify = !s.mem_waiters.is_empty();
                    }
                    s.add_memory(domain, delta);
                    if !in_progress_growth {
                        s.memory_reservations = s.memory_reservations.saturating_add(1);
                    }
                    s.note_change();
                    drop(s);
                    if should_notify {
                        self.available.notify_all();
                    }
                    return Ok(());
                }
                (fits, eligible, !s.mem_waiters.is_empty(), s.generation)
            };

            if check_cancelled_or_expired(token, deadline) {
                if let Some((id, started)) = waiter {
                    self.leave_waiter(QueueKind::Memory, id, LeaveReason::Cancelled, started);
                }
                return Err(AdmissionReject::Cancelled);
            }

            // Reclaim idle retained solvers/caches outside the state lock.
            if !fits
                && (in_progress_growth
                    || (waiter.is_none() && !queue_blocked)
                    || (waiter.is_some() && eligible))
                && self.reclaim_one_idle()
            {
                continue;
            }

            if waiter.is_none() {
                if !self.policy.wait_timeout.is_zero()
                    && let Ok(id) = self.enqueue(QueueKind::Memory)
                {
                    waiter = Some((id, Instant::now()));
                    continue;
                }
                let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
                let can_take = (in_progress_growth || s.mem_waiters.is_empty())
                    && s.fits_memory(delta, self.policy.max_memory_bytes);
                if can_take {
                    s.add_memory(domain, delta);
                    if !in_progress_growth {
                        s.memory_reservations = s.memory_reservations.saturating_add(1);
                    }
                    s.note_change();
                    drop(s);
                    self.available.notify_all();
                    return Ok(());
                }
                s.memory_rejections = s.memory_rejections.saturating_add(1);
                return Err(AdmissionReject::MemoryExhausted);
            }

            let (_, started) = waiter.expect("waiter installed above");
            let remaining = max_wait_slice(started, self.policy.wait_timeout, deadline);
            self.wait_for_change(observed, WAIT_POLL_INTERVAL.min(remaining));
        }
    }

    fn release_memory(&self, domain: AllocationDomain, delta: usize) {
        if delta == 0 {
            return;
        }
        let mut s = self.state.lock().unwrap_or_else(|p| p.into_inner());
        s.sub_memory(domain, delta);
        s.note_change();
        drop(s);
        self.available.notify_all();
    }
}

fn check_cancelled_or_expired(
    token: Option<&CancellationToken>,
    deadline: Option<Instant>,
) -> bool {
    token.is_some_and(CancellationToken::is_cancelled)
        || deadline.is_some_and(|limit| Instant::now() >= limit)
}

fn max_wait_slice(started: Instant, wait_timeout: Duration, deadline: Option<Instant>) -> Duration {
    let policy_rem = wait_timeout.saturating_sub(started.elapsed());
    match deadline {
        Some(limit) => policy_rem.min(limit.saturating_duration_since(Instant::now())),
        None => policy_rem,
    }
}

/// Thread-bound RAII guard for an active CPU execution permit.
#[derive(Debug)]
pub struct CpuPermit {
    authority: Arc<ProcessAdmission>,
    owns_slot: bool,
    _not_send: PhantomData<Rc<()>>,
}

impl Drop for CpuPermit {
    fn drop(&mut self) {
        let authority_id = self.authority.id;
        HELD_CPU_AUTHORITIES.with(|held| {
            let mut held = held.borrow_mut();
            if let Some(pos) = held.iter().position(|(id, _)| *id == authority_id) {
                if held[pos].1 > 1 {
                    held[pos].1 -= 1;
                } else {
                    held.swap_remove(pos);
                }
            }
        });
        if self.owns_slot {
            let mut s = self
                .authority
                .state
                .lock()
                .unwrap_or_else(|p| p.into_inner());
            debug_assert!(s.active_cpu_permits > 0);
            s.active_cpu_permits = s.active_cpu_permits.saturating_sub(1);
            s.note_change();
            drop(s);
            self.authority.available.notify_all();
        }
    }
}

/// Thread-safe RAII reservation of bytes in [`ProcessAdmission`].
#[derive(Debug)]
pub struct MemoryReservation {
    authority: Arc<ProcessAdmission>,
    domain: AllocationDomain,
    bytes: usize,
}

impl MemoryReservation {
    /// Currently reserved byte count.
    #[must_use]
    pub const fn bytes(&self) -> usize {
        self.bytes
    }

    /// Allocation domain (`Rust` or `Native`) this reservation charges.
    #[must_use]
    pub const fn domain(&self) -> AllocationDomain {
        self.domain
    }

    /// Authority backing this reservation.
    #[must_use]
    pub const fn authority(&self) -> &Arc<ProcessAdmission> {
        &self.authority
    }

    /// Resize the reservation to `target_bytes`.
    ///
    /// Shrinking succeeds immediately and wakes queued waiters. Growing an
    /// active reservation charges only the positive delta; on failure, the
    /// existing reservation remains intact.
    pub fn try_resize(
        &mut self,
        target_bytes: usize,
        token: Option<&CancellationToken>,
    ) -> Result<(), AdmissionReject> {
        if target_bytes == self.bytes {
            return Ok(());
        }
        if target_bytes < self.bytes {
            let released = self.bytes - target_bytes;
            self.authority.release_memory(self.domain, released);
            self.bytes = target_bytes;
            return Ok(());
        }
        let delta = target_bytes - self.bytes;
        let in_progress = self.bytes > 0;
        self.authority
            .reserve_delta(self.domain, delta, in_progress, token, None)?;
        self.bytes = target_bytes;
        Ok(())
    }

    /// Shrink the reservation by up to `released_bytes`.
    pub fn shrink_by(&mut self, released_bytes: usize) {
        let actual = released_bytes.min(self.bytes);
        if actual > 0 {
            self.authority.release_memory(self.domain, actual);
            self.bytes -= actual;
        }
    }

    /// Non-blocking immediate growth for optional caches.
    pub(crate) fn try_grow_immediate(&mut self, delta: usize) -> bool {
        if delta == 0 {
            return true;
        }
        let Some(target) = self.bytes.checked_add(delta) else {
            return false;
        };
        if target > self.authority.policy.max_memory_bytes {
            return false;
        }
        let mut s = self
            .authority
            .state
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        if !s.fits_memory(delta, self.authority.policy.max_memory_bytes) {
            return false;
        }
        s.add_memory(self.domain, delta);
        s.note_change();
        drop(s);
        self.bytes = target;
        true
    }
}

impl Drop for MemoryReservation {
    fn drop(&mut self) {
        if self.bytes > 0 {
            self.authority.release_memory(self.domain, self.bytes);
            self.bytes = 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Barrier, mpsc};

    #[derive(Debug, Default)]
    struct DummyIdlePool {
        items: Mutex<Vec<MemoryReservation>>,
    }

    impl IdleReclaimer for DummyIdlePool {
        fn reclaim_one(&self) -> bool {
            let popped = self.items.lock().unwrap().pop();
            popped.is_some()
        }
    }

    #[test]
    fn policy_lookup_uses_defaults_and_clamps_extremes() {
        let defaults = ProcessAdmissionPolicy::from_lookup(|_| None);
        assert!(
            defaults.max_cpu_permits >= 1 && defaults.max_cpu_permits <= MAX_PROCESS_CPU_PERMITS
        );
        assert_eq!(defaults.max_memory_bytes, DEFAULT_PROCESS_MEMORY_BYTES);
        assert_eq!(
            defaults.wait_timeout,
            Duration::from_millis(DEFAULT_PROCESS_WAIT_MS)
        );
        assert_eq!(defaults.max_waiters, DEFAULT_PROCESS_MAX_WAITERS);

        let zeroed = ProcessAdmissionPolicy::from_lookup(|_| Some("0".to_owned()));
        assert_eq!(zeroed.max_cpu_permits, 0);
        assert_eq!(zeroed.max_memory_bytes, 0);
        assert_eq!(zeroed.wait_timeout, Duration::ZERO);
        assert_eq!(zeroed.max_waiters, 0);

        let clamped = ProcessAdmissionPolicy::from_lookup(|_| Some(u64::MAX.to_string()));
        assert_eq!(clamped.max_cpu_permits, MAX_PROCESS_CPU_PERMITS);
        assert_eq!(
            u64::try_from(clamped.max_memory_bytes).unwrap_or(u64::MAX),
            MAX_PROCESS_MEMORY_BYTES_U64
        );
        assert_eq!(
            clamped.wait_timeout,
            Duration::from_millis(MAX_PROCESS_WAIT_MS)
        );
        assert_eq!(clamped.max_waiters, MAX_PROCESS_WAITERS_CAP);
    }

    #[test]
    fn reentrant_cpu_permit_reuses_same_thread_slot_while_blocking_other_threads() {
        let policy = ProcessAdmissionPolicy::new(1, 1024 * 1024).with_wait_timeout(Duration::ZERO);
        let admission = ProcessAdmission::new(policy);

        let outer = admission.admit_cpu(None).unwrap();
        let inner = admission.admit_cpu(None).unwrap();
        assert_eq!(admission.stats().active_cpu_permits, 1);
        assert_eq!(admission.stats().reentrant_cpu_reuses, 1);

        let contender = Arc::clone(&admission);
        let other = std::thread::spawn(move || contender.admit_cpu(None).is_ok())
            .join()
            .unwrap();
        assert!(!other);
        assert_eq!(admission.stats().cpu_rejections, 1);

        drop(inner);
        assert_eq!(admission.stats().active_cpu_permits, 1);
        drop(outer);
        assert_eq!(admission.stats().active_cpu_permits, 0);
    }

    #[test]
    fn unified_memory_pool_accounts_rust_and_native_and_reclaims_idle_items() {
        let policy = ProcessAdmissionPolicy::new(4, 1_000).with_wait_timeout(Duration::ZERO);
        let admission = ProcessAdmission::new(policy);

        let idle_pool = Arc::new(DummyIdlePool::default());
        admission.register_idle_reclaimer(Arc::downgrade(&idle_pool) as Weak<dyn IdleReclaimer>);

        let native_idle = admission
            .reserve_memory(AllocationDomain::Native, 600, None)
            .unwrap();
        idle_pool.items.lock().unwrap().push(native_idle);

        let mut rust_live = admission
            .reserve_memory(AllocationDomain::Rust, 300, None)
            .unwrap();
        let snap = admission.stats();
        assert_eq!(snap.reserved_bytes, 900);
        assert_eq!(snap.native_reserved_bytes, 600);
        assert_eq!(snap.rust_reserved_bytes, 300);

        // Growing Rust to 700 requires reclaiming the 600-byte idle Native item.
        rust_live.try_resize(700, None).unwrap();
        let after = admission.stats();
        assert_eq!(after.idle_reclaimed, 1);
        assert_eq!(after.native_reserved_bytes, 0);
        assert_eq!(after.rust_reserved_bytes, 700);
        assert_eq!(after.peak_reserved_bytes, 900);
        drop(rust_live);
        assert_eq!(admission.stats().reserved_bytes, 0);
    }

    #[test]
    fn cpu_waiters_admit_in_fifo_order_and_honor_cancellation() {
        let policy = ProcessAdmissionPolicy::new(1, 4096)
            .with_wait_timeout(Duration::from_secs(2))
            .with_max_waiters(8);
        let admission = ProcessAdmission::new(policy);
        let holder = admission.admit_cpu(None).unwrap();

        let cancel_first = CancellationToken::new();
        let (tx, rx) = mpsc::channel();
        let ready = Arc::new(Barrier::new(2));

        let t1 = {
            let admission = Arc::clone(&admission);
            let cancel = cancel_first.clone();
            let tx = tx.clone();
            let ready = Arc::clone(&ready);
            std::thread::spawn(move || {
                ready.wait();
                let res = admission.admit_cpu(Some(&cancel)).map(|_| ());
                tx.send((1, res)).unwrap();
            })
        };
        ready.wait();
        let deadline = Instant::now() + Duration::from_secs(2);
        while admission.stats().cpu_waiting_requests < 1 {
            assert!(Instant::now() < deadline);
            std::thread::yield_now();
        }

        let t2 = {
            let admission = Arc::clone(&admission);
            std::thread::spawn(move || {
                let res = admission.admit_cpu(None).map(|_| ());
                tx.send((2, res)).unwrap();
            })
        };
        while admission.stats().cpu_waiting_requests < 2 {
            assert!(Instant::now() < deadline);
            std::thread::yield_now();
        }

        cancel_first.cancel();
        assert_eq!(
            rx.recv_timeout(Duration::from_secs(2)).unwrap(),
            (1, Err(AdmissionReject::Cancelled))
        );
        drop(holder);
        assert_eq!(
            rx.recv_timeout(Duration::from_secs(2)).unwrap(),
            (2, Ok(()))
        );
        t1.join().unwrap();
        t2.join().unwrap();

        let stats = admission.stats();
        assert_eq!(stats.active_cpu_permits, 0);
        assert_eq!(stats.queued_waiters, 2);
        assert_eq!(stats.wait_cancelled, 1);
        assert_eq!(stats.wait_admitted, 1);
    }
}
