//! Fixed-size cumulative phase attribution. Timers record failed exits too.
//! These spans are disjoint within a Budget. They are elapsed time, not CPU
//! time or memory measurements; different query workers may overlap.
use std::cell::Cell;
use std::time::Instant;

pub(crate) const PHASES: usize = 11;

#[derive(Clone, Copy)]
pub(crate) enum Phase {
    Program = 0,
    Overlay = 1,
    SatInput = 2,
    NativeLoad = 3,
    NativeSearch = 4,
    NativeExtract = 5,
    NativeTeardown = 6,
    ModelExtract = 7,
    Validation = 8,
    QueryCheck = 9,
    Packing = 10,
}

/// Cumulative elapsed nanoseconds inside conditioned candidate attempts.
/// Includes unsuccessful attempts. Source preparation includes clause reduction
/// and prefix specialization. Native load includes initialization and root
/// propagation during clause insertion; search includes propagation in SAT.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CandidateCosts {
    pub program_ns: u64,
    pub overlay_ns: u64,
    pub sat_input_ns: u64,
    pub native_load_ns: u64,
    pub native_search_ns: u64,
    pub native_extract_ns: u64,
    pub native_teardown_ns: u64,
    pub model_extract_ns: u64,
    pub validation_ns: u64,
    pub query_check_ns: u64,
    pub packing_ns: u64,
}

impl CandidateCosts {
    pub(crate) fn from_array(ns: [u64; PHASES]) -> Self {
        Self {
            program_ns: ns[0],
            overlay_ns: ns[1],
            sat_input_ns: ns[2],
            native_load_ns: ns[3],
            native_search_ns: ns[4],
            native_extract_ns: ns[5],
            native_teardown_ns: ns[6],
            model_extract_ns: ns[7],
            validation_ns: ns[8],
            query_check_ns: ns[9],
            packing_ns: ns[10],
        }
    }

    pub fn total_ns(self) -> u64 {
        [
            self.program_ns,
            self.overlay_ns,
            self.sat_input_ns,
            self.native_load_ns,
            self.native_search_ns,
            self.native_extract_ns,
            self.native_teardown_ns,
            self.model_extract_ns,
            self.validation_ns,
            self.query_check_ns,
            self.packing_ns,
        ]
        .into_iter()
        .fold(0, u64::saturating_add)
    }
}

pub(crate) struct PhaseTimer<'a> {
    slot: &'a Cell<u64>,
    started: Instant,
}
impl<'a> PhaseTimer<'a> {
    pub(crate) fn new(slot: &'a Cell<u64>) -> Self {
        Self {
            slot,
            started: Instant::now(),
        }
    }
}
impl Drop for PhaseTimer<'_> {
    fn drop(&mut self) {
        let ns = self.started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64;
        self.slot.set(self.slot.get().saturating_add(ns));
    }
}
