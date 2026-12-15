//! Shared immutable payload storage for the tableau work agenda.
//!
//! Branch search needs an exact copy of the pending firing sequence at every
//! choice point. The former `VecDeque<Firing>` representation deep-cloned all
//! firing payloads for each snapshot. `Agenda` keeps the same FIFO semantics
//! while sharing immutable payloads through `Arc`; consuming an entry moves it
//! when uniquely owned and clones only that selected payload when a live
//! snapshot or reasoner fork still references it.

use crate::matcher::Firing;
use std::iter::FusedIterator;
use std::ops::Index;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_AGENDA_OWNER: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AgendaCheckpoint {
    owner: u64,
    epoch: u64,
    serial: u64,
    journal_offset: usize,
    arena_watermark: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AgendaCheckpointError {
    OwnerExhausted,
    SerialExhausted,
    ForeignOwner,
    StaleEpoch,
    Released,
    NotYoungest,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct EntryHandle {
    slot: usize,
    generation: u64,
}

/// A selection belongs to its originating agenda and must be consumed there.
/// Generation checks reject entries that have been removed and reused.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AgendaSelection {
    owner: u64,
    selection_epoch: u64,
    entry: EntryHandle,
}

#[derive(Clone, Debug)]
struct AgendaEntry {
    payload: Option<Arc<Firing>>,
    previous: Option<EntryHandle>,
    next: Option<EntryHandle>,
    generation: u64,
    live: bool,
    retirement_listed: bool,
}

#[derive(Clone, Copy, Debug)]
enum AgendaUndo {
    Remove(EntryHandle),
    Relink {
        entry: EntryHandle,
        previous: Option<EntryHandle>,
        next: Option<EntryHandle>,
    },
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct AgendaMetrics {
    pub(crate) mutations: u64,
    pub(crate) journal_entries_recorded: u64,
    pub(crate) journal_undo_operations: u64,
    pub(crate) checkpoints_created: u64,
    pub(crate) checkpoints_restored: u64,
    pub(crate) checkpoints_released: u64,
    pub(crate) reclamation_candidates_examined: u64,
    pub(crate) max_live_entries: u64,
    pub(crate) max_retained_entries: u64,
    pub(crate) max_retained_payload_bytes: u64,
    pub(crate) max_journal_entries: u64,
    pub(crate) max_active_checkpoints: u64,
    pub(crate) max_arena_slots: u64,
}

/// FIFO matcher agenda with shareable immutable firing payloads.
#[derive(Clone, Debug)]
pub(crate) struct Agenda {
    entries: Vec<AgendaEntry>,
    free: Vec<usize>,
    retired: Vec<EntryHandle>,
    head: Option<EntryHandle>,
    tail: Option<EntryHandle>,
    // Each prefix before these cursors has no item of the corresponding
    // stable priority (0 or 1). No payloads or branch history are copied.
    priority_cursors: [Option<EntryHandle>; 2],
    selection_epoch: u64,
    len: usize,
    retained_entries: usize,
    retained_records: usize,
    retained_payload_bytes: usize,
    owner: u64,
    epoch: u64,
    next_serial: u64,
    checkpoints: Vec<AgendaCheckpoint>,
    journal: Vec<AgendaUndo>,
    metrics: AgendaMetrics,
}

impl Default for Agenda {
    fn default() -> Self {
        Self::with_capacity(0)
    }
}

impl Agenda {
    #[must_use]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            free: Vec::new(),
            retired: Vec::new(),
            head: None,
            tail: None,
            priority_cursors: [None; 2],
            selection_epoch: 0,
            len: 0,
            retained_entries: 0,
            retained_records: 0,
            retained_payload_bytes: 0,
            owner: NEXT_AGENDA_OWNER.fetch_add(1, Ordering::Relaxed),
            epoch: 0,
            next_serial: 0,
            checkpoints: Vec::new(),
            journal: Vec::new(),
            metrics: AgendaMetrics::default(),
        }
    }

    #[must_use]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[must_use]
    pub(crate) fn retained_payload_bytes(&self) -> usize {
        self.retained_payload_bytes
    }

    /// Logical records in distinct payloads retained by the live queue or a
    /// rollback checkpoint. Nested checkpoints share these payloads and must
    /// not multiply this count as snapshot copies do.
    #[must_use]
    pub(crate) fn retained_record_count(&self) -> usize {
        self.retained_records
    }

    #[must_use]
    pub(crate) fn journal_len(&self) -> usize {
        self.journal.len()
    }

    #[must_use]
    pub(crate) fn has_checkpoints(&self) -> bool {
        !self.checkpoints.is_empty()
    }

    pub(crate) fn push_back(&mut self, firing: Firing) {
        let entry = self.allocate(Arc::new(firing));
        self.link_between(entry, self.tail, None);
        self.record_insert(entry);
        self.record_mutation();
    }

    pub(crate) fn push_front(&mut self, firing: Firing) {
        let entry = self.allocate(Arc::new(firing));
        self.link_between(entry, None, self.head);
        self.record_insert(entry);
        self.record_mutation();
    }

    #[cfg(test)]
    pub(crate) fn pop_front(&mut self) -> Option<Firing> {
        self.pop_front_profiled().map(|(firing, _)| firing)
    }

    pub(crate) fn pop_front_profiled(&mut self) -> Option<(Firing, bool)> {
        self.unlink_profiled(self.head?)
    }

    #[cfg(test)]
    pub(crate) fn remove(&mut self, position: usize) -> Option<Firing> {
        self.remove_profiled(position).map(|(firing, _)| firing)
    }

    #[cfg(test)]
    pub(crate) fn remove_profiled(&mut self, position: usize) -> Option<(Firing, bool)> {
        let entry = self.entry_at(position)?;
        self.unlink_profiled(entry)
    }

    /// Select the first item of the smallest priority without removing it.
    /// `priority` must return 0, 1 or 2 and remain fixed for every immutable
    /// firing throughout this agenda's lifetime (including snapshots).
    /// Cancellation leaves the queue intact and retains only scan progress.
    pub(crate) fn select_by_stable_priority(
        &mut self,
        mut priority: impl FnMut(&Firing) -> u8,
        mut admit: impl FnMut() -> bool,
    ) -> Option<AgendaSelection> {
        for wanted in 0..2 {
            while let Some(entry) = self.priority_cursors[wanted] {
                if !admit() {
                    return None;
                }
                let actual = priority(self.payload(entry));
                debug_assert!(actual <= 2);
                if usize::from(actual) == wanted {
                    return Some(AgendaSelection {
                        owner: self.owner,
                        selection_epoch: self.selection_epoch,
                        entry,
                    });
                }
                let next = self.entry(entry).next;
                self.priority_cursors[wanted] = next;
                // The priority-zero scan can also reject priority-two items
                // for the other cursor, avoiding a second scan of that prefix.
                if wanted == 0 && actual == 2 && self.priority_cursors[1] == Some(entry) {
                    self.priority_cursors[1] = next;
                }
            }
        }
        self.head.map(|entry| AgendaSelection {
            owner: self.owner,
            selection_epoch: self.selection_epoch,
            entry,
        })
    }

    pub(crate) fn selected(&self, selection: AgendaSelection) -> Option<&Firing> {
        if self.owner == 0
            || selection.owner != self.owner
            || selection.selection_epoch != self.selection_epoch
        {
            return None;
        }
        let entry = self.entries.get(selection.entry.slot)?;
        (entry.live && entry.generation == selection.entry.generation)
            .then_some(entry.payload.as_deref())
            .flatten()
    }

    pub(crate) fn remove_selected_profiled(
        &mut self,
        selection: AgendaSelection,
    ) -> Option<(Firing, bool)> {
        self.selected(selection)?;
        self.unlink_profiled(selection.entry)
    }

    pub(crate) fn clear(&mut self) {
        while let Some(head) = self.head {
            let _ = self.unlink_profiled(head);
        }
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        while self.len > len {
            let tail = self.tail.expect("a non-empty agenda has a tail");
            let _ = self.unlink_profiled(tail);
        }
    }

    #[must_use]
    pub(crate) fn front(&self) -> Option<&Firing> {
        self.head.map(|head| self.payload(head).as_ref())
    }

    pub(crate) fn iter(&self) -> AgendaIter<'_> {
        AgendaIter {
            agenda: self,
            front: self.head,
            back: self.tail,
            remaining: self.len,
        }
    }

    /// Record an O(1) reversible boundary for the current queue order.
    pub(crate) fn checkpoint(&mut self) -> Result<AgendaCheckpoint, AgendaCheckpointError> {
        if self.owner == 0 {
            return Err(AgendaCheckpointError::OwnerExhausted);
        }
        let serial = self
            .next_serial
            .checked_add(1)
            .ok_or(AgendaCheckpointError::SerialExhausted)?;
        self.next_serial = serial;
        let checkpoint = AgendaCheckpoint {
            owner: self.owner,
            epoch: self.epoch,
            serial,
            journal_offset: self.journal.len(),
            arena_watermark: self.entries.len(),
        };
        self.checkpoints.push(checkpoint);
        self.metrics.checkpoints_created = self.metrics.checkpoints_created.saturating_add(1);
        self.observe_metrics();
        Ok(checkpoint)
    }

    /// Restore an ancestor boundary and invalidate every younger checkpoint.
    /// The selected checkpoint remains live so it can open another sibling.
    pub(crate) fn restore(
        &mut self,
        checkpoint: AgendaCheckpoint,
    ) -> Result<(), AgendaCheckpointError> {
        let position = self.validate_checkpoint(checkpoint)?;
        let undo_operations = self.journal.len() - checkpoint.journal_offset;
        while self.journal.len() > checkpoint.journal_offset {
            let undo = self.journal.pop().expect("journal length checked above");
            match undo {
                AgendaUndo::Remove(entry) => {
                    self.unlink_without_journal(entry);
                }
                AgendaUndo::Relink {
                    entry,
                    previous,
                    next,
                } => {
                    self.link_between(entry, previous, next);
                }
            }
        }
        debug_assert!(
            self.entries[checkpoint.arena_watermark..]
                .iter()
                .all(|entry| !entry.live)
        );
        for entry in &self.entries[checkpoint.arena_watermark..] {
            if let Some(payload) = &entry.payload {
                self.retained_entries = self.retained_entries.saturating_sub(1);
                self.retained_records = self
                    .retained_records
                    .saturating_sub(payload.retained_record_count());
                self.retained_payload_bytes = self
                    .retained_payload_bytes
                    .saturating_sub(payload.retained_payload_bytes());
            }
        }
        self.entries.truncate(checkpoint.arena_watermark);
        self.retired
            .retain(|entry| entry.slot < checkpoint.arena_watermark);
        self.checkpoints.truncate(position + 1);
        self.metrics.journal_undo_operations = self
            .metrics
            .journal_undo_operations
            .saturating_add(undo_operations as u64);
        self.metrics.checkpoints_restored = self.metrics.checkpoints_restored.saturating_add(1);
        self.priority_cursors = [self.head; 2];
        self.invalidate_selections();
        self.observe_metrics();
        Ok(())
    }

    /// Release the youngest checkpoint. Releasing an ancestor while a child
    /// remains live would destroy rollback history needed by that child.
    pub(crate) fn release(
        &mut self,
        checkpoint: AgendaCheckpoint,
    ) -> Result<(), AgendaCheckpointError> {
        let position = self.validate_checkpoint(checkpoint)?;
        if position + 1 != self.checkpoints.len() {
            return Err(AgendaCheckpointError::NotYoungest);
        }
        self.checkpoints.pop();
        self.metrics.checkpoints_released = self.metrics.checkpoints_released.saturating_add(1);
        if self.checkpoints.is_empty() {
            self.journal.clear();
            self.reclaim_retired();
        }
        self.observe_metrics();
        Ok(())
    }

    /// Invalidate every outstanding checkpoint without changing queue content.
    /// Reusable-probe reset calls this before proof/node identities can recur.
    pub(crate) fn invalidate_checkpoints(&mut self) {
        self.invalidate_selections();
        self.checkpoints.clear();
        self.journal.clear();
        self.reclaim_retired();
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.owner = 0;
        }
        self.observe_metrics();
    }

    pub(crate) fn take_metrics(&mut self) -> AgendaMetrics {
        let metrics = self.metrics;
        self.metrics = AgendaMetrics::default();
        self.observe_metrics();
        metrics
    }

    fn validate_checkpoint(
        &self,
        checkpoint: AgendaCheckpoint,
    ) -> Result<usize, AgendaCheckpointError> {
        if checkpoint.owner != self.owner {
            return Err(AgendaCheckpointError::ForeignOwner);
        }
        if checkpoint.epoch != self.epoch {
            return Err(AgendaCheckpointError::StaleEpoch);
        }
        if let Some(last) = self.checkpoints.last()
            && last.serial == checkpoint.serial
        {
            return Ok(self.checkpoints.len() - 1);
        }
        self.checkpoints
            .binary_search_by_key(&checkpoint.serial, |candidate| candidate.serial)
            .map_err(|_| AgendaCheckpointError::Released)
    }

    /// Clone the agenda one shared entry at a time, stopping before the first
    /// entry for which `admit` returns false. The caller can therefore retain
    /// cooperative cancellation cadence while avoiding payload copies.
    #[cfg(test)]
    pub(crate) fn try_clone_with(&self, mut admit: impl FnMut() -> bool) -> Option<Self> {
        self.try_clone_with_count(&mut admit).0
    }

    /// Count the handles copied by a cooperative snapshot, including handles
    /// copied before a cancelled attempt. This is the exact reference-backend
    /// work that a journaled checkpoint is intended to remove.
    pub(crate) fn try_clone_with_count(
        &self,
        mut admit: impl FnMut() -> bool,
    ) -> (Option<Self>, usize) {
        let mut cloned = Self::with_capacity(self.len());
        let mut copied = 0_usize;
        let mut current = self.head;
        while let Some(entry) = current {
            if !admit() {
                return (None, copied);
            }
            let payload = Arc::clone(self.payload(entry));
            cloned.push_arc_back(payload);
            copied = copied.saturating_add(1);
            current = self.entry(entry).next;
        }
        (Some(cloned), copied)
    }

    /// Drain every pending entry in FIFO order.
    pub(crate) fn drain_all(&mut self) -> Vec<Firing> {
        let mut drained = Vec::with_capacity(self.len);
        while let Some((firing, _)) = self.pop_front_profiled() {
            drained.push(firing);
        }
        drained
    }

    #[cfg(test)]
    pub(crate) fn shared_prefix_len(&self, other: &Self) -> usize {
        let mut left = self.head;
        let mut right = other.head;
        let mut shared = 0;
        while let (Some(left_entry), Some(right_entry)) = (left, right) {
            if !Arc::ptr_eq(self.payload(left_entry), other.payload(right_entry)) {
                break;
            }
            shared += 1;
            left = self.entry(left_entry).next;
            right = other.entry(right_entry).next;
        }
        shared
    }

    fn allocate(&mut self, payload: Arc<Firing>) -> EntryHandle {
        let payload_records = payload.retained_record_count();
        let payload_bytes = payload.retained_payload_bytes();
        if self.checkpoints.is_empty()
            && let Some(slot) = self.free.pop()
        {
            let generation = self.entries[slot].generation.checked_add(1);
            if let Some(generation) = generation {
                self.entries[slot] = AgendaEntry {
                    payload: Some(payload),
                    previous: None,
                    next: None,
                    generation,
                    live: false,
                    retirement_listed: false,
                };
                self.retained_entries = self.retained_entries.saturating_add(1);
                self.retained_records = self.retained_records.saturating_add(payload_records);
                self.retained_payload_bytes =
                    self.retained_payload_bytes.saturating_add(payload_bytes);
                return EntryHandle { slot, generation };
            }
        }
        let slot = self.entries.len();
        self.entries.push(AgendaEntry {
            payload: Some(payload),
            previous: None,
            next: None,
            generation: 0,
            live: false,
            retirement_listed: false,
        });
        self.retained_entries = self.retained_entries.saturating_add(1);
        self.retained_records = self.retained_records.saturating_add(payload_records);
        self.retained_payload_bytes = self.retained_payload_bytes.saturating_add(payload_bytes);
        EntryHandle {
            slot,
            generation: 0,
        }
    }

    fn push_arc_back(&mut self, payload: Arc<Firing>) {
        let entry = self.allocate(payload);
        self.link_between(entry, self.tail, None);
        self.record_mutation();
    }

    fn record_insert(&mut self, entry: EntryHandle) {
        if !self.checkpoints.is_empty() {
            self.journal.push(AgendaUndo::Remove(entry));
            self.metrics.journal_entries_recorded =
                self.metrics.journal_entries_recorded.saturating_add(1);
        }
    }

    fn unlink_profiled(&mut self, entry: EntryHandle) -> Option<(Firing, bool)> {
        let previous = self.entry(entry).previous;
        let next = self.entry(entry).next;
        self.unlink_without_journal(entry);
        if self.checkpoints.is_empty() {
            let payload = self.entry_mut(entry).payload.take()?;
            self.retained_entries = self.retained_entries.saturating_sub(1);
            self.retained_records = self
                .retained_records
                .saturating_sub(payload.retained_record_count());
            self.retained_payload_bytes = self
                .retained_payload_bytes
                .saturating_sub(payload.retained_payload_bytes());
            self.free.push(entry.slot);
            let firing = take_payload_profiled(payload);
            self.record_mutation();
            Some(firing)
        } else {
            self.journal.push(AgendaUndo::Relink {
                entry,
                previous,
                next,
            });
            if !self.entry(entry).retirement_listed {
                self.entry_mut(entry).retirement_listed = true;
                self.retired.push(entry);
            }
            self.metrics.journal_entries_recorded =
                self.metrics.journal_entries_recorded.saturating_add(1);
            let firing = self.payload(entry).as_ref().clone();
            self.record_mutation();
            Some((firing, true))
        }
    }

    fn unlink_without_journal(&mut self, entry: EntryHandle) {
        let (previous, next, live) = {
            let entry = self.entry(entry);
            (entry.previous, entry.next, entry.live)
        };
        assert!(live, "agenda journal tried to unlink a retired entry");
        for cursor in &mut self.priority_cursors {
            if *cursor == Some(entry) {
                *cursor = next;
            }
        }
        if let Some(previous) = previous {
            self.entry_mut(previous).next = next;
        } else {
            self.head = next;
        }
        if let Some(next) = next {
            self.entry_mut(next).previous = previous;
        } else {
            self.tail = previous;
        }
        let entry = self.entry_mut(entry);
        entry.previous = None;
        entry.next = None;
        entry.live = false;
        self.len = self.len.checked_sub(1).expect("agenda length underflow");
    }

    fn link_between(
        &mut self,
        entry: EntryHandle,
        previous: Option<EntryHandle>,
        next: Option<EntryHandle>,
    ) {
        assert!(!self.entry(entry).live, "agenda entry linked twice");
        if next.is_some() {
            // Push-front or rollback relink: conservatively reconsider all work.
            self.priority_cursors = [previous.map_or(Some(entry), |_| self.head); 2];
        } else {
            for cursor in &mut self.priority_cursors {
                if cursor.is_none() {
                    *cursor = Some(entry);
                }
            }
        }
        if let Some(previous) = previous {
            assert_eq!(self.entry(previous).next, next);
            self.entry_mut(previous).next = Some(entry);
        } else {
            assert_eq!(self.head, next);
            self.head = Some(entry);
        }
        if let Some(next) = next {
            assert_eq!(self.entry(next).previous, previous);
            self.entry_mut(next).previous = Some(entry);
        } else {
            assert_eq!(self.tail, previous);
            self.tail = Some(entry);
        }
        let entry = self.entry_mut(entry);
        entry.previous = previous;
        entry.next = next;
        entry.live = true;
        self.len = self.len.saturating_add(1);
    }

    fn entry_at(&self, position: usize) -> Option<EntryHandle> {
        if position >= self.len {
            return None;
        }
        if position <= self.len / 2 {
            let mut current = self.head;
            for _ in 0..position {
                current = self.entry(current?).next;
            }
            current
        } else {
            let mut current = self.tail;
            for _ in 0..(self.len - position - 1) {
                current = self.entry(current?).previous;
            }
            current
        }
    }

    fn entry(&self, handle: EntryHandle) -> &AgendaEntry {
        let entry = &self.entries[handle.slot];
        assert_eq!(entry.generation, handle.generation, "stale agenda handle");
        entry
    }

    fn entry_mut(&mut self, handle: EntryHandle) -> &mut AgendaEntry {
        let entry = &mut self.entries[handle.slot];
        assert_eq!(entry.generation, handle.generation, "stale agenda handle");
        entry
    }

    fn payload(&self, handle: EntryHandle) -> &Arc<Firing> {
        self.entry(handle)
            .payload
            .as_ref()
            .expect("live or journal-retired entry retains its payload")
    }

    fn reclaim_retired(&mut self) {
        let retired = std::mem::take(&mut self.retired);
        self.metrics.reclamation_candidates_examined = self
            .metrics
            .reclamation_candidates_examined
            .saturating_add(retired.len() as u64);
        for handle in retired {
            if handle.slot >= self.entries.len()
                || self.entries[handle.slot].generation != handle.generation
            {
                continue;
            }
            let entry = &mut self.entries[handle.slot];
            entry.retirement_listed = false;
            if entry.live {
                continue;
            }
            if let Some(payload) = entry.payload.take() {
                self.retained_entries = self.retained_entries.saturating_sub(1);
                self.retained_records = self
                    .retained_records
                    .saturating_sub(payload.retained_record_count());
                self.retained_payload_bytes = self
                    .retained_payload_bytes
                    .saturating_sub(payload.retained_payload_bytes());
                entry.previous = None;
                entry.next = None;
                self.free.push(handle.slot);
            }
        }
    }

    fn invalidate_selections(&mut self) {
        self.selection_epoch = self.selection_epoch.wrapping_add(1);
        if self.selection_epoch == 0 {
            self.owner = 0;
        }
    }

    fn record_mutation(&mut self) {
        self.metrics.mutations = self.metrics.mutations.saturating_add(1);
        self.observe_metrics();
    }

    fn observe_metrics(&mut self) {
        self.metrics.max_live_entries = self.metrics.max_live_entries.max(self.len as u64);
        self.metrics.max_retained_entries = self
            .metrics
            .max_retained_entries
            .max(self.retained_entries as u64);
        self.metrics.max_retained_payload_bytes = self
            .metrics
            .max_retained_payload_bytes
            .max(self.retained_payload_bytes as u64);
        self.metrics.max_journal_entries = self
            .metrics
            .max_journal_entries
            .max(self.journal.len() as u64);
        self.metrics.max_active_checkpoints = self
            .metrics
            .max_active_checkpoints
            .max(self.checkpoints.len() as u64);
        self.metrics.max_arena_slots = self.metrics.max_arena_slots.max(self.entries.len() as u64);
    }
}

fn take_payload_profiled(payload: Arc<Firing>) -> (Firing, bool) {
    match Arc::try_unwrap(payload) {
        Ok(owned) => (owned, false),
        Err(shared) => (shared.as_ref().clone(), true),
    }
}

impl Extend<Firing> for Agenda {
    fn extend<T: IntoIterator<Item = Firing>>(&mut self, iter: T) {
        for firing in iter {
            self.push_back(firing);
        }
    }
}

impl Index<usize> for Agenda {
    type Output = Firing;

    fn index(&self, index: usize) -> &Self::Output {
        self.payload(self.entry_at(index).expect("agenda index out of bounds"))
            .as_ref()
    }
}

impl<'a> IntoIterator for &'a Agenda {
    type Item = &'a Firing;
    type IntoIter = AgendaIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(crate) struct AgendaIter<'a> {
    agenda: &'a Agenda,
    front: Option<EntryHandle>,
    back: Option<EntryHandle>,
    remaining: usize,
}

impl<'a> Iterator for AgendaIter<'a> {
    type Item = &'a Firing;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let current = self.front?;
        self.front = self.agenda.entry(current).next;
        self.remaining -= 1;
        Some(self.agenda.payload(current).as_ref())
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl DoubleEndedIterator for AgendaIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let current = self.back?;
        self.back = self.agenda.entry(current).previous;
        self.remaining -= 1;
        Some(self.agenda.payload(current).as_ref())
    }
}

impl ExactSizeIterator for AgendaIter<'_> {}
impl FusedIterator for AgendaIter<'_> {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::matcher::Substitution;
    use smallvec::SmallVec;
    use sroiq_syntax::{ClauseId, ProofNodeId};
    use std::collections::VecDeque;

    fn firing(raw_clause: u32, premise_count: u32) -> Firing {
        Firing::Clause {
            clause_id: ClauseId::from_raw(raw_clause),
            substitution: Substitution::EMPTY,
            premises: (0..premise_count)
                .map(|raw| ProofNodeId::from(slotmap::KeyData::from_ffi(u64::from(raw) + 1)))
                .collect::<SmallVec<_>>(),
        }
    }

    fn clause_ids(agenda: &Agenda) -> Vec<u32> {
        agenda.iter().map(clause_id).collect()
    }

    fn clause_id(firing: &Firing) -> u32 {
        match firing {
            Firing::Clause { clause_id, .. } => clause_id.as_u32(),
            _ => panic!("test agenda contains a non-clause firing"),
        }
    }

    fn test_priority(firing: &Firing) -> u8 {
        (clause_id(firing) % 3) as u8
    }

    #[test]
    fn stable_priority_scans_do_not_revisit_rejected_prefixes() {
        let mut agenda = Agenda::default();
        agenda.extend((0..1000).map(|i| firing(i * 3 + 2, 0)));
        let mut charges = 0;
        for i in 1000..2000 {
            agenda.push_back(firing(i * 3, 0));
            let selected = agenda
                .select_by_stable_priority(test_priority, || {
                    charges += 1;
                    true
                })
                .unwrap();
            assert_eq!(clause_id(agenda.selected(selected).unwrap()), i * 3);
            agenda.remove_selected_profiled(selected).unwrap();
        }
        assert!(charges <= 2000, "revisited queue prefix: {charges} charges");
        assert_eq!(
            clause_ids(&agenda),
            (0..1000).map(|i| i * 3 + 2).collect::<Vec<_>>()
        );
    }

    #[test]
    fn stable_priority_matches_fifo_model_through_mutation_and_rollback() {
        let mut agenda = Agenda::default();
        let mut model = VecDeque::<u32>::new();
        let mut checkpoints = Vec::new();
        let mut seed = 0x7195_3218_u64;
        for step in 0..3000_u32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let pick = (seed >> 32) as usize;
            match pick % 12 {
                0..=2 => {
                    agenda.push_back(firing(step, 2));
                    model.push_back(step);
                }
                3 => {
                    agenda.push_front(firing(step, 2));
                    model.push_front(step);
                }
                4 => {
                    let index = model
                        .iter()
                        .enumerate()
                        .min_by_key(|(i, id)| (**id % 3, *i))
                        .map(|(i, _)| i);
                    let selected = agenda.select_by_stable_priority(test_priority, || true);
                    assert_eq!(
                        selected
                            .and_then(|s| agenda.remove_selected_profiled(s))
                            .as_ref()
                            .map(|(f, _)| clause_id(f)),
                        index.and_then(|i| model.remove(i))
                    );
                }
                5 if !model.is_empty() => {
                    let index = pick % model.len();
                    assert_eq!(
                        agenda.remove(index).as_ref().map(clause_id),
                        model.remove(index)
                    );
                }
                6 if checkpoints.len() < 4 => {
                    checkpoints.push((agenda.checkpoint().unwrap(), model.clone()))
                }
                7 if !checkpoints.is_empty() => {
                    let index = pick % checkpoints.len();
                    agenda.restore(checkpoints[index].0).unwrap();
                    model = checkpoints[index].1.clone();
                    checkpoints.truncate(index + 1);
                }
                8 if !checkpoints.is_empty() => {
                    agenda.release(checkpoints.pop().unwrap().0).unwrap();
                }
                9 => {
                    let len = pick % (model.len() + 1);
                    agenda.truncate(len);
                    model.truncate(len);
                }
                10 => {
                    agenda.clear();
                    model.clear();
                }
                11 => {
                    let (shared, _) = agenda.try_clone_with_count(|| true);
                    for mut copy in [agenda.clone(), shared.unwrap()] {
                        let mut ordered = model.iter().copied().collect::<Vec<_>>();
                        ordered.sort_by_key(|id| id % 3);
                        for expected in ordered {
                            let selected = copy
                                .select_by_stable_priority(test_priority, || true)
                                .unwrap();
                            assert_eq!(
                                clause_id(&copy.remove_selected_profiled(selected).unwrap().0),
                                expected
                            );
                        }
                        assert!(copy.is_empty());
                    }
                }
                _ => {}
            }
            assert_eq!(
                clause_ids(&agenda),
                model.iter().copied().collect::<Vec<_>>()
            );
            let mut budget = pick % 4;
            let selected = agenda.select_by_stable_priority(test_priority, || {
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                true
            });
            let expected = model.iter().min_by_key(|id| **id % 3).copied();
            if let Some(selected) = selected {
                assert_eq!(agenda.selected(selected).map(clause_id), expected);
            }
            let selected = agenda.select_by_stable_priority(test_priority, || true);
            assert_eq!(
                selected.and_then(|s| agenda.selected(s)).map(clause_id),
                expected
            );
        }
    }

    #[test]
    fn stable_priority_selection_rejects_reused_and_rolled_back_entries() {
        let mut agenda = Agenda::default();
        agenda.push_back(firing(0, 0));
        let old = agenda
            .select_by_stable_priority(test_priority, || true)
            .unwrap();
        agenda.pop_front().unwrap();
        agenda.push_back(firing(3, 0));
        assert!(agenda.remove_selected_profiled(old).is_none());
        let checkpoint = agenda.checkpoint().unwrap();
        agenda.push_front(firing(6, 0));
        let rolled_back = agenda
            .select_by_stable_priority(test_priority, || true)
            .unwrap();
        agenda.restore(checkpoint).unwrap();
        agenda.push_front(firing(9, 0));
        assert!(agenda.remove_selected_profiled(rolled_back).is_none());
        assert_eq!(clause_ids(&agenda), vec![9, 3]);
        let current = agenda
            .select_by_stable_priority(test_priority, || true)
            .unwrap();
        let mut foreign = Agenda::default();
        foreign.push_front(firing(12, 0));
        assert!(foreign.remove_selected_profiled(current).is_none());
    }

    #[test]
    fn snapshot_shares_payloads_and_preserves_independent_fifo_mutation() {
        let mut live = Agenda::default();
        live.extend([firing(1, 2), firing(2, 8), firing(3, 1)]);
        let snapshot = live.clone();

        let live_first = live.entry_at(0).expect("live first entry");
        let snapshot_first = snapshot.entry_at(0).expect("snapshot first entry");
        let live_second = live.entry_at(1).expect("live second entry");
        let snapshot_second = snapshot.entry_at(1).expect("snapshot second entry");
        assert!(Arc::ptr_eq(
            live.payload(live_first),
            snapshot.payload(snapshot_first)
        ));
        assert!(Arc::ptr_eq(
            live.payload(live_second),
            snapshot.payload(snapshot_second)
        ));
        assert_eq!(live.shared_prefix_len(&snapshot), 3);
        assert_eq!(clause_ids(&live), vec![1, 2, 3]);

        let first = live.pop_front().expect("live entry");
        assert!(matches!(first, Firing::Clause { clause_id, .. } if clause_id.as_u32() == 1));
        live.push_back(firing(4, 0));

        assert_eq!(clause_ids(&live), vec![2, 3, 4]);
        assert_eq!(clause_ids(&snapshot), vec![1, 2, 3]);
    }

    #[test]
    fn cooperative_snapshot_failure_leaves_source_unchanged() {
        let mut source = Agenda::default();
        source.extend([firing(10, 0), firing(11, 0), firing(12, 0)]);
        let mut admitted = 0;

        let snapshot = source.try_clone_with(|| {
            admitted += 1;
            admitted < 3
        });

        assert!(snapshot.is_none());
        assert_eq!(admitted, 3);
        assert_eq!(clause_ids(&source), vec![10, 11, 12]);
    }

    #[test]
    fn cooperative_snapshot_reports_partial_handle_work_exactly() {
        let mut source = Agenda::default();
        source.extend([firing(10, 0), firing(11, 0), firing(12, 0)]);
        let mut admitted = 0;

        let (snapshot, copied) = source.try_clone_with_count(|| {
            admitted += 1;
            admitted < 3
        });

        assert!(snapshot.is_none());
        assert_eq!(copied, 2);
        assert_eq!(clause_ids(&source), vec![10, 11, 12]);

        let (snapshot, copied) = source.try_clone_with_count(|| true);
        assert_eq!(copied, 3);
        assert_eq!(
            clause_ids(&snapshot.expect("complete snapshot")),
            vec![10, 11, 12]
        );
    }

    #[test]
    fn owned_pop_moves_unique_payload_and_clones_only_shared_selection() {
        let mut unique = Agenda::default();
        unique.push_back(firing(20, 32));
        let unique_entry = unique.entry_at(0).expect("unique entry");
        assert_eq!(Arc::strong_count(unique.payload(unique_entry)), 1);
        let (popped, cloned) = unique.pop_front_profiled().expect("unique payload");
        assert!(!cloned);
        assert!(matches!(popped, Firing::Clause { clause_id, .. } if clause_id.as_u32() == 20));

        let mut shared = Agenda::default();
        shared.push_back(firing(21, 32));
        let retained = shared.clone();
        let shared_entry = shared.entry_at(0).expect("shared entry");
        assert_eq!(Arc::strong_count(shared.payload(shared_entry)), 2);
        let (popped, cloned) = shared.pop_front_profiled().expect("shared payload");
        assert!(cloned);
        assert!(matches!(popped, Firing::Clause { clause_id, .. } if clause_id.as_u32() == 21));
        assert_eq!(clause_ids(&retained), vec![21]);
        let retained_entry = retained.entry_at(0).expect("retained entry");
        assert_eq!(Arc::strong_count(retained.payload(retained_entry)), 1);
    }

    #[test]
    fn nested_checkpoints_restore_exact_order_and_invalidate_descendants() {
        let mut agenda = Agenda::default();
        agenda.extend([firing(1, 0), firing(2, 0), firing(3, 0)]);
        let ancestor = agenda.checkpoint().expect("ancestor checkpoint");

        assert_eq!(agenda.pop_front().as_ref().map(clause_id), Some(1));
        agenda.push_back(firing(4, 0));
        let child = agenda.checkpoint().expect("child checkpoint");
        assert_eq!(agenda.remove(1).as_ref().map(clause_id), Some(3));
        agenda.push_front(firing(5, 0));
        assert_eq!(clause_ids(&agenda), vec![5, 2, 4]);

        agenda.restore(child).expect("restore child");
        assert_eq!(clause_ids(&agenda), vec![2, 3, 4]);
        agenda.push_back(firing(6, 0));
        assert_eq!(clause_ids(&agenda), vec![2, 3, 4, 6]);

        agenda.restore(ancestor).expect("restore ancestor");
        assert_eq!(clause_ids(&agenda), vec![1, 2, 3]);
        assert_eq!(agenda.restore(child), Err(AgendaCheckpointError::Released));

        agenda.push_front(firing(7, 0));
        agenda.restore(ancestor).expect("restore ancestor sibling");
        assert_eq!(clause_ids(&agenda), vec![1, 2, 3]);
        agenda.release(ancestor).expect("release ancestor");
        assert_eq!(
            agenda.restore(ancestor),
            Err(AgendaCheckpointError::Released)
        );
    }

    #[test]
    fn checkpoint_owner_epoch_release_and_clone_boundaries_are_checked() {
        let mut source = Agenda::default();
        source.extend([firing(10, 0), firing(11, 0)]);
        let parent = source.checkpoint().expect("parent checkpoint");
        let child = source.checkpoint().expect("child checkpoint");
        assert_eq!(
            source.release(parent),
            Err(AgendaCheckpointError::NotYoungest)
        );

        let mut foreign = Agenda::default();
        assert_eq!(
            foreign.restore(parent),
            Err(AgendaCheckpointError::ForeignOwner)
        );

        // A paired reasoner fork clones both the queue journal and branch
        // marks. The cloned mark remains valid while mutations stay isolated.
        let mut fork = source.clone();
        assert_eq!(fork.pop_front().as_ref().map(clause_id), Some(10));
        fork.restore(child).expect("paired clone checkpoint");
        assert_eq!(clause_ids(&fork), vec![10, 11]);
        assert_eq!(clause_ids(&source), vec![10, 11]);

        source.invalidate_checkpoints();
        assert_eq!(
            source.restore(child),
            Err(AgendaCheckpointError::StaleEpoch)
        );
    }

    #[test]
    fn clear_truncate_and_drain_are_reversible_with_live_checkpoint() {
        let mut agenda = Agenda::default();
        agenda.extend((1..=6).map(|id| firing(id, 0)));
        let original_records = agenda.retained_record_count();
        let checkpoint = agenda.checkpoint().expect("checkpoint");
        agenda.truncate(4);
        agenda.clear();
        agenda.extend([firing(7, 0), firing(8, 0)]);
        assert_eq!(
            agenda.retained_record_count(),
            original_records
                + firing(7, 0).retained_record_count()
                + firing(8, 0).retained_record_count(),
            "retired rollback payloads and new payloads are each charged once"
        );
        assert_eq!(clause_ids(&agenda), vec![7, 8]);
        assert_eq!(
            agenda.drain_all().iter().map(clause_id).collect::<Vec<_>>(),
            vec![7, 8]
        );
        assert!(agenda.is_empty());

        agenda.restore(checkpoint).expect("restore all mutations");
        assert_eq!(clause_ids(&agenda), vec![1, 2, 3, 4, 5, 6]);
        assert_eq!(agenda.retained_record_count(), original_records);
        agenda.release(checkpoint).expect("release checkpoint");
        assert_eq!(agenda.retained_record_count(), original_records);
    }

    #[test]
    fn retired_slots_are_reused_only_with_a_new_generation() {
        let mut agenda = Agenda::default();
        agenda.push_back(firing(1, 0));
        let original = agenda.entry_at(0).expect("original entry");

        assert_eq!(agenda.pop_front().as_ref().map(clause_id), Some(1));
        agenda.push_back(firing(2, 0));
        let reused = agenda.entry_at(0).expect("reused entry");

        assert_eq!(reused.slot, original.slot);
        assert_eq!(reused.generation, original.generation + 1);
        assert_eq!(clause_ids(&agenda), vec![2]);
    }

    #[test]
    fn checkpoint_allocations_append_and_restore_to_the_arena_watermark() {
        let mut agenda = Agenda::default();
        agenda.extend((1..=128).map(|id| firing(id, 0)));
        assert_eq!(agenda.pop_front().as_ref().map(clause_id), Some(1));
        let reusable_slots = agenda.free.clone();
        let checkpoint = agenda.checkpoint().expect("checkpoint");
        let arena_watermark = agenda.entries.len();

        agenda.push_front(firing(200, 0));
        agenda.push_back(firing(201, 0));
        assert_eq!(agenda.entries.len(), arena_watermark + 2);
        assert_eq!(agenda.free, reusable_slots);
        assert_eq!(agenda.journal.len() - checkpoint.journal_offset, 2);

        agenda.restore(checkpoint).expect("restore checkpoint");
        assert_eq!(agenda.entries.len(), arena_watermark);
        assert_eq!(agenda.free, reusable_slots);
        assert_eq!(clause_ids(&agenda), (2..=128).collect::<Vec<_>>());
    }

    #[test]
    fn metrics_separate_forward_mutations_from_journal_undo_work() {
        let mut agenda = Agenda::default();
        agenda.extend([firing(1, 0), firing(2, 8)]);
        let initial = agenda.take_metrics();
        assert_eq!(initial.mutations, 2);
        assert_eq!(initial.max_live_entries, 2);
        assert_eq!(initial.max_retained_entries, 2);
        assert!(initial.max_retained_payload_bytes > 0);

        let checkpoint = agenda.checkpoint().expect("checkpoint");
        assert_eq!(agenda.pop_front().as_ref().map(clause_id), Some(1));
        agenda.push_back(firing(3, 0));
        agenda.restore(checkpoint).expect("restore checkpoint");
        let restored = agenda.take_metrics();

        assert_eq!(restored.mutations, 2);
        assert_eq!(restored.journal_entries_recorded, 2);
        assert_eq!(restored.journal_undo_operations, 2);
        assert_eq!(restored.checkpoints_created, 1);
        assert_eq!(restored.checkpoints_restored, 1);
        assert_eq!(restored.max_active_checkpoints, 1);
        assert_eq!(restored.max_journal_entries, 2);
        assert_eq!(restored.max_live_entries, 2);
        assert_eq!(restored.max_retained_entries, 3);
        assert_eq!(clause_ids(&agenda), vec![1, 2]);

        agenda.release(checkpoint).expect("release checkpoint");
        let released = agenda.take_metrics();
        assert_eq!(released.checkpoints_released, 1);
    }

    #[test]
    fn final_release_reclaims_only_distinct_retired_entries() {
        let mut agenda = Agenda::default();
        agenda.extend((1..=10_000).map(|id| firing(id, 0)));
        let _ = agenda.take_metrics();
        let checkpoint = agenda.checkpoint().expect("checkpoint");

        for _ in 0..128 {
            assert_eq!(agenda.pop_front().as_ref().map(clause_id), Some(1));
            agenda.restore(checkpoint).expect("restore sibling");
        }
        assert_eq!(agenda.retired.len(), 1);
        assert_eq!(agenda.pop_front().as_ref().map(clause_id), Some(1));
        agenda.release(checkpoint).expect("release checkpoint");

        let metrics = agenda.take_metrics();
        assert_eq!(metrics.reclamation_candidates_examined, 1);
        assert_eq!(agenda.len(), 9_999);
        assert_eq!(agenda.retained_entries, 9_999);
        assert_eq!(agenda.free.len(), 1);
        assert_eq!(clause_ids(&agenda)[..3], [2, 3, 4]);
    }

    #[test]
    fn reversible_journal_matches_nested_vecdeque_snapshots() {
        for seed in 1_u64..=32 {
            let mut random = seed;
            let mut agenda = Agenda::default();
            let mut reference = VecDeque::<u32>::new();
            let mut marks = Vec::<(AgendaCheckpoint, VecDeque<u32>)>::new();

            for step in 0_u32..512 {
                random = random
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                let value = ((random >> 19) as u32) & 63;
                match random % 10 {
                    0 => {
                        agenda.push_back(firing(value, value % 7));
                        reference.push_back(value);
                    }
                    1 => {
                        agenda.push_front(firing(value, value % 7));
                        reference.push_front(value);
                    }
                    2 if !reference.is_empty() => {
                        assert_eq!(
                            agenda.pop_front().as_ref().map(clause_id),
                            reference.pop_front(),
                            "seed {seed}, step {step}"
                        );
                    }
                    3 if !reference.is_empty() => {
                        let position = value as usize % reference.len();
                        assert_eq!(
                            agenda.remove(position).as_ref().map(clause_id),
                            reference.remove(position),
                            "seed {seed}, step {step}"
                        );
                    }
                    4 if marks.len() < 8 => {
                        let checkpoint = agenda.checkpoint().expect("checkpoint");
                        marks.push((checkpoint, reference.clone()));
                    }
                    5 if !marks.is_empty() => {
                        let position = value as usize % marks.len();
                        let (checkpoint, saved) = marks[position].clone();
                        agenda.restore(checkpoint).expect("ancestor restore");
                        reference = saved;
                        marks.truncate(position + 1);
                    }
                    6 if !marks.is_empty() => {
                        let (checkpoint, _) = marks.pop().expect("youngest mark");
                        agenda.release(checkpoint).expect("youngest release");
                    }
                    7 if !reference.is_empty() => {
                        let len = value as usize % (reference.len() + 1);
                        agenda.truncate(len);
                        reference.truncate(len);
                    }
                    8 if step % 61 == 0 => {
                        agenda.clear();
                        reference.clear();
                    }
                    _ => {
                        let batch = [value, value, value.wrapping_add(1) & 63];
                        agenda.extend(batch.map(|id| firing(id, id % 7)));
                        reference.extend(batch);
                    }
                }

                assert_eq!(
                    clause_ids(&agenda),
                    reference.iter().copied().collect::<Vec<_>>(),
                    "seed {seed}, step {step}"
                );
            }
        }
    }

    #[test]
    fn deterministic_snapshot_sequences_match_vecdeque_reference() {
        for seed in 1_u64..=32 {
            let mut random = seed;
            let mut agenda = Agenda::default();
            let mut reference = VecDeque::<u32>::new();
            let mut snapshots = Vec::<(Agenda, VecDeque<u32>)>::new();

            for step in 0_u32..512 {
                random = random
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
                let value = ((random >> 17) as u32) & 31;
                match random % 9 {
                    0 => {
                        agenda.push_back(firing(value, value % 9));
                        reference.push_back(value);
                    }
                    1 => {
                        agenda.push_front(firing(value, value % 9));
                        reference.push_front(value);
                    }
                    2 => {
                        let actual = agenda.pop_front().as_ref().map(clause_id);
                        assert_eq!(actual, reference.pop_front(), "seed {seed}, step {step}");
                    }
                    3 if !reference.is_empty() => {
                        let position = value as usize % reference.len();
                        let actual = agenda.remove(position).as_ref().map(clause_id);
                        assert_eq!(
                            actual,
                            reference.remove(position),
                            "seed {seed}, step {step}"
                        );
                    }
                    4 => {
                        let snapshot = agenda.clone();
                        assert_eq!(snapshot.shared_prefix_len(&agenda), agenda.len());
                        snapshots.push((snapshot, reference.clone()));
                        if snapshots.len() > 8 {
                            snapshots.remove(0);
                        }
                    }
                    5 if !snapshots.is_empty() => {
                        let position = value as usize % snapshots.len();
                        let (saved_agenda, saved_reference) = snapshots[position].clone();
                        agenda = saved_agenda;
                        reference = saved_reference;
                    }
                    6 if !reference.is_empty() => {
                        let len = value as usize % (reference.len() + 1);
                        agenda.truncate(len);
                        reference.truncate(len);
                    }
                    7 if step % 127 == 0 => {
                        agenda.clear();
                        reference.clear();
                    }
                    _ => {
                        let batch = [value, value, value.wrapping_add(1) & 31];
                        agenda.extend(batch.map(|id| firing(id, id % 9)));
                        reference.extend(batch);
                    }
                }

                assert_eq!(
                    clause_ids(&agenda),
                    reference.iter().copied().collect::<Vec<_>>(),
                    "seed {seed}, step {step}"
                );
                assert_eq!(agenda.front().map(clause_id), reference.front().copied());
                assert_eq!(agenda.is_empty(), reference.is_empty());
            }
        }
    }
}
