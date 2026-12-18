//! Compact packed `u32` columnar & CSR storage for the OWL 2 RL FBF engine.
//!
//! Replaces pointer-heavy per-individual `FxMap<IndividualName, FxSet<...>>`
//! structures in [`crate::rl::RlProgram`] with cache-friendly, deterministic
//! packed structures:
//!
//! - [`PagedBitset`]: 4,096-bit (`512 B`) sparse-allocated `u64` pages with
//!   automatic empty-page reclamation (`0.125 B` per dense member) and
//!   word-wise set intersection.
//! - [`CompactClassStore`]: per-concept [`PagedBitset`] forward index paired
//!   with a flat `Vec<u64>` bit-matrix reverse index (`8 B/individual` for
//!   `≤ 64` concepts, zero per-individual heap allocations; seamless sparse
//!   fallback above 512 concepts) plus 1-bit explicit multiplicity tracking.
//! - [`CompactRoleStore`]: per-role adaptive `u32` CSR (`PSO` + `POS`, `4 B`
//!   per edge per direction, adaptive dense/sparse node offsets so tiny roles
//!   never waste memory), 1-bit per-CSR-edge explicit flags (`0.125 B/edge`),
//!   and a tiny sorted `SmallVec` dynamic delta overlay so post-saturation
//!   DRed/FBF edits execute in microseconds without rewriting the CSR.
//!
//! # Determinism
//!
//! Every iteration yields IDs in strictly ascending `u32` order, independent
//! of hash seeds or thread scheduling.

use rayon::prelude::*;
use smallvec::SmallVec;
use sroiq_syntax::{ConceptName, FxMap, FxSet, IndividualName, RoleName};

/// Threshold above which sorting `(u32, u32)` edge buffers uses Rayon's
/// parallel sort (`(u32, u32)` has a total order, so output is 100% deterministic).
const PAR_SORT_THRESHOLD: usize = 16_384;

#[inline]
fn sort_pairs_deterministic(pairs: &mut [(u32, u32)]) {
    if pairs.len() >= PAR_SORT_THRESHOLD {
        pairs.par_sort_unstable();
    } else {
        pairs.sort_unstable();
    }
}

/// Dense arrays index IDs strictly below this threshold (`1,073,741,824`).
/// High-bit synthetic IDs (such as `SYNTH_WITNESS_IND = 0x8000_0000`) are
/// stored in tiny sparse side structures so they never allocate large arrays.
const MAX_DENSE_IND: u32 = 0x4000_0000;

/// Concepts up to this threshold use a flat `Vec<u64>` bit-matrix for
/// `individual → classes` (`≤ 64 B/individual`, `8 B/individual` for `≤ 64`
/// concepts). Above this threshold we switch to per-individual sorted `u32`
/// `SmallVec`s.
const MAX_BITMATRIX_CONCEPTS: usize = 512;

/// Number of `u64` words in one [`PagedBitset`] page (`64 * 64 = 4,096` bits).
const PAGE_WORDS: usize = 64;
const PAGE_BITS: u32 = 4096;
const PAGE_SHIFT: u32 = 12;
const PAGE_MASK: u32 = PAGE_BITS - 1;

// ================================================================ PagedBitset

#[derive(Clone, Debug)]
struct BitPage {
    count: u16,
    words: [u64; PAGE_WORDS],
}

impl Default for BitPage {
    fn default() -> Self {
        Self {
            count: 0,
            words: [0u64; PAGE_WORDS],
        }
    }
}

/// Sparse-paged `u64` bitset over `u32` IDs (`0.125 B` per dense member).
///
/// Allocates 512-byte pages on demand and frees pages automatically when their
/// live bit count drops to zero. High-bit synthetic IDs (`>= MAX_DENSE_IND`)
/// live in a tiny sorted `SmallVec` side buffer.
#[derive(Clone, Debug, Default)]
pub struct PagedBitset {
    pages: Vec<Option<Box<BitPage>>>,
    synth: SmallVec<[u32; 2]>,
    len: usize,
}

impl PagedBitset {
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn clear(&mut self) {
        self.pages.clear();
        self.synth.clear();
        self.len = 0;
    }

    #[inline]
    pub fn insert(&mut self, id: u32) -> bool {
        if id >= MAX_DENSE_IND {
            match self.synth.binary_search(&id) {
                Ok(_) => return false,
                Err(pos) => {
                    self.synth.insert(pos, id);
                    self.len += 1;
                    return true;
                }
            }
        }
        let page_idx = (id >> PAGE_SHIFT) as usize;
        if page_idx >= self.pages.len() {
            self.pages.resize_with(page_idx + 1, || None);
        }
        let page = self.pages[page_idx].get_or_insert_with(|| Box::new(BitPage::default()));
        let bit_in_page = id & PAGE_MASK;
        let word_idx = (bit_in_page >> 6) as usize;
        let mask = 1u64 << (bit_in_page & 63);
        if (page.words[word_idx] & mask) != 0 {
            return false;
        }
        page.words[word_idx] |= mask;
        page.count += 1;
        self.len += 1;
        true
    }

    #[inline]
    pub fn remove(&mut self, id: u32) -> bool {
        if id >= MAX_DENSE_IND {
            match self.synth.binary_search(&id) {
                Ok(pos) => {
                    self.synth.remove(pos);
                    self.len -= 1;
                    return true;
                }
                Err(_) => return false,
            }
        }
        let page_idx = (id >> PAGE_SHIFT) as usize;
        let Some(slot) = self.pages.get_mut(page_idx) else {
            return false;
        };
        let Some(page) = slot.as_mut() else {
            return false;
        };
        let bit_in_page = id & PAGE_MASK;
        let word_idx = (bit_in_page >> 6) as usize;
        let mask = 1u64 << (bit_in_page & 63);
        if (page.words[word_idx] & mask) == 0 {
            return false;
        }
        page.words[word_idx] &= !mask;
        page.count -= 1;
        self.len -= 1;
        if page.count == 0 {
            *slot = None;
        }
        true
    }

    #[inline]
    #[must_use]
    pub fn contains(&self, id: u32) -> bool {
        if id >= MAX_DENSE_IND {
            return self.synth.binary_search(&id).is_ok();
        }
        let page_idx = (id >> PAGE_SHIFT) as usize;
        let Some(Some(page)) = self.pages.get(page_idx) else {
            return false;
        };
        let bit_in_page = id & PAGE_MASK;
        let word_idx = (bit_in_page >> 6) as usize;
        (page.words[word_idx] & (1u64 << (bit_in_page & 63))) != 0
    }

    /// Word-wise intersection check (`O(min(pages))` — 64 bits per step).
    #[must_use]
    pub fn intersects(&self, other: &Self) -> bool {
        if self.is_empty() || other.is_empty() {
            return false;
        }
        let shared = self.pages.len().min(other.pages.len());
        for i in 0..shared {
            if let (Some(a), Some(b)) = (&self.pages[i], &other.pages[i]) {
                for w in 0..PAGE_WORDS {
                    if (a.words[w] & b.words[w]) != 0 {
                        return true;
                    }
                }
            }
        }
        if !self.synth.is_empty() && !other.synth.is_empty() {
            let (mut i, mut j) = (0, 0);
            while i < self.synth.len() && j < other.synth.len() {
                match self.synth[i].cmp(&other.synth[j]) {
                    std::cmp::Ordering::Equal => return true,
                    std::cmp::Ordering::Less => i += 1,
                    std::cmp::Ordering::Greater => j += 1,
                }
            }
        }
        false
    }

    /// Iterate all present `u32` IDs in strictly ascending order.
    #[inline]
    pub fn iter(&self) -> PagedBitsetIter<'_> {
        PagedBitsetIter {
            pages: &self.pages,
            page_idx: 0,
            word_idx: 0,
            cur_word: 0,
            synth: &self.synth,
            synth_idx: 0,
        }
    }

    /// Approximate heap footprint in bytes (excluding `size_of::<Self>()`).
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        let dir = self.pages.capacity() * std::mem::size_of::<Option<Box<BitPage>>>();
        let alloc_pages = self.pages.iter().filter(|p| p.is_some()).count()
            * std::mem::size_of::<BitPage>();
        let synth = if self.synth.spilled() {
            self.synth.capacity() * std::mem::size_of::<u32>()
        } else {
            0
        };
        dir + alloc_pages + synth
    }
}

#[derive(Debug)]
pub struct PagedBitsetIter<'a> {
    pages: &'a [Option<Box<BitPage>>],
    page_idx: usize,
    word_idx: usize,
    cur_word: u64,
    synth: &'a [u32],
    synth_idx: usize,
}

impl Iterator for PagedBitsetIter<'_> {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        loop {
            if self.cur_word != 0 {
                let tz = self.cur_word.trailing_zeros();
                self.cur_word &= self.cur_word - 1;
                let base = ((self.page_idx as u32) << PAGE_SHIFT)
                    | (((self.word_idx - 1) as u32) << 6);
                return Some(base | tz);
            }
            if self.page_idx >= self.pages.len() {
                if self.synth_idx < self.synth.len() {
                    let v = self.synth[self.synth_idx];
                    self.synth_idx += 1;
                    return Some(v);
                }
                return None;
            }
            if let Some(page) = &self.pages[self.page_idx] {
                while self.word_idx < PAGE_WORDS {
                    let w = page.words[self.word_idx];
                    self.word_idx += 1;
                    if w != 0 {
                        self.cur_word = w;
                        break;
                    }
                }
                if self.cur_word != 0 {
                    continue;
                }
            }
            self.page_idx += 1;
            self.word_idx = 0;
        }
    }
}

// =========================================================== CompactClassStore

#[derive(Clone, Debug)]
enum ReverseClassStorage {
    /// Flat `ind_id * words_per_ind + (slot / 64)` bit-matrix (`≤ 512` concepts).
    BitMatrix {
        words_per_ind: usize,
        words: Vec<u64>,
    },
    /// Sorted per-individual `u32` concept-slot lists (`> 512` concepts).
    SparseSlots(Vec<SmallVec<[u32; 4]>>),
}

impl Default for ReverseClassStorage {
    fn default() -> Self {
        Self::BitMatrix {
            words_per_ind: 1,
            words: Vec::new(),
        }
    }
}

/// Compact columnar store for explicit and materialized `ClassAssertion(C, a)`
/// facts.
///
/// - Explicit multiplicities: 1 bit per `(C, a)` in `explicit_bits` plus a
///   sparse overflow map only for duplicates with count `≥ 2`.
/// - Live `C → {a}`: per-concept [`PagedBitset`].
/// - Live `a → {C}`: flat `Vec<u64>` bit-matrix (zero per-individual heap
///   allocations for `≤ 512` concepts) or sorted `SmallVec<[u32; 4]>` lists.
#[derive(Clone, Debug, Default)]
pub struct CompactClassStore {
    // ---- explicit counts ----
    explicit_bits: FxMap<ConceptName, PagedBitset>,
    explicit_overflow: FxMap<(ConceptName, IndividualName), usize>,
    explicit_unique_len: usize,

    // ---- dense slot compression for concepts ----
    concept_to_slot: FxMap<ConceptName, u32>,
    slot_to_concept: Vec<ConceptName>,

    // ---- live materialized indexes ----
    by_concept: FxMap<ConceptName, PagedBitset>,
    by_ind: ReverseClassStorage,
    /// Individuals that currently have at least one live class membership.
    active_inds: PagedBitset,
    /// Synthetic-ID (`>= MAX_DENSE_IND`) reverse class map (`SYNTH_WITNESS_IND`).
    synth_by_ind: FxMap<u32, SmallVec<[ConceptName; 8]>>,
    live_len: usize,
}

impl CompactClassStore {
    /// Pre-size the reverse bit-matrix for `num_concepts` concepts and
    /// `num_individuals` dense individuals before bulk saturation.
    pub fn reserve_for_schema(&mut self, num_concepts: usize, num_individuals: usize) {
        if num_concepts <= MAX_BITMATRIX_CONCEPTS {
            let needed_words = num_concepts.div_ceil(64).max(1);
            match &mut self.by_ind {
                ReverseClassStorage::BitMatrix {
                    words_per_ind,
                    words,
                } => {
                    if *words_per_ind < needed_words && words.is_empty() {
                        *words_per_ind = needed_words;
                    }
                    let target = num_individuals.saturating_mul(*words_per_ind);
                    if words.len() < target {
                        words.resize(target, 0);
                    }
                }
                ReverseClassStorage::SparseSlots(slots) => {
                    if slots.len() < num_individuals {
                        slots.resize_with(num_individuals, SmallVec::new);
                    }
                }
            }
        } else {
            self.upgrade_to_sparse();
            if let ReverseClassStorage::SparseSlots(slots) = &mut self.by_ind
                && slots.len() < num_individuals
            {
                slots.resize_with(num_individuals, SmallVec::new);
            }
        }
    }

    #[inline]
    fn ensure_slot(&mut self, c: ConceptName) -> u32 {
        if let Some(&slot) = self.concept_to_slot.get(&c) {
            return slot;
        }
        let slot = u32::try_from(self.slot_to_concept.len()).expect("concept slot overflow");
        self.slot_to_concept.push(c);
        self.concept_to_slot.insert(c, slot);

        let slot_usize = slot as usize;
        if slot_usize >= MAX_BITMATRIX_CONCEPTS {
            self.upgrade_to_sparse();
        } else if let ReverseClassStorage::BitMatrix {
            words_per_ind,
            words,
        } = &mut self.by_ind
        {
            let needed_w = (slot_usize / 64) + 1;
            if needed_w > *words_per_ind {
                let old_w = *words_per_ind;
                let ind_count = words.len() / old_w;
                let mut grown = vec![0u64; ind_count * needed_w];
                for i in 0..ind_count {
                    grown[i * needed_w..i * needed_w + old_w]
                        .copy_from_slice(&words[i * old_w..i * old_w + old_w]);
                }
                *words = grown;
                *words_per_ind = needed_w;
            }
        }
        slot
    }

    fn upgrade_to_sparse(&mut self) {
        let ReverseClassStorage::BitMatrix {
            words_per_ind,
            words,
        } = &self.by_ind
        else {
            return;
        };
        let wpi = *words_per_ind;
        let ind_count = words.len() / wpi;
        let mut sparse: Vec<SmallVec<[u32; 4]>> = Vec::with_capacity(ind_count);
        for i in 0..ind_count {
            let mut list: SmallVec<[u32; 4]> = SmallVec::new();
            let base = i * wpi;
            for w_idx in 0..wpi {
                let mut w = words[base + w_idx];
                while w != 0 {
                    let tz = w.trailing_zeros();
                    w &= w - 1;
                    list.push(((w_idx as u32) << 6) | tz);
                }
            }
            sparse.push(list);
        }
        self.by_ind = ReverseClassStorage::SparseSlots(sparse);
    }

    // ---- explicit multiplicity API ----

    #[inline]
    pub fn add_explicit(&mut self, c: ConceptName, a: IndividualName) {
        let bits = self.explicit_bits.entry(c).or_default();
        if bits.insert(a.as_u32()) {
            self.explicit_unique_len += 1;
        } else {
            let entry = self.explicit_overflow.entry((c, a)).or_insert(1);
            *entry += 1;
        }
    }

    #[inline]
    #[must_use]
    pub fn explicit_count(&self, c: ConceptName, a: IndividualName) -> usize {
        let Some(bits) = self.explicit_bits.get(&c) else {
            return 0;
        };
        if !bits.contains(a.as_u32()) {
            return 0;
        }
        if !self.explicit_overflow.is_empty()
            && let Some(&cnt) = self.explicit_overflow.get(&(c, a))
        {
            return cnt;
        }
        1
    }

    #[inline]
    #[must_use]
    pub fn has_explicit(&self, c: ConceptName, a: IndividualName) -> bool {
        self.explicit_bits
            .get(&c)
            .is_some_and(|bits| bits.contains(a.as_u32()))
    }

    #[inline]
    pub fn set_explicit_count(&mut self, c: ConceptName, a: IndividualName, new_count: usize) {
        if new_count == 0 {
            if let Some(bits) = self.explicit_bits.get_mut(&c) {
                if bits.remove(a.as_u32()) {
                    self.explicit_unique_len -= 1;
                }
                if bits.is_empty() {
                    self.explicit_bits.swap_remove(&c);
                }
            }
            if !self.explicit_overflow.is_empty() {
                self.explicit_overflow.swap_remove(&(c, a));
            }
        } else {
            let bits = self.explicit_bits.entry(c).or_default();
            if bits.insert(a.as_u32()) {
                self.explicit_unique_len += 1;
            }
            if new_count == 1 {
                if !self.explicit_overflow.is_empty() {
                    self.explicit_overflow.swap_remove(&(c, a));
                }
            } else {
                self.explicit_overflow.insert((c, a), new_count);
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn explicit_unique_len(&self) -> usize {
        self.explicit_unique_len
    }

    /// Visit every distinct explicit `(C, a)` pair in deterministic order.
    pub fn for_each_explicit(&self, mut f: impl FnMut(ConceptName, IndividualName)) {
        let mut concepts: Vec<ConceptName> = self.explicit_bits.keys().copied().collect();
        concepts.sort_unstable();
        for c in concepts {
            if let Some(bits) = self.explicit_bits.get(&c) {
                for ind_raw in bits.iter() {
                    f(c, IndividualName::from_raw(ind_raw));
                }
            }
        }
    }

    /// Visit every concept `c` with an explicit assertion `(c, a)` in strictly
    /// ascending `ConceptName` order (`O(|explicit_concepts|)`, independent of `|I|`).
    pub fn for_each_explicit_class_of(&self, a: IndividualName, mut f: impl FnMut(ConceptName)) {
        if self.explicit_bits.is_empty() {
            return;
        }
        let raw = a.as_u32();
        let mut out: SmallVec<[ConceptName; 8]> = SmallVec::new();
        for (&c, bits) in &self.explicit_bits {
            if bits.contains(raw) {
                out.push(c);
            }
        }
        out.sort_unstable();
        for c in out {
            f(c);
        }
    }

    // ---- live materialized API ----

    #[inline]
    pub fn insert_live(&mut self, c: ConceptName, a: IndividualName) -> bool {
        let ind_raw = a.as_u32();
        let novel = self.by_concept.entry(c).or_default().insert(ind_raw);
        if !novel {
            return false;
        }
        self.live_len += 1;
        self.active_inds.insert(ind_raw);

        if ind_raw >= MAX_DENSE_IND {
            let list = self.synth_by_ind.entry(ind_raw).or_default();
            if let Err(pos) = list.binary_search(&c) {
                list.insert(pos, c);
            }
            return true;
        }

        let slot = self.ensure_slot(c) as usize;
        let idx = ind_raw as usize;
        match &mut self.by_ind {
            ReverseClassStorage::BitMatrix {
                words_per_ind,
                words,
            } => {
                let wpi = *words_per_ind;
                let needed = (idx + 1) * wpi;
                if words.len() < needed {
                    words.resize(needed, 0);
                }
                words[idx * wpi + (slot >> 6)] |= 1u64 << (slot & 63);
            }
            ReverseClassStorage::SparseSlots(slots) => {
                if slots.len() <= idx {
                    slots.resize_with(idx + 1, SmallVec::new);
                }
                let list = &mut slots[idx];
                let slot_u32 = slot as u32;
                if let Err(pos) = list.binary_search(&slot_u32) {
                    list.insert(pos, slot_u32);
                }
            }
        }
        true
    }

    #[inline]
    pub fn remove_live(&mut self, c: ConceptName, a: IndividualName) -> bool {
        let ind_raw = a.as_u32();
        let removed = if let Some(bits) = self.by_concept.get_mut(&c) {
            let rem = bits.remove(ind_raw);
            if bits.is_empty() {
                self.by_concept.swap_remove(&c);
            }
            rem
        } else {
            false
        };
        if !removed {
            return false;
        }
        self.live_len -= 1;

        if ind_raw >= MAX_DENSE_IND {
            if let Some(list) = self.synth_by_ind.get_mut(&ind_raw) {
                if let Ok(pos) = list.binary_search(&c) {
                    list.remove(pos);
                }
                if list.is_empty() {
                    self.synth_by_ind.swap_remove(&ind_raw);
                    self.active_inds.remove(ind_raw);
                }
            }
            return true;
        }

        let Some(&slot_u32) = self.concept_to_slot.get(&c) else {
            return true;
        };
        let slot = slot_u32 as usize;
        let idx = ind_raw as usize;
        let now_empty = match &mut self.by_ind {
            ReverseClassStorage::BitMatrix {
                words_per_ind,
                words,
            } => {
                let wpi = *words_per_ind;
                let base = idx * wpi;
                if base + wpi <= words.len() {
                    words[base + (slot >> 6)] &= !(1u64 << (slot & 63));
                    words[base..base + wpi].iter().all(|&w| w == 0)
                } else {
                    true
                }
            }
            ReverseClassStorage::SparseSlots(slots) => {
                if let Some(list) = slots.get_mut(idx) {
                    if let Ok(pos) = list.binary_search(&slot_u32) {
                        list.remove(pos);
                    }
                    list.is_empty()
                } else {
                    true
                }
            }
        };
        if now_empty {
            self.active_inds.remove(ind_raw);
        }
        true
    }

    #[inline]
    #[must_use]
    pub fn contains_live(&self, c: ConceptName, a: IndividualName) -> bool {
        let ind_raw = a.as_u32();
        if ind_raw < MAX_DENSE_IND
            && let Some(&slot_u32) = self.concept_to_slot.get(&c)
        {
            let idx = ind_raw as usize;
            let slot = slot_u32 as usize;
            return match &self.by_ind {
                ReverseClassStorage::BitMatrix {
                    words_per_ind,
                    words,
                } => {
                    let pos = idx * *words_per_ind + (slot >> 6);
                    words
                        .get(pos)
                        .is_some_and(|&w| (w & (1u64 << (slot & 63))) != 0)
                }
                ReverseClassStorage::SparseSlots(slots) => slots
                    .get(idx)
                    .is_some_and(|list| list.binary_search(&slot_u32).is_ok()),
            };
        }
        self.by_concept
            .get(&c)
            .is_some_and(|bits| bits.contains(ind_raw))
    }

    #[inline]
    #[must_use]
    pub fn concept_members(&self, c: ConceptName) -> Option<&PagedBitset> {
        self.by_concept.get(&c)
    }

    #[inline]
    #[must_use]
    pub fn concepts_intersect(&self, a: ConceptName, b: ConceptName) -> bool {
        let (Some(ma), Some(mb)) = (self.by_concept.get(&a), self.by_concept.get(&b)) else {
            return false;
        };
        ma.intersects(mb)
    }

    #[inline]
    #[must_use]
    pub fn has_any_class(&self, a: IndividualName) -> bool {
        self.active_inds.contains(a.as_u32())
    }

    /// Collect all live classes of `a` into a `Vec` in deterministic order.
    #[must_use]
    pub fn classes_of_vec(&self, a: IndividualName) -> Vec<ConceptName> {
        let mut out = Vec::new();
        self.for_each_class_of(a, |c| out.push(c));
        out
    }

    /// Visit every live class of `a` in deterministic order.
    pub fn for_each_class_of(&self, a: IndividualName, mut f: impl FnMut(ConceptName)) {
        let ind_raw = a.as_u32();
        if !self.active_inds.contains(ind_raw) {
            return;
        }
        if ind_raw >= MAX_DENSE_IND {
            if let Some(list) = self.synth_by_ind.get(&ind_raw) {
                for &c in list {
                    f(c);
                }
            }
            return;
        }
        let idx = ind_raw as usize;
        match &self.by_ind {
            ReverseClassStorage::BitMatrix {
                words_per_ind,
                words,
            } => {
                let wpi = *words_per_ind;
                let base = idx * wpi;
                if base + wpi > words.len() {
                    return;
                }
                for w_idx in 0..wpi {
                    let mut w = words[base + w_idx];
                    while w != 0 {
                        let tz = w.trailing_zeros() as usize;
                        w &= w - 1;
                        let slot = (w_idx << 6) | tz;
                        if let Some(&c) = self.slot_to_concept.get(slot) {
                            f(c);
                        }
                    }
                }
            }
            ReverseClassStorage::SparseSlots(slots) => {
                if let Some(list) = slots.get(idx) {
                    for &slot in list {
                        if let Some(&c) = self.slot_to_concept.get(slot as usize) {
                            f(c);
                        }
                    }
                }
            }
        }
    }

    /// Iterate all individuals with at least one live class in ascending `u32` order.
    #[inline]
    pub fn iter_active_individuals(&self) -> impl Iterator<Item = IndividualName> + '_ {
        self.active_inds.iter().map(IndividualName::from_raw)
    }

    /// Iterate all `(ConceptName, &PagedBitset)` entries currently non-empty.
    #[inline]
    pub fn iter_concepts(&self) -> impl Iterator<Item = (ConceptName, &PagedBitset)> + '_ {
        self.by_concept.iter().map(|(&c, bits)| (c, bits))
    }

    /// Clear all live materialized class facts while preserving explicit counts.
    pub fn clear_live(&mut self) {
        self.by_concept.clear();
        match &mut self.by_ind {
            ReverseClassStorage::BitMatrix { words, .. } => words.clear(),
            ReverseClassStorage::SparseSlots(slots) => slots.clear(),
        }
        self.active_inds.clear();
        self.synth_by_ind.clear();
        self.live_len = 0;
    }

    #[inline]
    #[must_use]
    pub fn live_len(&self) -> usize {
        self.live_len
    }

    /// Approximate heap footprint in bytes across all live & explicit indexes.
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        let mut total = 0usize;
        for bits in self.explicit_bits.values() {
            total += bits.heap_bytes();
        }
        total += self.explicit_overflow.capacity()
            * std::mem::size_of::<((ConceptName, IndividualName), usize)>();
        for bits in self.by_concept.values() {
            total += bits.heap_bytes();
        }
        total += match &self.by_ind {
            ReverseClassStorage::BitMatrix { words, .. } => {
                words.capacity() * std::mem::size_of::<u64>()
            }
            ReverseClassStorage::SparseSlots(slots) => {
                let outer = slots.capacity() * std::mem::size_of::<SmallVec<[u32; 4]>>();
                let spilled: usize = slots
                    .iter()
                    .filter(|s| s.spilled())
                    .map(|s| s.capacity() * std::mem::size_of::<u32>())
                    .sum();
                outer + spilled
            }
        };
        total += self.active_inds.heap_bytes();
        total += self.slot_to_concept.capacity() * std::mem::size_of::<ConceptName>();
        total
    }
}

// =========================================================== CompactRoleStore

/// Adaptive dense/sparse CSR offset table so high-cardinality roles get `O(1)`
/// slice indexing while sparse roles use only `8 B × active_nodes`.
#[derive(Clone, Debug, Default)]
enum CsrOffsets {
    #[default]
    Empty,
    /// `offsets[node]..offsets[node + 1]` for `node + 1 < offsets.len()`.
    Dense(Vec<u32>),
    /// Strictly ascending `keys[i]` mapped to `offsets[i]..offsets[i + 1]`.
    Sparse { keys: Vec<u32>, offsets: Vec<u32> },
}

#[derive(Clone, Debug, Default)]
struct CsrIndex {
    offsets: CsrOffsets,
    values: Vec<u32>,
}

impl CsrIndex {
    /// Build a CSR index from **strictly sorted, deduplicated** `(src, dst)` pairs.
    fn from_sorted_pairs(pairs: &[(u32, u32)]) -> Self {
        if pairs.is_empty() {
            return Self::default();
        }
        let mut active_nodes = 1usize;
        let mut prev_src = pairs[0].0;
        for &(s, _) in &pairs[1..] {
            if s != prev_src {
                active_nodes += 1;
                prev_src = s;
            }
        }
        let max_src = pairs[pairs.len() - 1].0;
        let use_dense = max_src < MAX_DENSE_IND
            && (active_nodes as u64).saturating_mul(4) > (max_src as u64)
            && max_src <= 100_000_000;

        let mut values = Vec::with_capacity(pairs.len());
        if use_dense {
            let n = (max_src as usize) + 1;
            let mut offsets = vec![0u32; n + 1];
            for &(s, d) in pairs {
                offsets[(s as usize) + 1] += 1;
                values.push(d);
            }
            for i in 1..=n {
                offsets[i] += offsets[i - 1];
            }
            Self {
                offsets: CsrOffsets::Dense(offsets),
                values,
            }
        } else {
            let mut keys = Vec::with_capacity(active_nodes);
            let mut offsets = Vec::with_capacity(active_nodes + 1);
            offsets.push(0u32);
            let mut cur_src = pairs[0].0;
            keys.push(cur_src);
            for &(s, d) in pairs {
                if s != cur_src {
                    offsets.push(values.len() as u32);
                    cur_src = s;
                    keys.push(cur_src);
                }
                values.push(d);
            }
            offsets.push(values.len() as u32);
            Self {
                offsets: CsrOffsets::Sparse { keys, offsets },
                values,
            }
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.values.len()
    }

    #[inline]
    fn range(&self, node: u32) -> Option<(usize, usize)> {
        match &self.offsets {
            CsrOffsets::Empty => None,
            CsrOffsets::Dense(off) => {
                let idx = node as usize;
                if idx + 1 >= off.len() {
                    return None;
                }
                let start = off[idx] as usize;
                let end = off[idx + 1] as usize;
                (start < end).then_some((start, end))
            }
            CsrOffsets::Sparse { keys, offsets } => {
                let pos = keys.binary_search(&node).ok()?;
                Some((offsets[pos] as usize, offsets[pos + 1] as usize))
            }
        }
    }

    #[inline]
    fn slice(&self, node: u32) -> &[u32] {
        match self.range(node) {
            Some((s, e)) => &self.values[s..e],
            None => &[],
        }
    }

    #[inline]
    fn find_idx(&self, src: u32, dst: u32) -> Option<usize> {
        let (s, e) = self.range(src)?;
        let rel = self.values[s..e].binary_search(&dst).ok()?;
        Some(s + rel)
    }

    /// Visit every `(src, dst)` pair in strictly ascending `(src, dst)` order.
    fn for_each_pair(&self, mut f: impl FnMut(u32, u32)) {
        match &self.offsets {
            CsrOffsets::Empty => {}
            CsrOffsets::Dense(off) => {
                for src in 0..off.len().saturating_sub(1) {
                    let s = off[src] as usize;
                    let e = off[src + 1] as usize;
                    let src_u32 = src as u32;
                    for &dst in &self.values[s..e] {
                        f(src_u32, dst);
                    }
                }
            }
            CsrOffsets::Sparse { keys, offsets } => {
                for (i, &src) in keys.iter().enumerate() {
                    let s = offsets[i] as usize;
                    let e = offsets[i + 1] as usize;
                    for &dst in &self.values[s..e] {
                        f(src, dst);
                    }
                }
            }
        }
    }

    fn heap_bytes(&self) -> usize {
        let vals = self.values.capacity() * std::mem::size_of::<u32>();
        let offs = match &self.offsets {
            CsrOffsets::Empty => 0,
            CsrOffsets::Dense(v) => v.capacity() * std::mem::size_of::<u32>(),
            CsrOffsets::Sparse { keys, offsets } => {
                (keys.capacity() + offsets.capacity()) * std::mem::size_of::<u32>()
            }
        };
        vals + offs
    }
}

/// Insert `val` into a sorted deduplicated `SmallVec`. Returns `true` iff novel.
#[inline]
fn sorted_smallvec_insert(vec: &mut SmallVec<[u32; 4]>, val: u32) -> bool {
    match vec.binary_search(&val) {
        Ok(_) => false,
        Err(pos) => {
            vec.insert(pos, val);
            true
        }
    }
}

/// Remove `val` from a sorted deduplicated `SmallVec`. Returns `true` iff present.
#[inline]
fn sorted_smallvec_remove(vec: &mut SmallVec<[u32; 4]>, val: u32) -> bool {
    match vec.binary_search(&val) {
        Ok(pos) => {
            vec.remove(pos);
            true
        }
        Err(_) => false,
    }
}

#[inline]
fn bit_get(words: &[u64], idx: usize) -> bool {
    let w = idx >> 6;
    words.get(w).is_some_and(|&word| (word & (1u64 << (idx & 63))) != 0)
}

#[inline]
fn bit_set(words: &mut [u64], idx: usize) {
    words[idx >> 6] |= 1u64 << (idx & 63);
}

/// Per-role packed CSR (`PSO` + `POS`) + 1-bit explicit flags + microsecond
/// FBF delta overlay.
///
/// # Invariants
///
/// - When `live_seeded == false` (before initial saturation), `pso` holds only
///   the compacted initial explicit edges (`csr_explicit_bits` all 1s), and
///   live queries report empty until `promote_explicit_to_live` runs.
/// - `delta_fwd` / `delta_inv` ONLY contain pairs `(a, b)` that are **not** in
///   `pso`.
/// - `delta_removed_fwd` / `delta_removed_inv` ONLY contain pairs `(a, b)`
///   that **are** in `pso`.
/// - Therefore `degree_fwd(a) == pso.slice(a).len() - removed(a).len() + added(a).len()`
///   in exact `O(1)` time.
#[derive(Clone, Debug, Default)]
pub struct PerRoleStore {
    pso: CsrIndex,
    pos: CsrIndex,
    csr_explicit_bits: Vec<u64>,
    /// True once `pso` / `pos` are live materialized edges (after `saturate` starts).
    live_seeded: bool,
    live_edges: usize,

    // Dynamic post-CSR delta overlay (0 bytes when compacted!).
    delta_fwd: FxMap<u32, SmallVec<[u32; 4]>>,
    delta_inv: FxMap<u32, SmallVec<[u32; 4]>>,
    delta_removed_fwd: FxMap<u32, SmallVec<[u32; 4]>>,
    delta_removed_inv: FxMap<u32, SmallVec<[u32; 4]>>,
    delta_added_count: usize,
    delta_removed_count: usize,

    /// Explicit count overrides for delta edges, duplicates (`count >= 2`), or
    /// CSR edges whose explicit count changed post-compaction.
    explicit_overrides: FxMap<(u32, u32), usize>,
    explicit_unique_count: usize,
}

impl PerRoleStore {
    /// Build a compacted pre-saturation store directly from raw (possibly
    /// duplicated) explicit `(a, b)` edges (`8 B/edge` temporary buffer, zero
    /// hash tables for distinct count-1 edges).
    fn from_raw_explicit(mut raw: Vec<(u32, u32)>) -> Self {
        if raw.is_empty() {
            return Self::default();
        }
        sort_pairs_deterministic(&mut raw);
        let mut deduped: Vec<(u32, u32)> = Vec::with_capacity(raw.len());
        let mut overrides: FxMap<(u32, u32), usize> = FxMap::default();

        let mut i = 0;
        while i < raw.len() {
            let pair = raw[i];
            let mut j = i + 1;
            while j < raw.len() && raw[j] == pair {
                j += 1;
            }
            let count = j - i;
            deduped.push(pair);
            if count > 1 {
                overrides.insert(pair, count);
            }
            i = j;
        }
        drop(raw);

        let n_edges = deduped.len();
        let pso = CsrIndex::from_sorted_pairs(&deduped);

        // Build POS by flipping `(a, b) -> (b, a)` in place and sorting.
        for pair in &mut deduped {
            *pair = (pair.1, pair.0);
        }
        sort_pairs_deterministic(&mut deduped);
        let pos = CsrIndex::from_sorted_pairs(&deduped);

        let mut csr_explicit_bits = vec![0u64; n_edges.div_ceil(64)];
        for idx in 0..n_edges {
            bit_set(&mut csr_explicit_bits, idx);
        }

        Self {
            pso,
            pos,
            csr_explicit_bits,
            live_seeded: false,
            live_edges: 0,
            delta_fwd: FxMap::default(),
            delta_inv: FxMap::default(),
            delta_removed_fwd: FxMap::default(),
            delta_removed_inv: FxMap::default(),
            delta_added_count: 0,
            delta_removed_count: 0,
            explicit_overrides: overrides,
            explicit_unique_count: n_edges,
        }
    }

    /// Zero-copy promotion of pre-compacted explicit CSR edges to live state
    /// at the beginning of `saturate_with_cancel`.
    fn promote_explicit_to_live(&mut self) {
        if self.live_seeded {
            return;
        }
        self.live_seeded = true;
        self.live_edges = self.pso.len();
        // If any explicit edges were inserted via `set_explicit_count` before
        // saturation, ensure they are live too.
        if !self.explicit_overrides.is_empty() {
            let extra: Vec<(u32, u32)> = self
                .explicit_overrides
                .iter()
                .filter_map(|(&(a, b), &cnt)| (cnt > 0).then_some((a, b)))
                .collect();
            for (a, b) in extra {
                self.insert_live(a, b);
            }
        }
    }

    /// Drop all derived live edges and restore pre-saturation state (used when
    /// `saturate_with_cancel` is cancelled mid-way).
    fn reset_live_to_unseeded(&mut self) {
        let mut raw_explicit: Vec<(u32, u32)> = Vec::with_capacity(self.explicit_unique_count);
        let mut new_overrides: FxMap<(u32, u32), usize> = FxMap::default();
        self.for_each_explicit(|a, b| {
            let cnt = self.explicit_count(a, b);
            if cnt > 0 {
                raw_explicit.push((a, b));
                if cnt > 1 {
                    new_overrides.insert((a, b), cnt);
                }
            }
        });
        raw_explicit.sort_unstable();
        let n_edges = raw_explicit.len();
        self.pso = CsrIndex::from_sorted_pairs(&raw_explicit);
        for pair in &mut raw_explicit {
            *pair = (pair.1, pair.0);
        }
        raw_explicit.sort_unstable();
        self.pos = CsrIndex::from_sorted_pairs(&raw_explicit);
        self.csr_explicit_bits = vec![0u64; n_edges.div_ceil(64)];
        for idx in 0..n_edges {
            bit_set(&mut self.csr_explicit_bits, idx);
        }
        self.explicit_overrides = new_overrides;
        self.explicit_unique_count = n_edges;
        self.delta_fwd.clear();
        self.delta_inv.clear();
        self.delta_removed_fwd.clear();
        self.delta_removed_inv.clear();
        self.delta_added_count = 0;
        self.delta_removed_count = 0;
        self.live_seeded = false;
        self.live_edges = 0;
    }

    // ---- explicit multiplicity API ----

    #[inline]
    #[must_use]
    pub fn explicit_count(&self, a: u32, b: u32) -> usize {
        if !self.explicit_overrides.is_empty()
            && let Some(&cnt) = self.explicit_overrides.get(&(a, b))
        {
            return cnt;
        }
        if let Some(idx) = self.pso.find_idx(a, b)
            && bit_get(&self.csr_explicit_bits, idx)
        {
            return 1;
        }
        0
    }

    #[inline]
    #[must_use]
    pub fn has_explicit(&self, a: u32, b: u32) -> bool {
        self.explicit_count(a, b) > 0
    }

    pub fn set_explicit_count(&mut self, a: u32, b: u32, new_count: usize) {
        let old_has = self.explicit_count(a, b) > 0;
        let new_has = new_count > 0;
        if !old_has && new_has {
            self.explicit_unique_count += 1;
        } else if old_has && !new_has {
            self.explicit_unique_count -= 1;
        }

        let csr_default = self
            .pso
            .find_idx(a, b)
            .map_or(0usize, |idx| usize::from(bit_get(&self.csr_explicit_bits, idx)));

        if new_count == csr_default {
            if !self.explicit_overrides.is_empty() {
                self.explicit_overrides.swap_remove(&(a, b));
            }
        } else {
            self.explicit_overrides.insert((a, b), new_count);
        }
    }

    pub fn for_each_explicit(&self, mut f: impl FnMut(u32, u32)) {
        if self.explicit_unique_count == 0 {
            return;
        }
        // Emit CSR explicit edges not overridden to 0.
        let mut idx = 0usize;
        self.pso.for_each_pair(|a, b| {
            let default_ex = bit_get(&self.csr_explicit_bits, idx);
            idx += 1;
            let is_ex = if !self.explicit_overrides.is_empty()
                && let Some(&cnt) = self.explicit_overrides.get(&(a, b))
            {
                cnt > 0
            } else {
                default_ex
            };
            if is_ex {
                f(a, b);
            }
        });
        // Emit non-CSR explicit edges from `explicit_overrides`.
        if !self.explicit_overrides.is_empty() {
            let mut extra: Vec<(u32, u32)> = self
                .explicit_overrides
                .iter()
                .filter_map(|(&(a, b), &cnt)| {
                    (cnt > 0 && self.pso.find_idx(a, b).is_none()).then_some((a, b))
                })
                .collect();
            extra.sort_unstable();
            for (a, b) in extra {
                f(a, b);
            }
        }
    }

    /// Visit every explicit `(a, b)` edge touching at least one individual in
    /// `members` in strictly ascending `(a, b)` order, in
    /// `O(sum_{m in members} deg(m) + |explicit_overrides|)` time (independent
    /// of total graph size `|E|`).
    pub fn for_each_explicit_touching(
        &self,
        members: &FxSet<u32>,
        mut f: impl FnMut(u32, u32),
    ) {
        if self.explicit_unique_count == 0 || members.is_empty() {
            return;
        }
        let mut found: Vec<(u32, u32)> = Vec::new();
        for &m in members {
            if let Some((start, end)) = self.pso.range(m) {
                for (offset, &b) in self.pso.values[start..end].iter().enumerate() {
                    let is_ex = if !self.explicit_overrides.is_empty()
                        && let Some(&cnt) = self.explicit_overrides.get(&(m, b))
                    {
                        cnt > 0
                    } else {
                        bit_get(&self.csr_explicit_bits, start + offset)
                    };
                    if is_ex {
                        found.push((m, b));
                    }
                }
            }
            for &a in self.pos.slice(m) {
                if !members.contains(&a) && self.explicit_count(a, m) > 0 {
                    found.push((a, m));
                }
            }
        }
        if !self.explicit_overrides.is_empty() {
            for (&(a, b), &cnt) in &self.explicit_overrides {
                if cnt > 0 && (members.contains(&a) || members.contains(&b)) {
                    found.push((a, b));
                }
            }
        }
        found.sort_unstable();
        found.dedup();
        for (a, b) in found {
            f(a, b);
        }
    }

    // ---- live edge API ----

    #[inline]
    #[must_use]
    pub fn is_empty_live(&self) -> bool {
        self.live_edges == 0
    }

    #[inline]
    #[must_use]
    pub fn live_edge_count(&self) -> usize {
        self.live_edges
    }

    #[inline]
    pub fn insert_live(&mut self, a: u32, b: u32) -> bool {
        self.live_seeded = true;
        if self.pso.find_idx(a, b).is_some() {
            if !self.delta_removed_fwd.is_empty()
                && let Some(rem) = self.delta_removed_fwd.get_mut(&a)
                && sorted_smallvec_remove(rem, b)
            {
                if rem.is_empty() {
                    self.delta_removed_fwd.swap_remove(&a);
                }
                if let Some(inv_rem) = self.delta_removed_inv.get_mut(&b) {
                    sorted_smallvec_remove(inv_rem, a);
                    if inv_rem.is_empty() {
                        self.delta_removed_inv.swap_remove(&b);
                    }
                }
                self.delta_removed_count -= 1;
                self.live_edges += 1;
                return true;
            }
            return false;
        }
        let added = sorted_smallvec_insert(self.delta_fwd.entry(a).or_default(), b);
        if added {
            sorted_smallvec_insert(self.delta_inv.entry(b).or_default(), a);
            self.delta_added_count += 1;
            self.live_edges += 1;
        }
        added
    }

    #[inline]
    pub fn remove_live(&mut self, a: u32, b: u32) -> bool {
        if !self.live_seeded || self.live_edges == 0 {
            return false;
        }
        if self.pso.find_idx(a, b).is_some() {
            let added_tomb = sorted_smallvec_insert(self.delta_removed_fwd.entry(a).or_default(), b);
            if added_tomb {
                sorted_smallvec_insert(self.delta_removed_inv.entry(b).or_default(), a);
                self.delta_removed_count += 1;
                self.live_edges -= 1;
            }
            return added_tomb;
        }
        let removed = if let Some(list) = self.delta_fwd.get_mut(&a) {
            let r = sorted_smallvec_remove(list, b);
            if list.is_empty() {
                self.delta_fwd.swap_remove(&a);
            }
            r
        } else {
            false
        };
        if removed {
            if let Some(inv) = self.delta_inv.get_mut(&b) {
                sorted_smallvec_remove(inv, a);
                if inv.is_empty() {
                    self.delta_inv.swap_remove(&b);
                }
            }
            self.delta_added_count -= 1;
            self.live_edges -= 1;
        }
        removed
    }

    #[inline]
    #[must_use]
    pub fn contains_live(&self, a: u32, b: u32) -> bool {
        if !self.live_seeded || self.live_edges == 0 {
            return false;
        }
        if self.pso.find_idx(a, b).is_some() {
            if self.delta_removed_fwd.is_empty() {
                return true;
            }
            return self
                .delta_removed_fwd
                .get(&a)
                .is_none_or(|rem| rem.binary_search(&b).is_err());
        }
        if self.delta_fwd.is_empty() {
            return false;
        }
        self.delta_fwd
            .get(&a)
            .is_some_and(|add| add.binary_search(&b).is_ok())
    }

    #[inline]
    #[must_use]
    pub fn degree_fwd(&self, a: u32) -> usize {
        if !self.live_seeded || self.live_edges == 0 {
            return 0;
        }
        let csr_len = self.pso.slice(a).len();
        let rem_len = if self.delta_removed_fwd.is_empty() {
            0
        } else {
            self.delta_removed_fwd.get(&a).map_or(0, SmallVec::len)
        };
        let add_len = if self.delta_fwd.is_empty() {
            0
        } else {
            self.delta_fwd.get(&a).map_or(0, SmallVec::len)
        };
        csr_len - rem_len + add_len
    }

    #[inline]
    #[must_use]
    pub fn degree_inv(&self, b: u32) -> usize {
        if !self.live_seeded || self.live_edges == 0 {
            return 0;
        }
        let csr_len = self.pos.slice(b).len();
        let rem_len = if self.delta_removed_inv.is_empty() {
            0
        } else {
            self.delta_removed_inv.get(&b).map_or(0, SmallVec::len)
        };
        let add_len = if self.delta_inv.is_empty() {
            0
        } else {
            self.delta_inv.get(&b).map_or(0, SmallVec::len)
        };
        csr_len - rem_len + add_len
    }

    #[inline]
    #[must_use]
    pub fn has_source(&self, a: u32) -> bool {
        self.degree_fwd(a) > 0
    }

    #[inline]
    #[must_use]
    pub fn has_target(&self, b: u32) -> bool {
        self.degree_inv(b) > 0
    }

    /// Zero-copy view of sorted live targets `b` of `a` (`R(a, b)`).
    ///
    /// When the CSR has no dynamic FBF overlay for `a` (the common case after
    /// saturation / compaction), returns `Cow::Borrowed` pointing directly into
    /// the packed `u32` `PSO` CSR slice with zero heap allocation.
    #[inline]
    pub fn targets_cow(&self, a: u32) -> std::borrow::Cow<'_, [u32]> {
        if !self.live_seeded || self.live_edges == 0 {
            return std::borrow::Cow::Borrowed(&[]);
        }
        let csr = self.pso.slice(a);
        let has_rem = !self.delta_removed_fwd.is_empty() && self.delta_removed_fwd.contains_key(&a);
        let has_add = !self.delta_fwd.is_empty() && self.delta_fwd.contains_key(&a);
        if !has_rem && !has_add {
            return std::borrow::Cow::Borrowed(csr);
        }
        let mut out = Vec::with_capacity(self.degree_fwd(a));
        self.for_each_target(a, |b| out.push(b));
        std::borrow::Cow::Owned(out)
    }

    /// Zero-copy view of sorted live sources `a` of `b` (`R(a, b)`).
    ///
    /// Returns `Cow::Borrowed` pointing directly into the packed `u32` `POS`
    /// CSR slice whenever `b` has no pending FBF dynamic overlay.
    #[inline]
    pub fn sources_cow(&self, b: u32) -> std::borrow::Cow<'_, [u32]> {
        if !self.live_seeded || self.live_edges == 0 {
            return std::borrow::Cow::Borrowed(&[]);
        }
        let csr = self.pos.slice(b);
        let has_rem = !self.delta_removed_inv.is_empty() && self.delta_removed_inv.contains_key(&b);
        let has_add = !self.delta_inv.is_empty() && self.delta_inv.contains_key(&b);
        if !has_rem && !has_add {
            return std::borrow::Cow::Borrowed(csr);
        }
        let mut out = Vec::with_capacity(self.degree_inv(b));
        self.for_each_source(b, |a| out.push(a));
        std::borrow::Cow::Owned(out)
    }

    /// Visit every live target `b` of `a` (`R(a, b)`) in deterministic order.
    #[inline]
    pub fn for_each_target(&self, a: u32, mut f: impl FnMut(u32)) {
        self.any_target(a, |b| {
            f(b);
            false
        });
    }

    /// Short-circuiting predicate over live targets `b` of `a`.
    #[inline]
    pub fn any_target(&self, a: u32, mut pred: impl FnMut(u32) -> bool) -> bool {
        if !self.live_seeded || self.live_edges == 0 {
            return false;
        }
        let csr = self.pso.slice(a);
        let rem = if self.delta_removed_fwd.is_empty() {
            None
        } else {
            self.delta_removed_fwd.get(&a).map(SmallVec::as_slice)
        };
        let add = if self.delta_fwd.is_empty() {
            None
        } else {
            self.delta_fwd.get(&a).map(SmallVec::as_slice)
        };
        for_each_merged_any(csr, rem, add, &mut pred)
    }

    /// Short-circuiting predicate over at most `limit` live targets `b` of `a`.
    #[inline]
    pub fn any_target_bounded(
        &self,
        a: u32,
        limit: usize,
        mut pred: impl FnMut(u32) -> bool,
    ) -> bool {
        let mut seen = 0usize;
        let mut hit = false;
        self.any_target(a, |b| {
            if seen >= limit {
                return true;
            }
            seen += 1;
            if pred(b) {
                hit = true;
                return true;
            }
            false
        });
        hit
    }

    /// Visit every live source `a` of `b` (`R(a, b)`) in deterministic order.
    #[inline]
    pub fn for_each_source(&self, b: u32, mut f: impl FnMut(u32)) {
        self.any_source(b, |a| {
            f(a);
            false
        });
    }

    /// Short-circuiting predicate over live sources `a` of `b`.
    #[inline]
    pub fn any_source(&self, b: u32, mut pred: impl FnMut(u32) -> bool) -> bool {
        if !self.live_seeded || self.live_edges == 0 {
            return false;
        }
        let csr = self.pos.slice(b);
        let rem = if self.delta_removed_inv.is_empty() {
            None
        } else {
            self.delta_removed_inv.get(&b).map(SmallVec::as_slice)
        };
        let add = if self.delta_inv.is_empty() {
            None
        } else {
            self.delta_inv.get(&b).map(SmallVec::as_slice)
        };
        for_each_merged_any(csr, rem, add, &mut pred)
    }

    /// Short-circuiting predicate over at most `limit` live sources `a` of `b`.
    #[inline]
    pub fn any_source_bounded(
        &self,
        b: u32,
        limit: usize,
        mut pred: impl FnMut(u32) -> bool,
    ) -> bool {
        let mut seen = 0usize;
        let mut hit = false;
        self.any_source(b, |a| {
            if seen >= limit {
                return true;
            }
            seen += 1;
            if pred(a) {
                hit = true;
                return true;
            }
            false
        });
        hit
    }

    /// Visit every live `(a, b)` pair in deterministic ascending order.
    pub fn for_each_live_pair(&self, mut f: impl FnMut(u32, u32)) {
        if !self.live_seeded || self.live_edges == 0 {
            return;
        }
        if self.delta_fwd.is_empty() && self.delta_removed_fwd.is_empty() {
            self.pso.for_each_pair(f);
            return;
        }
        // Emit surviving CSR pairs, then sorted delta pairs.
        self.pso.for_each_pair(|a, b| {
            if self.delta_removed_fwd.is_empty()
                || self
                    .delta_removed_fwd
                    .get(&a)
                    .is_none_or(|rem| rem.binary_search(&b).is_err())
            {
                f(a, b);
            }
        });
        if !self.delta_fwd.is_empty() {
            let mut srcs: Vec<u32> = self.delta_fwd.keys().copied().collect();
            srcs.sort_unstable();
            for a in srcs {
                if let Some(bs) = self.delta_fwd.get(&a) {
                    for &b in bs {
                        f(a, b);
                    }
                }
            }
        }
    }

    /// Short-circuiting predicate over all live `(a, b)` pairs.
    pub fn any_live_pair(&self, mut pred: impl FnMut(u32, u32) -> bool) -> bool {
        if !self.live_seeded || self.live_edges == 0 {
            return false;
        }
        match &self.pso.offsets {
            CsrOffsets::Empty => {}
            CsrOffsets::Dense(off) => {
                for src in 0..off.len().saturating_sub(1) {
                    let s = off[src] as usize;
                    let e = off[src + 1] as usize;
                    if s == e {
                        continue;
                    }
                    let a = src as u32;
                    let rem = if self.delta_removed_fwd.is_empty() {
                        None
                    } else {
                        self.delta_removed_fwd.get(&a).map(SmallVec::as_slice)
                    };
                    for &b in &self.pso.values[s..e] {
                        if rem.is_some_and(|r| r.binary_search(&b).is_ok()) {
                            continue;
                        }
                        if pred(a, b) {
                            return true;
                        }
                    }
                }
            }
            CsrOffsets::Sparse { keys, offsets } => {
                for (i, &a) in keys.iter().enumerate() {
                    let s = offsets[i] as usize;
                    let e = offsets[i + 1] as usize;
                    let rem = if self.delta_removed_fwd.is_empty() {
                        None
                    } else {
                        self.delta_removed_fwd.get(&a).map(SmallVec::as_slice)
                    };
                    for &b in &self.pso.values[s..e] {
                        if rem.is_some_and(|r| r.binary_search(&b).is_ok()) {
                            continue;
                        }
                        if pred(a, b) {
                            return true;
                        }
                    }
                }
            }
        }
        if !self.delta_fwd.is_empty() {
            for (&a, bs) in &self.delta_fwd {
                for &b in bs {
                    if pred(a, b) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Compact the dynamic delta overlay into flat `PSO` + `POS` CSR arrays and
    /// refresh `csr_explicit_bits`, freeing all delta hash maps.
    pub fn compact(&mut self) {
        if !self.live_seeded {
            return;
        }
        if self.delta_added_count == 0 && self.delta_removed_count == 0 {
            return;
        }
        let mut pairs: Vec<(u32, u32)> = Vec::with_capacity(self.live_edges);
        self.for_each_live_pair(|a, b| pairs.push((a, b)));
        sort_pairs_deterministic(&mut pairs);
        pairs.dedup();

        // Capture explicit counts for every surviving edge, plus any explicit
        // edge that is not currently live (e.g., rewritten to a canonical
        // `owl:sameAs` representative). When all explicit edges are live,
        // `matched_explicit == self.explicit_unique_count` and no extra scan runs.
        let mut new_explicit_bits = vec![0u64; pairs.len().div_ceil(64)];
        let mut new_overrides: FxMap<(u32, u32), usize> = FxMap::default();
        let mut matched_explicit = 0usize;
        if self.explicit_unique_count > 0 {
            for (idx, &(a, b)) in pairs.iter().enumerate() {
                let cnt = self.explicit_count(a, b);
                if cnt > 0 {
                    matched_explicit += 1;
                    bit_set(&mut new_explicit_bits, idx);
                    if cnt > 1 {
                        new_overrides.insert((a, b), cnt);
                    }
                }
            }
        }

        let new_pso = CsrIndex::from_sorted_pairs(&pairs);
        if matched_explicit < self.explicit_unique_count {
            self.for_each_explicit(|ea, eb| {
                if new_pso.find_idx(ea, eb).is_none() {
                    let cnt = self.explicit_count(ea, eb);
                    if cnt > 0 {
                        new_overrides.insert((ea, eb), cnt);
                    }
                }
            });
        }
        for pair in &mut pairs {
            *pair = (pair.1, pair.0);
        }
        sort_pairs_deterministic(&mut pairs);
        let new_pos = CsrIndex::from_sorted_pairs(&pairs);

        self.pso = new_pso;
        self.pos = new_pos;
        self.csr_explicit_bits = new_explicit_bits;
        self.explicit_overrides = new_overrides;
        self.delta_fwd.clear();
        self.delta_inv.clear();
        self.delta_removed_fwd.clear();
        self.delta_removed_inv.clear();
        self.delta_added_count = 0;
        self.delta_removed_count = 0;
        self.live_edges = self.pso.len();
    }

    /// Promote explicit edges into canonicalized live CSR edges using `remap`,
    /// preserving raw un-canonicalized explicit counts for exact FBF/retraction.
    /// Returns the deduplicated live `(ra, rb)` pairs in sorted order.
    fn seed_canonical_live(&mut self, mut remap: impl FnMut(u32) -> u32) -> Vec<(u32, u32)> {
        let mut raw_explicit: Vec<(u32, u32, usize)> = Vec::with_capacity(self.explicit_unique_count);
        let mut live_pairs: Vec<(u32, u32)> = Vec::with_capacity(self.explicit_unique_count);
        self.for_each_explicit(|a, b| {
            let cnt = self.explicit_count(a, b);
            if cnt > 0 {
                raw_explicit.push((a, b, cnt));
                live_pairs.push((remap(a), remap(b)));
            }
        });
        sort_pairs_deterministic(&mut live_pairs);
        live_pairs.dedup();

        let new_pso = CsrIndex::from_sorted_pairs(&live_pairs);
        let mut new_explicit_bits = vec![0u64; live_pairs.len().div_ceil(64)];
        let mut new_overrides: FxMap<(u32, u32), usize> = FxMap::default();
        for &(ea, eb, cnt) in &raw_explicit {
            if let Some(idx) = new_pso.find_idx(ea, eb) {
                bit_set(&mut new_explicit_bits, idx);
                if cnt > 1 {
                    new_overrides.insert((ea, eb), cnt);
                }
            } else {
                new_overrides.insert((ea, eb), cnt);
            }
        }
        let mut pos_pairs: Vec<(u32, u32)> = live_pairs.iter().map(|&(a, b)| (b, a)).collect();
        sort_pairs_deterministic(&mut pos_pairs);
        let new_pos = CsrIndex::from_sorted_pairs(&pos_pairs);

        self.pso = new_pso;
        self.pos = new_pos;
        self.csr_explicit_bits = new_explicit_bits;
        self.explicit_overrides = new_overrides;
        self.explicit_unique_count = raw_explicit.len();
        self.delta_fwd.clear();
        self.delta_inv.clear();
        self.delta_removed_fwd.clear();
        self.delta_removed_inv.clear();
        self.delta_added_count = 0;
        self.delta_removed_count = 0;
        self.live_seeded = true;
        self.live_edges = self.pso.len();
        live_pairs
    }

    /// Compact lazily only when post-FBF deltas grow past 25% of CSR (and `>= 4,096`).
    pub fn maybe_compact(&mut self) {
        let delta_total = self.delta_added_count + self.delta_removed_count;
        if delta_total >= 4096 && delta_total * 4 >= self.pso.len() {
            self.compact();
        }
    }

    /// Bulk-merge a flat vector of candidate `(a, b)` edges into the CSR in one
    /// cache-friendly linear sweep, returning only the strictly novel edges in
    /// ascending `(a, b)` order.
    pub fn bulk_insert_live(&mut self, mut candidates: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
        self.live_seeded = true;
        if candidates.is_empty() {
            return Vec::new();
        }
        sort_pairs_deterministic(&mut candidates);
        candidates.dedup();
        let novel: Vec<(u32, u32)> = if self.live_edges == 0 {
            candidates
        } else {
            candidates
                .into_iter()
                .filter(|&(a, b)| !self.contains_live(a, b))
                .collect()
        };
        if novel.is_empty() {
            return novel;
        }
        // For small batches, use the O(1) delta overlay; for large batches,
        // merge directly into flat CSR so we never allocate per-node hash maps.
        if novel.len() < 4096 {
            for &(a, b) in &novel {
                self.insert_live(a, b);
            }
            return novel;
        }
        let mut all_pairs: Vec<(u32, u32)> = if self.live_edges == 0 {
            novel.clone()
        } else {
            let mut merged = Vec::with_capacity(self.live_edges + novel.len());
            self.for_each_live_pair(|a, b| merged.push((a, b)));
            merged.extend_from_slice(&novel);
            sort_pairs_deterministic(&mut merged);
            merged
        };

        let mut new_explicit_bits = vec![0u64; all_pairs.len().div_ceil(64)];
        let mut new_overrides: FxMap<(u32, u32), usize> = FxMap::default();
        let mut matched_explicit = 0usize;
        if self.explicit_unique_count > 0 {
            for (idx, &(a, b)) in all_pairs.iter().enumerate() {
                let cnt = self.explicit_count(a, b);
                if cnt > 0 {
                    matched_explicit += 1;
                    bit_set(&mut new_explicit_bits, idx);
                    if cnt > 1 {
                        new_overrides.insert((a, b), cnt);
                    }
                }
            }
        }
        let new_pso = CsrIndex::from_sorted_pairs(&all_pairs);
        if matched_explicit < self.explicit_unique_count {
            self.for_each_explicit(|ea, eb| {
                if new_pso.find_idx(ea, eb).is_none() {
                    let cnt = self.explicit_count(ea, eb);
                    if cnt > 0 {
                        new_overrides.insert((ea, eb), cnt);
                    }
                }
            });
        }
        for pair in &mut all_pairs {
            *pair = (pair.1, pair.0);
        }
        sort_pairs_deterministic(&mut all_pairs);
        let new_pos = CsrIndex::from_sorted_pairs(&all_pairs);

        self.pso = new_pso;
        self.pos = new_pos;
        self.csr_explicit_bits = new_explicit_bits;
        self.explicit_overrides = new_overrides;
        self.delta_fwd.clear();
        self.delta_inv.clear();
        self.delta_removed_fwd.clear();
        self.delta_removed_inv.clear();
        self.delta_added_count = 0;
        self.delta_removed_count = 0;
        self.live_edges = self.pso.len();
        novel
    }

    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        let mut total = self.pso.heap_bytes()
            + self.pos.heap_bytes()
            + self.csr_explicit_bits.capacity() * std::mem::size_of::<u64>();
        total += self.explicit_overrides.capacity() * std::mem::size_of::<((u32, u32), usize)>();
        for map in [
            &self.delta_fwd,
            &self.delta_inv,
            &self.delta_removed_fwd,
            &self.delta_removed_inv,
        ] {
            total += map.capacity() * std::mem::size_of::<(u32, SmallVec<[u32; 4]>)>();
            for v in map.values() {
                if v.spilled() {
                    total += v.capacity() * std::mem::size_of::<u32>();
                }
            }
        }
        total
    }
}

/// Merge a sorted CSR slice (skipping sorted `rem`) with a sorted `add` slice,
/// passing elements in strictly ascending `u32` order to `pred` until `pred`
/// returns `true`.
#[inline]
fn for_each_merged_any(
    csr: &[u32],
    rem: Option<&[u32]>,
    add: Option<&[u32]>,
    pred: &mut impl FnMut(u32) -> bool,
) -> bool {
    // Fast path (99.9% of calls on compacted CSR): zero delta overlay!
    if rem.is_none() && add.is_none() {
        for &v in csr {
            if pred(v) {
                return true;
            }
        }
        return false;
    }
    let rem_s = rem.unwrap_or(&[]);
    let add_s = add.unwrap_or(&[]);
    let (mut ci, mut ri, mut ai) = (0usize, 0usize, 0usize);
    loop {
        // Advance `ci` past any tombstoned CSR entries.
        while ci < csr.len() && ri < rem_s.len() {
            match csr[ci].cmp(&rem_s[ri]) {
                std::cmp::Ordering::Equal => {
                    ci += 1;
                    ri += 1;
                }
                std::cmp::Ordering::Greater => ri += 1,
                std::cmp::Ordering::Less => break,
            }
        }
        match (csr.get(ci), add_s.get(ai)) {
            (Some(&cv), Some(&av)) => {
                if cv <= av {
                    ci += 1;
                    if pred(cv) {
                        return true;
                    }
                } else {
                    ai += 1;
                    if pred(av) {
                        return true;
                    }
                }
            }
            (Some(&cv), None) => {
                ci += 1;
                if pred(cv) {
                    return true;
                }
            }
            (None, Some(&av)) => {
                ai += 1;
                if pred(av) {
                    return true;
                }
            }
            (None, None) => return false,
        }
    }
}

/// Multi-role container managing [`PerRoleStore`] instances with flat staging
/// during ontology ingestion.
#[derive(Clone, Debug, Default)]
pub struct CompactRoleStore {
    roles: FxMap<RoleName, PerRoleStore>,
    /// Temporary flat edge buffers used only during `from_ontology_validated`
    /// / streaming ingestion, compacted into `roles` via `finalize_staging`.
    staging: FxMap<RoleName, Vec<(u32, u32)>>,
}

impl CompactRoleStore {
    /// Stage an explicit role edge during ontology ingestion (`8 B/edge`, zero
    /// hash-map overhead per edge). Call [`Self::finalize_staging`] once loading
    /// finishes.
    #[inline]
    pub fn stage_explicit(&mut self, r: RoleName, a: IndividualName, b: IndividualName) {
        self.staging
            .entry(r)
            .or_default()
            .push((a.as_u32(), b.as_u32()));
    }

    /// Compact all staged explicit edges into flat `PSO` + `POS` CSRs with
    /// 1-bit explicit multiplicity flags and drop the staging buffers.
    pub fn finalize_staging(&mut self) {
        if self.staging.is_empty() {
            return;
        }
        let staged = std::mem::take(&mut self.staging);
        let mut fresh_roles: Vec<(RoleName, Vec<(u32, u32)>)> = Vec::new();
        for (r, raw) in staged {
            if let Some(existing) = self.roles.get_mut(&r) {
                for (a, b) in raw {
                    let next = existing.explicit_count(a, b) + 1;
                    existing.set_explicit_count(a, b, next);
                }
            } else {
                fresh_roles.push((r, raw));
            }
        }
        if fresh_roles.is_empty() {
            return;
        }
        fresh_roles.sort_unstable_by_key(|(r, _)| *r);
        let built: Vec<(RoleName, PerRoleStore)> = if fresh_roles.len() >= 2 {
            fresh_roles
                .into_par_iter()
                .map(|(r, raw)| (r, PerRoleStore::from_raw_explicit(raw)))
                .collect()
        } else {
            fresh_roles
                .into_iter()
                .map(|(r, raw)| (r, PerRoleStore::from_raw_explicit(raw)))
                .collect()
        };
        for (r, store) in built {
            self.roles.insert(r, store);
        }
    }

    /// Promote all pre-compacted explicit CSRs to live state at saturation start.
    pub fn promote_all_explicit_to_live(&mut self) {
        self.finalize_staging();
        for store in self.roles.values_mut() {
            store.promote_explicit_to_live();
        }
    }

    /// Promote all explicit edges into canonicalized live CSR edges using `remap`,
    /// emitting each unique canonical `(r, ra, rb)` edge in deterministic order.
    pub fn seed_all_canonical_live(
        &mut self,
        mut remap: impl FnMut(IndividualName) -> IndividualName,
        mut emit: impl FnMut(RoleName, IndividualName, IndividualName),
    ) {
        self.finalize_staging();
        let mut role_names: Vec<RoleName> = self.roles.keys().copied().collect();
        role_names.sort_unstable();
        for r in role_names {
            if let Some(store) = self.roles.get_mut(&r) {
                let live_pairs = store.seed_canonical_live(|raw| {
                    remap(IndividualName::from_raw(raw)).as_u32()
                });
                for (a, b) in live_pairs {
                    emit(r, IndividualName::from_raw(a), IndividualName::from_raw(b));
                }
            }
        }
    }

    /// Rewrite all live role edges incident to `drop` onto `keep` (used when
    /// `owl:sameAs` merges `drop` into `keep`). Calls `on_removed` for every
    /// edge stripped from `drop` and `on_added` for every strictly novel edge
    /// inserted on `keep` (both in deterministic role/pair order).
    pub fn remap_live_individual(
        &mut self,
        drop: IndividualName,
        keep: IndividualName,
        mut on_removed: impl FnMut(RoleName, IndividualName, IndividualName),
        mut on_added: impl FnMut(RoleName, IndividualName, IndividualName),
    ) {
        let drop_raw = drop.as_u32();
        let keep_raw = keep.as_u32();
        debug_assert_ne!(drop_raw, keep_raw);

        let mut role_names: Vec<RoleName> = self
            .roles
            .iter()
            .filter_map(|(&r, s)| {
                (s.has_source(drop_raw) || s.has_target(drop_raw)).then_some(r)
            })
            .collect();
        role_names.sort_unstable();

        let mut out_targets: Vec<u32> = Vec::new();
        let mut in_sources: Vec<u32> = Vec::new();
        for r in role_names {
            let Some(store) = self.roles.get_mut(&r) else {
                continue;
            };
            out_targets.clear();
            in_sources.clear();
            store.for_each_target(drop_raw, |y| out_targets.push(y));
            store.for_each_source(drop_raw, |x| {
                if x != drop_raw {
                    in_sources.push(x);
                }
            });
            for &y in &out_targets {
                if store.remove_live(drop_raw, y) {
                    on_removed(r, drop, IndividualName::from_raw(y));
                }
            }
            for &x in &in_sources {
                if store.remove_live(x, drop_raw) {
                    on_removed(r, IndividualName::from_raw(x), drop);
                }
            }
            for &y in &out_targets {
                let ny = if y == drop_raw { keep_raw } else { y };
                if store.insert_live(keep_raw, ny) {
                    on_added(r, keep, IndividualName::from_raw(ny));
                }
            }
            for &x in &in_sources {
                if store.insert_live(x, keep_raw) {
                    on_added(r, IndividualName::from_raw(x), keep);
                }
            }
        }
    }

    /// Reset all live derived role edges while preserving explicit edges.
    pub fn reset_all_live_to_unseeded(&mut self) {
        for store in self.roles.values_mut() {
            store.reset_live_to_unseeded();
        }
        self.roles.retain(|_, s| s.explicit_unique_count > 0);
    }

    /// Compact all per-role delta overlays into flat CSR arrays.
    pub fn compact_all(&mut self) {
        for store in self.roles.values_mut() {
            store.compact();
        }
    }

    /// Lazily compact any role whose post-FBF delta overlay grew large.
    pub fn maybe_compact_all(&mut self) {
        for store in self.roles.values_mut() {
            store.maybe_compact();
        }
    }

    #[inline]
    #[must_use]
    pub fn role(&self, r: RoleName) -> Option<&PerRoleStore> {
        self.roles.get(&r)
    }

    #[inline]
    pub fn role_mut_or_default(&mut self, r: RoleName) -> &mut PerRoleStore {
        self.roles.entry(r).or_default()
    }

    #[inline]
    #[must_use]
    pub fn explicit_count(&self, r: RoleName, a: IndividualName, b: IndividualName) -> usize {
        self.roles
            .get(&r)
            .map_or(0, |s| s.explicit_count(a.as_u32(), b.as_u32()))
    }

    #[inline]
    #[must_use]
    pub fn has_explicit(&self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.roles
            .get(&r)
            .is_some_and(|s| s.has_explicit(a.as_u32(), b.as_u32()))
    }

    #[inline]
    pub fn set_explicit_count(
        &mut self,
        r: RoleName,
        a: IndividualName,
        b: IndividualName,
        new_count: usize,
    ) {
        if new_count == 0 {
            if let Some(s) = self.roles.get_mut(&r) {
                s.set_explicit_count(a.as_u32(), b.as_u32(), 0);
            }
        } else {
            self.roles
                .entry(r)
                .or_default()
                .set_explicit_count(a.as_u32(), b.as_u32(), new_count);
        }
    }

    #[inline]
    #[must_use]
    pub fn explicit_unique_len(&self) -> usize {
        self.roles.values().map(|s| s.explicit_unique_count).sum()
    }

    pub fn for_each_explicit(&self, mut f: impl FnMut(RoleName, IndividualName, IndividualName)) {
        let mut role_names: Vec<RoleName> = self.roles.keys().copied().collect();
        role_names.sort_unstable();
        for r in role_names {
            if let Some(store) = self.roles.get(&r) {
                store.for_each_explicit(|a, b| {
                    f(r, IndividualName::from_raw(a), IndividualName::from_raw(b));
                });
            }
        }
    }

    /// Visit every explicit `(r, a, b)` edge touching at least one individual in
    /// `members` in strictly ascending `(r, a, b)` order.
    pub fn for_each_explicit_touching(
        &self,
        members: &FxSet<u32>,
        mut f: impl FnMut(RoleName, IndividualName, IndividualName),
    ) {
        if members.is_empty() {
            return;
        }
        let mut role_names: Vec<RoleName> = self
            .roles
            .iter()
            .filter_map(|(&r, s)| (s.explicit_unique_count > 0).then_some(r))
            .collect();
        role_names.sort_unstable();
        for r in role_names {
            if let Some(store) = self.roles.get(&r) {
                store.for_each_explicit_touching(members, |a, b| {
                    f(r, IndividualName::from_raw(a), IndividualName::from_raw(b));
                });
            }
        }
    }

    /// Visit every live `(r, a, b)` edge incident to `ind` (`a == ind` or
    /// `b == ind`) in deterministic role order.
    pub fn for_each_live_incident_to(
        &self,
        ind: IndividualName,
        mut f: impl FnMut(RoleName, IndividualName, IndividualName),
    ) {
        let raw = ind.as_u32();
        let mut role_names: Vec<RoleName> = self
            .roles
            .iter()
            .filter_map(|(&r, s)| (s.has_source(raw) || s.has_target(raw)).then_some(r))
            .collect();
        role_names.sort_unstable();
        for r in role_names {
            if let Some(store) = self.roles.get(&r) {
                store.for_each_target(raw, |y| {
                    f(r, ind, IndividualName::from_raw(y));
                });
                store.for_each_source(raw, |x| {
                    if x != raw {
                        f(r, IndividualName::from_raw(x), ind);
                    }
                });
            }
        }
    }

    #[inline]
    pub fn insert_live(&mut self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.roles
            .entry(r)
            .or_default()
            .insert_live(a.as_u32(), b.as_u32())
    }

    #[inline]
    pub fn remove_live(&mut self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.roles
            .get_mut(&r)
            .is_some_and(|s| s.remove_live(a.as_u32(), b.as_u32()))
    }

    #[inline]
    #[must_use]
    pub fn contains_live(&self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.roles
            .get(&r)
            .is_some_and(|s| s.contains_live(a.as_u32(), b.as_u32()))
    }

    #[inline]
    #[must_use]
    pub fn has_source(&self, r: RoleName, a: IndividualName) -> bool {
        self.roles
            .get(&r)
            .is_some_and(|s| s.has_source(a.as_u32()))
    }

    #[inline]
    #[must_use]
    pub fn has_target(&self, r: RoleName, b: IndividualName) -> bool {
        self.roles
            .get(&r)
            .is_some_and(|s| s.has_target(b.as_u32()))
    }

    #[inline]
    pub fn iter_roles(&self) -> impl Iterator<Item = (RoleName, &PerRoleStore)> + '_ {
        self.roles.iter().map(|(&r, s)| (r, s))
    }

    #[inline]
    #[must_use]
    pub fn total_live_edges(&self) -> usize {
        self.roles.values().map(PerRoleStore::live_edge_count).sum()
    }

    /// Approximate heap footprint in bytes across all per-role CSR & delta stores.
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        let mut total = self.roles.capacity() * std::mem::size_of::<(RoleName, PerRoleStore)>();
        for s in self.roles.values() {
            total += s.heap_bytes();
        }
        for v in self.staging.values() {
            total += v.capacity() * std::mem::size_of::<(u32, u32)>();
        }
        total
    }
}

// =========================================================== binary snapshot IO

const STORE_BIN_CHUNK_BYTES: usize = 64 * 1024;

fn write_u16_le(w: &mut impl std::io::Write, v: u16) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u32_le(w: &mut impl std::io::Write, v: u32) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u64_le(w: &mut impl std::io::Write, v: u64) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn read_u8(r: &mut impl std::io::Read) -> std::io::Result<u8> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    Ok(b[0])
}

fn read_u16_le(r: &mut impl std::io::Read) -> std::io::Result<u16> {
    let mut b = [0u8; 2];
    r.read_exact(&mut b)?;
    Ok(u16::from_le_bytes(b))
}

fn read_u32_le(r: &mut impl std::io::Read) -> std::io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn read_u64_le(r: &mut impl std::io::Read) -> std::io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_usize_checked(r: &mut impl std::io::Read) -> std::io::Result<usize> {
    let v = read_u64_le(r)?;
    usize::try_from(v).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "store binary length overflows usize",
        )
    })
}

fn write_u32_slice_le(w: &mut impl std::io::Write, slice: &[u32]) -> std::io::Result<()> {
    write_u64_le(w, slice.len() as u64)?;
    let mut buf = [0u8; STORE_BIN_CHUNK_BYTES];
    let elems = STORE_BIN_CHUNK_BYTES / 4;
    for chunk in slice.chunks(elems) {
        for (i, &val) in chunk.iter().enumerate() {
            buf[i * 4..i * 4 + 4].copy_from_slice(&val.to_le_bytes());
        }
        w.write_all(&buf[..chunk.len() * 4])?;
    }
    Ok(())
}

fn read_u32_vec_le(r: &mut impl std::io::Read) -> std::io::Result<Vec<u32>> {
    let len = read_usize_checked(r)?;
    let mut out = Vec::new();
    out.try_reserve_exact(len).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "store u32 vec length exceeds available memory",
        )
    })?;
    let mut buf = [0u8; STORE_BIN_CHUNK_BYTES];
    let elems = STORE_BIN_CHUNK_BYTES / 4;
    let mut remaining = len;
    while remaining > 0 {
        let take = remaining.min(elems);
        let bytes = &mut buf[..take * 4];
        r.read_exact(bytes)?;
        for b in bytes.chunks_exact(4) {
            out.push(u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
        }
        remaining -= take;
    }
    Ok(out)
}

fn write_u64_slice_le(w: &mut impl std::io::Write, slice: &[u64]) -> std::io::Result<()> {
    write_u64_le(w, slice.len() as u64)?;
    let mut buf = [0u8; STORE_BIN_CHUNK_BYTES];
    let elems = STORE_BIN_CHUNK_BYTES / 8;
    for chunk in slice.chunks(elems) {
        for (i, &val) in chunk.iter().enumerate() {
            buf[i * 8..i * 8 + 8].copy_from_slice(&val.to_le_bytes());
        }
        w.write_all(&buf[..chunk.len() * 8])?;
    }
    Ok(())
}

fn read_u64_vec_le(r: &mut impl std::io::Read) -> std::io::Result<Vec<u64>> {
    let len = read_usize_checked(r)?;
    let mut out = Vec::new();
    out.try_reserve_exact(len).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "store u64 vec length exceeds available memory",
        )
    })?;
    let mut buf = [0u8; STORE_BIN_CHUNK_BYTES];
    let elems = STORE_BIN_CHUNK_BYTES / 8;
    let mut remaining = len;
    while remaining > 0 {
        let take = remaining.min(elems);
        let bytes = &mut buf[..take * 8];
        r.read_exact(bytes)?;
        for b in bytes.chunks_exact(8) {
            out.push(u64::from_le_bytes([
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            ]));
        }
        remaining -= take;
    }
    Ok(out)
}

impl PagedBitset {
    pub(crate) fn write_binary(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_u64_le(w, self.len as u64)?;
        write_u32_slice_le(w, &self.synth)?;
        write_u64_le(w, self.pages.len() as u64)?;
        let non_empty: u64 = self.pages.iter().filter(|p| p.is_some()).count() as u64;
        write_u64_le(w, non_empty)?;
        let mut page_buf = [0u8; PAGE_WORDS * 8];
        for (idx, slot) in self.pages.iter().enumerate() {
            if let Some(page) = slot {
                write_u32_le(w, idx as u32)?;
                write_u16_le(w, page.count)?;
                for (wi, &word) in page.words.iter().enumerate() {
                    page_buf[wi * 8..wi * 8 + 8].copy_from_slice(&word.to_le_bytes());
                }
                w.write_all(&page_buf)?;
            }
        }
        Ok(())
    }

    pub(crate) fn read_binary(r: &mut impl std::io::Read) -> std::io::Result<Self> {
        let len = read_usize_checked(r)?;
        let synth_vec = read_u32_vec_le(r)?;
        let synth: SmallVec<[u32; 2]> = synth_vec.into_iter().collect();
        let pages_len = read_usize_checked(r)?;
        let non_empty = read_usize_checked(r)?;
        if non_empty > pages_len {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "paged bitset non-empty page count exceeds pages length",
            ));
        }
        let mut pages: Vec<Option<Box<BitPage>>> = Vec::new();
        pages.try_reserve_exact(pages_len).map_err(|_| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "paged bitset pages length exceeds available memory",
            )
        })?;
        pages.resize_with(pages_len, || None);

        let mut page_buf = [0u8; PAGE_WORDS * 8];
        let mut counted = synth.len();
        for _ in 0..non_empty {
            let idx = read_u32_le(r)? as usize;
            if idx >= pages_len {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "paged bitset page index out of bounds",
                ));
            }
            let count = read_u16_le(r)?;
            r.read_exact(&mut page_buf)?;
            let mut words = [0u64; PAGE_WORDS];
            let mut actual_ones = 0u32;
            for (wi, chunk) in page_buf.chunks_exact(8).enumerate() {
                let w = u64::from_le_bytes([
                    chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                ]);
                words[wi] = w;
                actual_ones += w.count_ones();
            }
            if actual_ones != u32::from(count) {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "paged bitset page popcount mismatch",
                ));
            }
            counted += usize::from(count);
            pages[idx] = Some(Box::new(BitPage { count, words }));
        }
        if counted != len {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "paged bitset total len mismatch",
            ));
        }
        Ok(Self { pages, synth, len })
    }
}

impl CompactClassStore {
    pub(crate) fn write_binary(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        // Explicit bitsets (sorted by ConceptName for determinism).
        let mut exp_keys: Vec<ConceptName> = self.explicit_bits.keys().copied().collect();
        exp_keys.sort_unstable();
        write_u64_le(w, exp_keys.len() as u64)?;
        for c in exp_keys {
            write_u32_le(w, c.as_u32())?;
            self.explicit_bits[&c].write_binary(w)?;
        }

        let mut ovf: Vec<(ConceptName, IndividualName, usize)> = self
            .explicit_overflow
            .iter()
            .map(|(&(c, a), &cnt)| (c, a, cnt))
            .collect();
        ovf.sort_unstable();
        write_u64_le(w, ovf.len() as u64)?;
        for (c, a, cnt) in ovf {
            write_u32_le(w, c.as_u32())?;
            write_u32_le(w, a.as_u32())?;
            write_u64_le(w, cnt as u64)?;
        }
        write_u64_le(w, self.explicit_unique_len as u64)?;

        // Dense concept slots.
        let slot_raws: Vec<u32> = self.slot_to_concept.iter().map(|c| c.as_u32()).collect();
        write_u32_slice_le(w, &slot_raws)?;

        // Live forward index (by_concept).
        let mut live_keys: Vec<ConceptName> = self.by_concept.keys().copied().collect();
        live_keys.sort_unstable();
        write_u64_le(w, live_keys.len() as u64)?;
        for c in live_keys {
            write_u32_le(w, c.as_u32())?;
            self.by_concept[&c].write_binary(w)?;
        }

        // Live reverse index (by_ind).
        match &self.by_ind {
            ReverseClassStorage::BitMatrix {
                words_per_ind,
                words,
            } => {
                w.write_all(&[0u8])?;
                write_u64_le(w, *words_per_ind as u64)?;
                write_u64_slice_le(w, words)?;
            }
            ReverseClassStorage::SparseSlots(rows) => {
                w.write_all(&[1u8])?;
                write_u64_le(w, rows.len() as u64)?;
                for row in rows {
                    write_u32_slice_le(w, row)?;
                }
            }
        }

        self.active_inds.write_binary(w)?;

        let mut synth_keys: Vec<u32> = self.synth_by_ind.keys().copied().collect();
        synth_keys.sort_unstable();
        write_u64_le(w, synth_keys.len() as u64)?;
        for ind_raw in synth_keys {
            write_u32_le(w, ind_raw)?;
            let cs: Vec<u32> = self.synth_by_ind[&ind_raw]
                .iter()
                .map(|c| c.as_u32())
                .collect();
            write_u32_slice_le(w, &cs)?;
        }

        write_u64_le(w, self.live_len as u64)
    }

    pub(crate) fn read_binary(r: &mut impl std::io::Read) -> std::io::Result<Self> {
        let exp_len = read_usize_checked(r)?;
        let mut explicit_bits: FxMap<ConceptName, PagedBitset> =
            FxMap::with_capacity_and_hasher(exp_len.min(65_536), Default::default());
        for _ in 0..exp_len {
            let c = ConceptName::from_raw(read_u32_le(r)?);
            let bs = PagedBitset::read_binary(r)?;
            explicit_bits.insert(c, bs);
        }

        let ovf_len = read_usize_checked(r)?;
        let mut explicit_overflow: FxMap<(ConceptName, IndividualName), usize> =
            FxMap::with_capacity_and_hasher(ovf_len.min(65_536), Default::default());
        for _ in 0..ovf_len {
            let c = ConceptName::from_raw(read_u32_le(r)?);
            let a = IndividualName::from_raw(read_u32_le(r)?);
            let cnt = read_usize_checked(r)?;
            explicit_overflow.insert((c, a), cnt);
        }
        let explicit_unique_len = read_usize_checked(r)?;

        let slot_raws = read_u32_vec_le(r)?;
        let mut slot_to_concept = Vec::with_capacity(slot_raws.len());
        let mut concept_to_slot: FxMap<ConceptName, u32> =
            FxMap::with_capacity_and_hasher(slot_raws.len(), Default::default());
        for (idx, raw) in slot_raws.into_iter().enumerate() {
            let c = ConceptName::from_raw(raw);
            slot_to_concept.push(c);
            concept_to_slot.insert(c, idx as u32);
        }

        let live_keys_len = read_usize_checked(r)?;
        let mut by_concept: FxMap<ConceptName, PagedBitset> =
            FxMap::with_capacity_and_hasher(live_keys_len.min(65_536), Default::default());
        for _ in 0..live_keys_len {
            let c = ConceptName::from_raw(read_u32_le(r)?);
            let bs = PagedBitset::read_binary(r)?;
            by_concept.insert(c, bs);
        }

        let by_ind = match read_u8(r)? {
            0 => {
                let words_per_ind = read_usize_checked(r)?;
                if words_per_ind == 0 {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "bit-matrix words_per_ind cannot be zero",
                    ));
                }
                let words = read_u64_vec_le(r)?;
                if words.len() % words_per_ind != 0 {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "bit-matrix words length not divisible by words_per_ind",
                    ));
                }
                ReverseClassStorage::BitMatrix {
                    words_per_ind,
                    words,
                }
            }
            1 => {
                let n = read_usize_checked(r)?;
                let mut rows: Vec<SmallVec<[u32; 4]>> = Vec::new();
                rows.try_reserve_exact(n).map_err(|_| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "sparse class slots length exceeds available memory",
                    )
                })?;
                for _ in 0..n {
                    rows.push(read_u32_vec_le(r)?.into_iter().collect());
                }
                ReverseClassStorage::SparseSlots(rows)
            }
            _ => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "unknown ReverseClassStorage tag",
                ));
            }
        };

        let active_inds = PagedBitset::read_binary(r)?;

        let synth_len = read_usize_checked(r)?;
        let mut synth_by_ind: FxMap<u32, SmallVec<[ConceptName; 8]>> =
            FxMap::with_capacity_and_hasher(synth_len.min(65_536), Default::default());
        for _ in 0..synth_len {
            let ind_raw = read_u32_le(r)?;
            let cs: SmallVec<[ConceptName; 8]> = read_u32_vec_le(r)?
                .into_iter()
                .map(ConceptName::from_raw)
                .collect();
            synth_by_ind.insert(ind_raw, cs);
        }

        let live_len = read_usize_checked(r)?;
        Ok(Self {
            explicit_bits,
            explicit_overflow,
            explicit_unique_len,
            concept_to_slot,
            slot_to_concept,
            by_concept,
            by_ind,
            active_inds,
            synth_by_ind,
            live_len,
        })
    }
}

impl CsrIndex {
    fn write_binary(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        match &self.offsets {
            CsrOffsets::Empty => {
                w.write_all(&[0u8])?;
            }
            CsrOffsets::Dense(off) => {
                w.write_all(&[1u8])?;
                write_u32_slice_le(w, off)?;
            }
            CsrOffsets::Sparse { keys, offsets } => {
                w.write_all(&[2u8])?;
                write_u32_slice_le(w, keys)?;
                write_u32_slice_le(w, offsets)?;
            }
        }
        write_u32_slice_le(w, &self.values)
    }

    fn read_binary(r: &mut impl std::io::Read) -> std::io::Result<Self> {
        let tag = read_u8(r)?;
        let offsets = match tag {
            0 => CsrOffsets::Empty,
            1 => CsrOffsets::Dense(read_u32_vec_le(r)?),
            2 => {
                let keys = read_u32_vec_le(r)?;
                let off = read_u32_vec_le(r)?;
                if off.len() != keys.len() + 1 {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "sparse CSR offsets length mismatch",
                    ));
                }
                CsrOffsets::Sparse { keys, offsets: off }
            }
            _ => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "unknown CsrOffsets tag",
                ));
            }
        };
        let values = read_u32_vec_le(r)?;
        let val_len = values.len() as u32;
        match &offsets {
            CsrOffsets::Empty => {
                if !values.is_empty() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "empty CSR has non-empty values",
                    ));
                }
            }
            CsrOffsets::Dense(off) => {
                if off.is_empty() || off[0] != 0 || *off.last().unwrap() != val_len {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "dense CSR offset bounds mismatch",
                    ));
                }
                if off.windows(2).any(|w| w[0] > w[1]) {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "dense CSR offsets not monotonic",
                    ));
                }
            }
            CsrOffsets::Sparse { offsets: off, .. } => {
                if off.is_empty() || off[0] != 0 || *off.last().unwrap() != val_len {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "sparse CSR offset bounds mismatch",
                    ));
                }
                if off.windows(2).any(|w| w[0] > w[1]) {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "sparse CSR offsets not monotonic",
                    ));
                }
            }
        }
        Ok(Self { offsets, values })
    }
}

fn write_delta_map(
    map: &FxMap<u32, SmallVec<[u32; 4]>>,
    w: &mut impl std::io::Write,
) -> std::io::Result<()> {
    let mut keys: Vec<u32> = map.keys().copied().collect();
    keys.sort_unstable();
    write_u64_le(w, keys.len() as u64)?;
    for k in keys {
        write_u32_le(w, k)?;
        write_u32_slice_le(w, &map[&k])?;
    }
    Ok(())
}

type DeltaOverlayPair = (
    FxMap<u32, SmallVec<[u32; 4]>>,
    FxMap<u32, SmallVec<[u32; 4]>>,
    usize,
);

fn read_delta_map_with_inv(r: &mut impl std::io::Read) -> std::io::Result<DeltaOverlayPair> {
    let n = read_usize_checked(r)?;
    let mut fwd: FxMap<u32, SmallVec<[u32; 4]>> =
        FxMap::with_capacity_and_hasher(n.min(65_536), Default::default());
    let mut inv: FxMap<u32, SmallVec<[u32; 4]>> =
        FxMap::with_capacity_and_hasher(n.min(65_536), Default::default());
    let mut count = 0usize;
    for _ in 0..n {
        let a = read_u32_le(r)?;
        let mut bs: SmallVec<[u32; 4]> = read_u32_vec_le(r)?.into_iter().collect();
        bs.sort_unstable();
        bs.dedup();
        for &b in &bs {
            sorted_smallvec_insert(inv.entry(b).or_default(), a);
            count += 1;
        }
        if !bs.is_empty() {
            fwd.insert(a, bs);
        }
    }
    Ok((fwd, inv, count))
}

impl PerRoleStore {
    fn write_binary(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        self.pso.write_binary(w)?;
        self.pos.write_binary(w)?;
        write_u64_slice_le(w, &self.csr_explicit_bits)?;
        w.write_all(&[u8::from(self.live_seeded)])?;
        write_u64_le(w, self.live_edges as u64)?;

        write_delta_map(&self.delta_fwd, w)?;
        write_delta_map(&self.delta_removed_fwd, w)?;

        let mut ovr: Vec<(u32, u32, usize)> = self
            .explicit_overrides
            .iter()
            .map(|(&(a, b), &cnt)| (a, b, cnt))
            .collect();
        ovr.sort_unstable();
        write_u64_le(w, ovr.len() as u64)?;
        for (a, b, cnt) in ovr {
            write_u32_le(w, a)?;
            write_u32_le(w, b)?;
            write_u64_le(w, cnt as u64)?;
        }
        write_u64_le(w, self.explicit_unique_count as u64)
    }

    fn read_binary(r: &mut impl std::io::Read) -> std::io::Result<Self> {
        let pso = CsrIndex::read_binary(r)?;
        let pos = CsrIndex::read_binary(r)?;
        if pso.len() != pos.len() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "PerRoleStore PSO/POS edge count mismatch",
            ));
        }
        let csr_explicit_bits = read_u64_vec_le(r)?;
        if csr_explicit_bits.len() < pso.len().div_ceil(64) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "PerRoleStore csr_explicit_bits truncated",
            ));
        }
        let live_seeded = match read_u8(r)? {
            0 => false,
            1 => true,
            _ => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "invalid live_seeded bool",
                ));
            }
        };
        let live_edges = read_usize_checked(r)?;
        let (delta_fwd, delta_inv, delta_added_count) = read_delta_map_with_inv(r)?;
        let (delta_removed_fwd, delta_removed_inv, delta_removed_count) =
            read_delta_map_with_inv(r)?;

        let ovr_len = read_usize_checked(r)?;
        let mut explicit_overrides: FxMap<(u32, u32), usize> =
            FxMap::with_capacity_and_hasher(ovr_len.min(65_536), Default::default());
        for _ in 0..ovr_len {
            let a = read_u32_le(r)?;
            let b = read_u32_le(r)?;
            let cnt = read_usize_checked(r)?;
            explicit_overrides.insert((a, b), cnt);
        }
        let explicit_unique_count = read_usize_checked(r)?;

        Ok(Self {
            pso,
            pos,
            csr_explicit_bits,
            live_seeded,
            live_edges,
            delta_fwd,
            delta_inv,
            delta_removed_fwd,
            delta_removed_inv,
            delta_added_count,
            delta_removed_count,
            explicit_overrides,
            explicit_unique_count,
        })
    }
}

impl CompactRoleStore {
    pub(crate) fn write_binary(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        let mut role_keys: Vec<RoleName> = self.roles.keys().copied().collect();
        role_keys.sort_unstable();
        write_u64_le(w, role_keys.len() as u64)?;
        for r in role_keys {
            write_u32_le(w, r.as_u32())?;
            self.roles[&r].write_binary(w)?;
        }

        let mut staging_keys: Vec<RoleName> = self.staging.keys().copied().collect();
        staging_keys.sort_unstable();
        write_u64_le(w, staging_keys.len() as u64)?;
        for r in staging_keys {
            write_u32_le(w, r.as_u32())?;
            let edges = &self.staging[&r];
            write_u64_le(w, edges.len() as u64)?;
            for &(a, b) in edges {
                write_u32_le(w, a)?;
                write_u32_le(w, b)?;
            }
        }
        Ok(())
    }

    pub(crate) fn read_binary(r: &mut impl std::io::Read) -> std::io::Result<Self> {
        let roles_len = read_usize_checked(r)?;
        let mut roles: FxMap<RoleName, PerRoleStore> =
            FxMap::with_capacity_and_hasher(roles_len.min(65_536), Default::default());
        for _ in 0..roles_len {
            let role = RoleName::from_raw(read_u32_le(r)?);
            let store = PerRoleStore::read_binary(r)?;
            roles.insert(role, store);
        }

        let staging_len = read_usize_checked(r)?;
        let mut staging: FxMap<RoleName, Vec<(u32, u32)>> =
            FxMap::with_capacity_and_hasher(staging_len.min(65_536), Default::default());
        for _ in 0..staging_len {
            let role = RoleName::from_raw(read_u32_le(r)?);
            let edge_len = read_usize_checked(r)?;
            let mut edges = Vec::new();
            edges.try_reserve_exact(edge_len).map_err(|_| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "staging edge vec exceeds available memory",
                )
            })?;
            for _ in 0..edge_len {
                let a = read_u32_le(r)?;
                let b = read_u32_le(r)?;
                edges.push((a, b));
            }
            staging.insert(role, edges);
        }

        Ok(Self { roles, staging })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paged_bitset_insert_remove_intersects_and_synth() {
        let mut a = PagedBitset::default();
        let mut b = PagedBitset::default();
        assert!(a.insert(0));
        assert!(!a.insert(0));
        assert!(a.insert(4095));
        assert!(a.insert(4096));
        assert!(a.insert(100_000));
        assert!(a.insert(0x8000_0000));
        assert_eq!(a.len(), 5);
        assert_eq!(
            a.iter().collect::<Vec<_>>(),
            vec![0, 4095, 4096, 100_000, 0x8000_0000]
        );

        assert!(b.insert(4096));
        assert!(a.intersects(&b));
        assert!(a.remove(4096));
        assert!(!a.intersects(&b));
        assert!(b.insert(0x8000_0000));
        assert!(a.intersects(&b));
        assert!(a.remove(0x8000_0000));
        assert!(!a.intersects(&b));

        // Removing all elements in page 24 (100_000) frees that page.
        assert!(a.remove(100_000));
        assert!(a.pages[100_000 >> PAGE_SHIFT].is_none());
    }

    #[test]
    fn compact_class_store_bitmatrix_and_sparse_upgrade() {
        let mut cs = CompactClassStore::default();
        let ind = IndividualName::from_raw(42);
        let synth = IndividualName::from_raw(0x8000_0000);

        for raw in 0..600u32 {
            let c = ConceptName::from_raw(raw);
            cs.add_explicit(c, ind);
            assert!(cs.insert_live(c, ind));
            assert!(!cs.insert_live(c, ind));
        }
        // Duplicate explicit count tracking
        cs.add_explicit(ConceptName::from_raw(5), ind);
        assert_eq!(cs.explicit_count(ConceptName::from_raw(5), ind), 2);
        cs.set_explicit_count(ConceptName::from_raw(5), ind, 1);
        assert_eq!(cs.explicit_count(ConceptName::from_raw(5), ind), 1);
        cs.set_explicit_count(ConceptName::from_raw(5), ind, 0);
        assert_eq!(cs.explicit_count(ConceptName::from_raw(5), ind), 0);

        assert!(cs.insert_live(ConceptName::from_raw(10), synth));
        assert!(cs.contains_live(ConceptName::from_raw(10), synth));
        assert_eq!(cs.classes_of_vec(ind).len(), 600);
        assert!(cs.remove_live(ConceptName::from_raw(10), synth));
        assert!(!cs.has_any_class(synth));
    }

    #[test]
    fn compact_role_store_csr_delta_compaction_and_density() {
        let mut rs = CompactRoleStore::default();
        let r = RoleName::from_raw(0);
        let n = 100_000u32;
        for i in 0..n {
            rs.stage_explicit(
                r,
                IndividualName::from_raw(i),
                IndividualName::from_raw((i + 1) % n),
            );
        }
        // One duplicate explicit edge
        rs.stage_explicit(r, IndividualName::from_raw(7), IndividualName::from_raw(8));
        rs.finalize_staging();
        assert_eq!(
            rs.explicit_count(r, IndividualName::from_raw(7), IndividualName::from_raw(8)),
            2
        );
        assert_eq!(
            rs.explicit_count(r, IndividualName::from_raw(0), IndividualName::from_raw(1)),
            1
        );
        assert!(!rs.contains_live(r, IndividualName::from_raw(0), IndividualName::from_raw(1)));

        rs.promote_all_explicit_to_live();
        assert!(rs.contains_live(r, IndividualName::from_raw(0), IndividualName::from_raw(1)));
        assert_eq!(rs.total_live_edges(), n as usize);

        // Verify compact RAM footprint: <= 24 B/edge across PSO + POS + explicit bits!
        let bytes_per_edge = rs.heap_bytes() as f64 / (n as f64);
        assert!(
            bytes_per_edge <= 24.0,
            "expected <= 24 B/edge for 100k CSR role store, got {bytes_per_edge:.2} B/edge"
        );

        // Mutate via FBF delta overlay (tombstone + insert + re-insert)
        assert!(rs.remove_live(r, IndividualName::from_raw(0), IndividualName::from_raw(1)));
        assert!(!rs.contains_live(r, IndividualName::from_raw(0), IndividualName::from_raw(1)));
        assert!(!rs.has_source(r, IndividualName::from_raw(0)));
        assert!(rs.insert_live(r, IndividualName::from_raw(0), IndividualName::from_raw(99)));
        assert!(rs.contains_live(r, IndividualName::from_raw(0), IndividualName::from_raw(99)));
        assert!(rs.has_source(r, IndividualName::from_raw(0)));
        assert!(rs.insert_live(r, IndividualName::from_raw(0), IndividualName::from_raw(1)));
        assert_eq!(rs.role(r).unwrap().degree_fwd(0), 2);

        // Compact preserves exact edges & explicit counts
        rs.compact_all();
        assert!(rs.contains_live(r, IndividualName::from_raw(0), IndividualName::from_raw(1)));
        assert!(rs.contains_live(r, IndividualName::from_raw(0), IndividualName::from_raw(99)));
        assert_eq!(
            rs.explicit_count(r, IndividualName::from_raw(7), IndividualName::from_raw(8)),
            2
        );
        assert_eq!(
            rs.explicit_count(r, IndividualName::from_raw(0), IndividualName::from_raw(99)),
            0
        );
    }

    #[test]
    fn compact_role_store_preserves_explicit_across_canonical_remap_and_compact() {
        let mut rs = CompactRoleStore::default();
        let r = RoleName::from_raw(0);
        let a = IndividualName::from_raw(1);
        let b = IndividualName::from_raw(2);
        let c = IndividualName::from_raw(3);
        rs.stage_explicit(r, b, c);
        rs.stage_explicit(r, b, c);
        rs.stage_explicit(r, c, b);
        rs.finalize_staging();
        rs.promote_all_explicit_to_live();

        // Merge b -> a: live edges move to (a, c) and (c, a), while explicit
        // counts stay attached to original raw (b, c) and (c, b).
        let mut removed = Vec::new();
        let mut added = Vec::new();
        rs.remap_live_individual(
            b,
            a,
            |role, x, y| removed.push((role, x, y)),
            |role, x, y| added.push((role, x, y)),
        );
        assert_eq!(removed, vec![(r, b, c), (r, c, b)]);
        assert_eq!(added, vec![(r, a, c), (r, c, a)]);
        assert!(rs.contains_live(r, a, c));
        assert!(rs.contains_live(r, c, a));
        assert!(!rs.contains_live(r, b, c));
        assert_eq!(rs.explicit_count(r, b, c), 2);
        assert_eq!(rs.explicit_count(r, c, b), 1);
        assert_eq!(rs.explicit_count(r, a, c), 0);

        // Compact must preserve non-live explicit counts verbatim!
        rs.compact_all();
        assert!(rs.contains_live(r, a, c));
        assert!(rs.contains_live(r, c, a));
        assert!(!rs.contains_live(r, b, c));
        assert_eq!(rs.explicit_count(r, b, c), 2);
        assert_eq!(rs.explicit_count(r, c, b), 1);
        assert_eq!(rs.explicit_count(r, a, c), 0);

        // Reset to unseeded restores raw explicit edges cleanly.
        rs.reset_all_live_to_unseeded();
        assert_eq!(rs.explicit_count(r, b, c), 2);
        assert_eq!(rs.explicit_count(r, c, b), 1);
        assert_eq!(rs.total_live_edges(), 0);
    }
}
