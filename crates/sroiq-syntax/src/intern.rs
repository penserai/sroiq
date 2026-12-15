//! String interner for IRIs and other names.
//!
//! Hand-written rather than pulled from a crate so we can:
//!
//! - Hand out compact `u32` IDs (the matching engine and ground index lean on
//!   array-indexable IDs; see PLAN §4).
//! - Guarantee deterministic ID assignment: insertion order = ID order, full
//!   stop. No randomized hash, no shuffled rebuild.
//! - Share machinery between concept/role/individual sub-interners while
//!   keeping their ID spaces disjoint via the [`crate::name`] newtypes.

use crate::Concept;
use crate::collections::{FxMap, FxSet};
use crate::datatype::Literal;
use crate::name::{ConceptName, DataPropertyName, IndividualName, LiteralId, RoleName};
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// Maximum number of distinct names we can intern in one sub-pool. We hand out
pub const MAX_INTERNED: u32 = u32::MAX;

/// Pool of unique strings indexed by insertion order. The index is the ID.
#[derive(Default, Debug, Clone)]
pub struct StringInterner {
    pool: FxSet<Box<str>>,
}

/// Pool of unique literal values indexed by insertion order.
#[derive(Default, Debug, Clone)]
pub struct LiteralInterner {
    pool: FxSet<Literal>,
}

impl LiteralInterner {
    pub fn new() -> Self {
        Self::default()
    }

    /// Intern `l`, returning its stable `u32` ID.
    pub fn intern(&mut self, l: Literal) -> u32 {
        if let Some(idx) = self.pool.get_index_of(&l) {
            return u32::try_from(idx).expect("interner overflow");
        }
        let (idx, inserted) = self.pool.insert_full(l);
        debug_assert!(inserted);
        u32::try_from(idx).expect("interner overflow")
    }

    /// Resolve an ID back to its Literal.
    pub fn resolve(&self, id: u32) -> Option<&Literal> {
        self.pool.get_index(id as usize)
    }

    pub fn len(&self) -> usize {
        self.pool.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pool.is_empty()
    }

    /// Remove the insertion-ordered suffix above `len`. Literal IDs below the
    /// checkpoint remain stable because only the final entries are removed.
    fn truncate(&mut self, len: usize) {
        assert!(len <= self.pool.len(), "literal checkpoint exceeds pool");
        while self.pool.len() > len {
            let last = self.pool.len() - 1;
            self.pool.shift_remove_index(last);
        }
    }
}

impl StringInterner {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            pool: FxSet::with_capacity_and_hasher(cap, Default::default()),
        }
    }

    /// Intern `s`, returning its stable `u32` ID. Idempotent: interning the
    /// same string twice yields the same ID.
    ///
    /// # Panics
    ///
    /// If more than `u32::MAX` distinct strings are interned. In practice this
    /// is unreachable.
    pub fn intern(&mut self, s: &str) -> u32 {
        if let Some(idx) = self.pool.get_index_of(s) {
            return u32::try_from(idx).expect("interner overflow");
        }
        let (idx, inserted) = self.pool.insert_full(Box::from(s));
        debug_assert!(inserted, "miss-then-insert produced a duplicate");
        u32::try_from(idx).expect("interner overflow (> 2^32 distinct names)")
    }

    /// Owned-string variant of [`Self::intern`]. Caller has already
    /// allocated the bytes (e.g., from `format!` during prefix
    /// expansion); on miss we steal that allocation via
    /// `into_boxed_str` instead of copying it again. Saves one
    /// allocation per unique-IRI insertion — material when the parser
    /// processes a million-individual ABox.
    pub fn intern_owned(&mut self, s: String) -> u32 {
        if let Some(idx) = self.pool.get_index_of(s.as_str()) {
            return u32::try_from(idx).expect("interner overflow");
        }
        let (idx, inserted) = self.pool.insert_full(s.into_boxed_str());
        debug_assert!(inserted, "miss-then-insert produced a duplicate");
        u32::try_from(idx).expect("interner overflow (> 2^32 distinct names)")
    }

    /// Look up `s` without inserting.
    pub fn get(&self, s: &str) -> Option<u32> {
        self.pool
            .get_index_of(s)
            .map(|idx| u32::try_from(idx).expect("interner overflow"))
    }

    /// Mint a fresh entry with a synthetic, prefix-tagged label, guaranteed
    /// to produce a distinct ID on every call.
    ///
    /// Used by structural transformation to introduce fresh internal concept
    /// names. The synthetic label is never re-used; if an entry with the
    /// natural suffix already exists, the search probes upward until it
    /// finds an unused name.
    ///
    /// # Determinism
    ///
    /// Repeated runs that issue the same sequence of `intern_anonymous`
    /// calls — interleaved with the same `intern` calls — produce the same
    /// IDs.
    pub fn intern_anonymous(&mut self, prefix: &str) -> u32 {
        let mut n = self.pool.len();
        loop {
            let candidate = format!("{prefix}{n}");
            if !self.pool.contains(candidate.as_str()) {
                let (idx, inserted) = self.pool.insert_full(Box::from(candidate.as_str()));
                debug_assert!(inserted);
                return u32::try_from(idx).expect("interner overflow");
            }
            n += 1;
        }
    }

    /// Resolve a previously-issued ID back to its string. Returns `None` if
    /// the ID was never issued by this interner.
    pub fn resolve(&self, id: u32) -> Option<&str> {
        self.pool.get_index(id as usize).map(|s| &**s)
    }

    pub fn len(&self) -> usize {
        self.pool.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pool.is_empty()
    }
}

/// Public IRIs and private normalization labels share dense IDs, never identity.
/// A caller may introduce a public IRI equal to an earlier private display label.
/// Public lookup then returns a NEW public slot; the private symbol stays private.
#[derive(Default, Debug, Clone)]
struct SymbolInterner {
    labels: Vec<Arc<str>>,
    named: FxMap<Arc<str>, u32>,
    private_labels: FxSet<Arc<str>>,
    private: FxSet<u32>,
}

impl SymbolInterner {
    fn intern(&mut self, iri: &str) -> u32 {
        if let Some(&id) = self.named.get(iri) {
            return id;
        }
        self.insert_named(Arc::from(iri))
    }

    fn intern_owned(&mut self, iri: String) -> u32 {
        if let Some(&id) = self.named.get(iri.as_str()) {
            return id;
        }
        self.insert_named(Arc::from(iri))
    }

    fn insert_named(&mut self, iri: Arc<str>) -> u32 {
        let id = u32::try_from(self.labels.len()).expect("symbol interner overflow");
        self.labels.push(Arc::clone(&iri));
        self.named.insert(iri, id);
        id
    }

    fn fresh(&mut self, preferred: &str) -> u32 {
        let mut suffix = 0usize;
        let label = loop {
            let candidate = if suffix == 0 {
                preferred.to_owned()
            } else {
                format!("{preferred}#{suffix}")
            };
            if !self.named.contains_key(candidate.as_str())
                && !self.private_labels.contains(candidate.as_str())
            {
                break Arc::<str>::from(candidate);
            }
            suffix = suffix
                .checked_add(1)
                .expect("private symbol label overflow");
        };
        let id = u32::try_from(self.labels.len()).expect("symbol interner overflow");
        self.labels.push(Arc::clone(&label));
        self.private_labels.insert(label);
        self.private.insert(id);
        id
    }

    fn anonymous(&mut self, prefix: &str) -> u32 {
        self.fresh(&format!("{prefix}{}", self.labels.len()))
    }

    fn get(&self, iri: &str) -> Option<u32> {
        self.named.get(iri).copied()
    }

    fn resolve(&self, id: u32) -> Option<&str> {
        self.labels.get(id as usize).map(AsRef::as_ref)
    }

    fn is_public(&self, id: u32) -> bool {
        (id as usize) < self.labels.len() && !self.private.contains(&id)
    }

    fn is_private(&self, id: u32) -> bool {
        self.private.contains(&id)
    }

    fn len(&self) -> usize {
        self.labels.len()
    }
}

/// Full role-chain identity. The preferred display digest is deliberately absent.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ChainAuxiliary {
    chain: Arc<[RoleName]>,
    target: RoleName,
    prefix: usize,
}

/// Contiguous UTF-8 arena for individual IRIs and blank-node display labels.
///
/// Stores every individual's string bytes back-to-back in a single `Vec<u8>`
/// indexed by `offsets: Vec<u64>` (`offsets[id]..offsets[id + 1]`), with a
/// compact open-addressing `Vec<u32>` hash table (`u32::MAX` = empty slot,
/// deterministic `FxHasher`, load factor `≤ 0.65`) for named IRIs.
///
/// Eliminates millions of individual `Arc<str>` heap allocations and atomic
/// refcounts on multi-million-individual graphs while keeping named and
/// anonymous identities strictly disjoint.
#[derive(Clone, Debug)]
struct IndividualArena {
    bytes: Vec<u8>,
    /// `offsets.len() == count + 1`; string `id` is `bytes[offsets[id]..offsets[id + 1]]`.
    offsets: Vec<u64>,
    /// Open-addressing hash table mapping named IRI strings → `u32` ID (`u32::MAX` = empty).
    /// Anonymous individuals are stored in `bytes`/`offsets` for `resolve(id)`
    /// but are deliberately excluded from `named_buckets`.
    named_buckets: Vec<u32>,
    named_len: usize,
}

impl Default for IndividualArena {
    fn default() -> Self {
        Self {
            bytes: Vec::new(),
            offsets: vec![0u64],
            named_buckets: Vec::new(),
            named_len: 0,
        }
    }
}

impl IndividualArena {
    const EMPTY: u32 = u32::MAX;

    #[inline]
    fn hash_str(s: &str) -> u64 {
        let mut h = FxHasher::default();
        s.hash(&mut h);
        h.finish()
    }

    #[inline]
    fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    #[inline]
    fn resolve(&self, id: u32) -> Option<&str> {
        let idx = id as usize;
        if idx + 1 >= self.offsets.len() {
            return None;
        }
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        // All bytes appended to `self.bytes` come exclusively from valid `&str`.
        std::str::from_utf8(&self.bytes[start..end]).ok()
    }

    #[inline]
    fn slice_unchecked_valid(&self, id: u32) -> &str {
        let idx = id as usize;
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        debug_assert!(std::str::from_utf8(&self.bytes[start..end]).is_ok());
        std::str::from_utf8(&self.bytes[start..end]).expect("arena holds valid UTF-8")
    }

    fn get_named(&self, iri: &str) -> Option<IndividualName> {
        if self.named_buckets.is_empty() {
            return None;
        }
        let mask = self.named_buckets.len() - 1;
        let mut slot = (Self::hash_str(iri) as usize) & mask;
        loop {
            let entry = self.named_buckets[slot];
            if entry == Self::EMPTY {
                return None;
            }
            if self.slice_unchecked_valid(entry) == iri {
                return Some(IndividualName::from_raw(entry));
            }
            slot = (slot + 1) & mask;
        }
    }

    fn contains_named(&self, iri: &str) -> bool {
        self.get_named(iri).is_some()
    }

    fn intern_named(&mut self, iri: &str) -> IndividualName {
        if let Some(id) = self.get_named(iri) {
            return id;
        }
        if (self.named_len + 1) * 10 > self.named_buckets.len() * 6 {
            let new_cap = (self.named_buckets.len() * 2).max(64);
            self.rehash(new_cap);
        }
        let id_u32 = self.push_string(iri);
        let mask = self.named_buckets.len() - 1;
        let mut slot = (Self::hash_str(iri) as usize) & mask;
        while self.named_buckets[slot] != Self::EMPTY {
            slot = (slot + 1) & mask;
        }
        self.named_buckets[slot] = id_u32;
        self.named_len += 1;
        IndividualName::from_raw(id_u32)
    }

    /// Append an anonymous display label without registering it in `named_buckets`.
    fn push_anonymous_label(&mut self, label: &str) -> IndividualName {
        IndividualName::from_raw(self.push_string(label))
    }

    #[inline]
    fn push_string(&mut self, s: &str) -> u32 {
        let id = u32::try_from(self.len()).expect("individual interner overflow");
        assert!(id != Self::EMPTY, "individual interner overflow");
        self.bytes.extend_from_slice(s.as_bytes());
        self.offsets.push(self.bytes.len() as u64);
        id
    }

    fn rehash(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two());
        let mut new_buckets = vec![Self::EMPTY; new_cap];
        let mask = new_cap - 1;
        for &entry in &self.named_buckets {
            if entry == Self::EMPTY {
                continue;
            }
            let s = self.slice_unchecked_valid(entry);
            let mut slot = (Self::hash_str(s) as usize) & mask;
            while new_buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = entry;
        }
        self.named_buckets = new_buckets;
    }

    fn heap_bytes(&self) -> usize {
        self.bytes.capacity()
            + self.offsets.capacity() * std::mem::size_of::<u64>()
            + self.named_buckets.capacity() * std::mem::size_of::<u32>()
    }
}

/// Bundles per-kind sub-interners. Concepts, roles, and individuals each have
/// their own ID space — there is no aliasing across kinds, and the type system
/// (via [`ConceptName`], [`RoleName`], [`IndividualName`]) reflects that.
#[derive(Default, Debug, Clone)]
pub struct Interner {
    concepts: SymbolInterner,
    roles: SymbolInterner,
    /// Equality of complete keys controls reuse; labels and digests never do.
    /// The legacy transformer supplies a bounded tree; shared lowering supplies
    /// shallow keys over already allocated child wrappers.
    structural_concepts: FxMap<Arc<Concept>, ConceptName>,
    chain_auxiliaries: FxMap<ChainAuxiliary, RoleName>,
    // Named IRIs and anonymous labels occupy disjoint semantic identities,
    // even when their displayed strings happen to match. IDs stay dense and
    // insertion ordered across both categories inside a contiguous UTF-8 arena.
    individual_arena: IndividualArena,
    /// Document-local blank-node labels.  A label identifies one anonymous
    /// individual within a parsed document, while remaining disjoint from
    /// named IRIs even when the displayed strings match.
    anonymous_individuals_by_label: FxMap<Arc<str>, IndividualName>,
    anonymous_individuals: FxSet<IndividualName>,
    next_anonymous_individual_label: usize,
    /// Phase 10 chunk 1 — fourth disjoint id space for data properties.
    /// Kept as a separate sub-pool so a data-property IRI never collides
    /// with an object-property IRI of the same string.
    data_properties: StringInterner,
    /// Phase 10 hardening — fifth disjoint id space for literals.
    /// Interning literals allows [`crate::clause::Term`] to be Copy.
    literals: LiteralInterner,
}

impl Interner {
    pub fn new() -> Self {
        Self::default()
    }

    /// Approximate heap bytes occupied by the contiguous individual IRI arena.
    #[must_use]
    pub fn individual_arena_heap_bytes(&self) -> usize {
        self.individual_arena.heap_bytes()
    }

    /// Clone all non-individual vocabulary tables (concepts, roles, data
    /// properties, literals) with an empty individual table.
    ///
    /// Used by localized ABox incremental realization to construct a small
    /// connected-component sub-ontology without copying or scanning unrelated
    /// individuals from a large ABox.
    #[must_use]
    pub fn clone_without_individuals(&self) -> Self {
        Self {
            concepts: self.concepts.clone(),
            roles: self.roles.clone(),
            structural_concepts: self.structural_concepts.clone(),
            chain_auxiliaries: self.chain_auxiliaries.clone(),
            individual_arena: IndividualArena::default(),
            anonymous_individuals_by_label: FxMap::default(),
            anonymous_individuals: FxSet::default(),
            next_anonymous_individual_label: 0,
            data_properties: self.data_properties.clone(),
            literals: self.literals.clone(),
        }
    }

    pub fn intern_concept(&mut self, iri: &str) -> ConceptName {
        ConceptName::from_raw(self.concepts.intern(iri))
    }

    pub fn intern_role(&mut self, iri: &str) -> RoleName {
        RoleName::from_raw(self.roles.intern(iri))
    }

    pub fn intern_individual(&mut self, iri: &str) -> IndividualName {
        self.individual_arena.intern_named(iri)
    }

    /// Steal-the-allocation variants — the OFN parser's prefix-name
    /// path already allocates an owned `String` for the expanded IRI,
    /// so we hand it straight to the interner instead of forcing a
    /// `Box::from` copy.
    pub fn intern_concept_owned(&mut self, iri: String) -> ConceptName {
        ConceptName::from_raw(self.concepts.intern_owned(iri))
    }

    pub fn intern_role_owned(&mut self, iri: String) -> RoleName {
        RoleName::from_raw(self.roles.intern_owned(iri))
    }

    pub fn intern_individual_owned(&mut self, iri: String) -> IndividualName {
        self.individual_arena.intern_named(iri.as_str())
    }

    /// Phase 10 chunk 1 — intern a data-property IRI in the
    /// (disjoint) data-property pool.
    pub fn intern_data_property(&mut self, iri: &str) -> DataPropertyName {
        DataPropertyName::from_raw(self.data_properties.intern(iri))
    }

    /// Phase 10 hardening — intern a full Literal value.
    pub fn intern_literal(&mut self, l: Literal) -> LiteralId {
        LiteralId::from_raw(self.literals.intern(l))
    }

    /// Intern a semantic data value for a reasoning atom. Keep
    /// `intern_literal` for lexical identities and source preservation.
    pub fn intern_data_value(&mut self, literal: &Literal) -> LiteralId {
        let value = crate::datatype::CheckerRegistry::new().canonicalize_value(literal);
        self.intern_literal(value)
    }

    pub fn resolve_literal(&self, id: LiteralId) -> Option<&Literal> {
        self.literals.resolve(id.as_u32())
    }

    /// Mint a fresh, synthetic concept name not corresponding to any input
    /// IRI. Used by structural transformation in `sroiq-normalize` to
    /// introduce internal concept names for non-atomic subconcepts.
    pub fn intern_anonymous_concept(&mut self) -> ConceptName {
        ConceptName::from_raw(self.concepts.anonymous("__sroiq:concept:"))
    }

    /// Mint a fresh, synthetic role name. Less commonly needed than concepts,
    /// but provided for symmetry.
    pub fn intern_anonymous_role(&mut self) -> RoleName {
        RoleName::from_raw(self.roles.anonymous("__sroiq:role:"))
    }

    /// Mint a private concept with a preferred diagnostic label. No public
    /// IRI, existing or added later, can resolve to this symbol by spelling.
    pub fn intern_private_concept(&mut self, preferred: &str) -> ConceptName {
        ConceptName::from_raw(self.concepts.fresh(preferred))
    }

    /// Reuse a structural wrapper only when the COMPLETE expression agrees.
    /// Hash collisions affect bucket lookup, never logical identity. Cloning
    /// the interner retains this registry for incremental normalization.
    pub fn intern_structural_concept(&mut self, key: &Concept, preferred: &str) -> ConceptName {
        if let Some(&name) = self.structural_concepts.get(key) {
            return name;
        }
        let name = self.intern_private_concept(preferred);
        self.structural_concepts.insert(Arc::new(key.clone()), name);
        name
    }

    /// Reuse one EL cascade auxiliary for an exact chain, target and prefix.
    /// The caller shares the chain buffer across its auxiliaries. The complete
    /// key, rather than the preferred hash-derived label, determines equality.
    pub fn intern_chain_auxiliary(
        &mut self,
        chain: Arc<[RoleName]>,
        target: RoleName,
        prefix: usize,
        preferred: &str,
    ) -> RoleName {
        let key = ChainAuxiliary {
            chain,
            target,
            prefix,
        };
        if let Some(&name) = self.chain_auxiliaries.get(&key) {
            return name;
        }
        let name = RoleName::from_raw(self.roles.fresh(preferred));
        self.chain_auxiliaries.insert(key, name);
        name
    }

    pub fn is_public_concept(&self, name: ConceptName) -> bool {
        self.concepts.is_public(name.as_u32())
    }

    pub fn is_private_concept(&self, name: ConceptName) -> bool {
        self.concepts.is_private(name.as_u32())
    }

    pub fn is_public_role(&self, name: RoleName) -> bool {
        self.roles.is_public(name.as_u32())
    }

    pub fn is_private_role(&self, name: RoleName) -> bool {
        self.roles.is_private(name.as_u32())
    }

    /// Mint a fresh, synthetic individual name. Used by reasoning services
    /// (`is_satisfiable`, `is_subsumed_by`) to introduce a probe individual
    /// without colliding with any IRI in the ontology.
    pub fn intern_anonymous_individual(&mut self) -> IndividualName {
        let mut suffix = self
            .next_anonymous_individual_label
            .max(self.individual_arena.len());
        let label = loop {
            let candidate = format!("__sroiq:individual:{suffix}");
            if !self.individual_arena.contains_named(candidate.as_str())
                && !self
                    .anonymous_individuals_by_label
                    .contains_key(candidate.as_str())
            {
                break candidate;
            }
            suffix += 1;
        };
        self.next_anonymous_individual_label = suffix + 1;
        self.insert_anonymous_individual(Arc::from(label))
    }

    /// Intern a document-local blank-node label.
    ///
    /// OWL serialisations may mention the same anonymous individual many
    /// times.  Reusing the ID for a repeated label preserves that identity
    /// through parsing and subsequent format conversion.  The label cache is
    /// deliberately separate from named IRIs: a blank node and a named IRI
    /// with the same spelling are still different individuals.
    pub fn intern_anonymous_individual_with_label(&mut self, label: &str) -> IndividualName {
        if let Some(id) = self.anonymous_individuals_by_label.get(label) {
            return *id;
        }
        self.insert_anonymous_individual(Arc::from(label))
    }

    fn insert_anonymous_individual(&mut self, label: Arc<str>) -> IndividualName {
        let id = self.individual_arena.push_anonymous_label(label.as_ref());
        self.anonymous_individuals_by_label.insert(label, id);
        self.anonymous_individuals.insert(id);
        id
    }

    /// Whether this ID denotes a source/probe anonymous individual, independently
    /// of its display label. Cloning the interner preserves this identity.
    pub fn is_anonymous_individual(&self, individual: IndividualName) -> bool {
        self.anonymous_individuals.contains(&individual)
    }

    /// Whether this ID was explicitly interned as a named IRI. Out-of-range
    /// tableau-only witnesses are not named.
    pub fn is_named_individual(&self, individual: IndividualName) -> bool {
        (individual.as_u32() as usize) < self.individual_arena.len()
            && !self.is_anonymous_individual(individual)
    }

    pub fn get_concept(&self, iri: &str) -> Option<ConceptName> {
        self.concepts.get(iri).map(ConceptName::from_raw)
    }

    pub fn get_role(&self, iri: &str) -> Option<RoleName> {
        self.roles.get(iri).map(RoleName::from_raw)
    }

    pub fn get_individual(&self, iri: &str) -> Option<IndividualName> {
        self.individual_arena.get_named(iri)
    }

    pub fn get_anonymous_individual(&self, label: &str) -> Option<IndividualName> {
        self.anonymous_individuals_by_label.get(label).copied()
    }

    pub fn get_data_property(&self, iri: &str) -> Option<DataPropertyName> {
        self.data_properties
            .get(iri)
            .map(DataPropertyName::from_raw)
    }

    pub fn resolve_concept(&self, name: ConceptName) -> Option<&str> {
        self.concepts.resolve(name.as_u32())
    }

    pub fn resolve_role(&self, name: RoleName) -> Option<&str> {
        self.roles.resolve(name.as_u32())
    }

    pub fn resolve_individual(&self, name: IndividualName) -> Option<&str> {
        self.individual_arena.resolve(name.as_u32())
    }

    pub fn resolve_data_property(&self, name: DataPropertyName) -> Option<&str> {
        self.data_properties.resolve(name.as_u32())
    }

    pub fn concept_count(&self) -> usize {
        self.concepts.len()
    }

    pub fn role_count(&self) -> usize {
        self.roles.len()
    }

    pub fn individual_count(&self) -> usize {
        self.individual_arena.len()
    }

    pub fn data_property_count(&self) -> usize {
        self.data_properties.len()
    }

    pub fn literal_count(&self) -> usize {
        self.literals.len()
    }

    /// Restore the literal pool to an earlier insertion-count checkpoint.
    ///
    /// Callers must first remove every fact that cites IDs in the discarded
    /// suffix. Tableau bulk-rule cancellation uses this after rolling its
    /// trail back, preventing cancelled witness batches from leaking interned
    /// values into a reusable reasoner.
    pub fn truncate_literals(&mut self, checkpoint: usize) {
        self.literals.truncate(checkpoint);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anonymous_identity_is_explicit_and_survives_name_collisions_and_clones() {
        let mut interner = Interner::new();
        let blank = interner.intern_anonymous_individual();
        let displayed = interner.resolve_individual(blank).unwrap().to_owned();
        assert_eq!(interner.get_individual(&displayed), None);
        let named = interner.intern_individual(&displayed);
        assert_ne!(blank, named);
        assert!(interner.is_anonymous_individual(blank));
        assert!(!interner.is_named_individual(blank));
        assert!(interner.is_named_individual(named));
        assert_eq!(interner.get_individual(&displayed), Some(named));
        let mut cloned = interner.clone();
        let next = cloned.intern_anonymous_individual();
        assert_ne!(next, blank);
        assert!(cloned.is_anonymous_individual(blank));
        assert!(cloned.is_anonymous_individual(next));
        assert_eq!(cloned.intern_individual_owned(displayed), named);
        assert!(!cloned.is_named_individual(IndividualName::from_raw(100)));
    }

    #[test]
    fn anonymous_display_labels_remain_fresh_when_named_iris_take_counter_slots() {
        let mut interner = Interner::new();
        let named = interner.intern_individual("__sroiq:individual:1");
        let first = interner.intern_anonymous_individual();
        let second = interner.intern_anonymous_individual();
        assert_ne!(
            interner.resolve_individual(first),
            interner.resolve_individual(second)
        );
        assert!(interner.is_named_individual(named));
    }

    #[test]
    fn labelled_anonymous_individuals_are_idempotent_and_disjoint_from_named() {
        let mut interner = Interner::new();
        let blank = interner.intern_anonymous_individual_with_label("b0");
        let repeated = interner.intern_anonymous_individual_with_label("b0");
        assert_eq!(blank, repeated);
        assert!(interner.is_anonymous_individual(blank));
        assert_eq!(interner.resolve_individual(blank), Some("b0"));

        let named = interner.intern_individual("b0");
        assert_ne!(blank, named);
        assert!(interner.is_named_individual(named));
        assert_eq!(interner.intern_anonymous_individual_with_label("b0"), blank);
    }

    #[test]
    fn generated_anonymous_labels_skip_document_labels() {
        let mut interner = Interner::new();
        let labelled = interner.intern_anonymous_individual_with_label("__sroiq:individual:0");
        let generated = interner.intern_anonymous_individual();
        assert_ne!(labelled, generated);
        assert_eq!(
            interner.resolve_individual(generated),
            Some("__sroiq:individual:1")
        );
    }

    #[test]
    fn intern_is_idempotent() {
        let mut p = StringInterner::new();
        let a = p.intern("Pizza");
        let b = p.intern("Pizza");
        assert_eq!(a, b);
        assert_eq!(p.len(), 1);
    }

    #[test]
    fn distinct_strings_get_distinct_ids() {
        let mut p = StringInterner::new();
        let a = p.intern("Pizza");
        let b = p.intern("Topping");
        assert_ne!(a, b);
        assert_eq!(p.len(), 2);
    }

    #[test]
    fn ids_are_assigned_in_insertion_order() {
        // Determinism: PLAN §1.3 promises insertion-order = ID order.
        let mut p = StringInterner::new();
        assert_eq!(p.intern("a"), 0);
        assert_eq!(p.intern("b"), 1);
        assert_eq!(p.intern("c"), 2);
        // Re-interning does not change IDs.
        assert_eq!(p.intern("a"), 0);
        assert_eq!(p.intern("b"), 1);
    }

    #[test]
    fn resolve_round_trips() {
        let mut p = StringInterner::new();
        let id = p.intern("http://example.org/Pizza");
        assert_eq!(p.resolve(id), Some("http://example.org/Pizza"));
    }

    #[test]
    fn resolve_unknown_id_is_none() {
        let p = StringInterner::new();
        assert_eq!(p.resolve(0), None);
        assert_eq!(p.resolve(99_999), None);
    }

    #[test]
    fn get_without_inserting() {
        let mut p = StringInterner::new();
        assert_eq!(p.get("Pizza"), None);
        let id = p.intern("Pizza");
        assert_eq!(p.get("Pizza"), Some(id));
        assert_eq!(p.len(), 1);
    }

    #[test]
    fn typed_interner_segregates_id_spaces() {
        let mut interner = Interner::new();
        let c = interner.intern_concept("Cat");
        let r = interner.intern_role("eats");
        let i = interner.intern_individual("felix");

        // All three use raw ID 0 in their own pool — but the typed wrappers
        // make it impossible to confuse them at the type level.
        assert_eq!(c.as_u32(), 0);
        assert_eq!(r.as_u32(), 0);
        assert_eq!(i.as_u32(), 0);

        assert_eq!(interner.resolve_concept(c), Some("Cat"));
        assert_eq!(interner.resolve_role(r), Some("eats"));
        assert_eq!(interner.resolve_individual(i), Some("felix"));
    }

    #[test]
    fn typed_interner_round_trips_each_kind() {
        let mut interner = Interner::new();
        let c1 = interner.intern_concept("A");
        let c2 = interner.intern_concept("B");
        let c1_again = interner.intern_concept("A");
        assert_eq!(c1, c1_again);
        assert_ne!(c1, c2);
        assert_eq!(interner.concept_count(), 2);
        assert_eq!(interner.role_count(), 0);
        assert_eq!(interner.individual_count(), 0);
    }

    #[test]
    fn literal_suffix_truncation_preserves_ids_and_reuses_the_frontier() {
        let mut interner = Interner::new();
        let retained = interner.intern_literal(Literal::string_literal("retained"));
        let checkpoint = interner.literal_count();
        let discarded = interner.intern_literal(Literal::string_literal("discarded"));
        assert_eq!(discarded.as_u32(), checkpoint as u32);

        interner.truncate_literals(checkpoint);

        assert_eq!(
            interner.resolve_literal(retained).unwrap().lexical,
            "retained"
        );
        assert!(interner.resolve_literal(discarded).is_none());
        let reused = interner.intern_literal(Literal::string_literal("replacement"));
        assert_eq!(reused, discarded);
    }

    #[test]
    fn anonymous_intern_yields_unique_ids() {
        let mut p = StringInterner::new();
        let a = p.intern_anonymous("x:");
        let b = p.intern_anonymous("x:");
        let c = p.intern_anonymous("x:");
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_ne!(a, c);
    }

    #[test]
    fn anonymous_intern_resolves_to_synthetic_label() {
        let mut p = StringInterner::new();
        let a = p.intern_anonymous("x:");
        // The label encodes the pool index, so the first one ends in ":0".
        assert_eq!(p.resolve(a), Some("x:0"));
    }

    #[test]
    fn anonymous_avoids_existing_collisions() {
        let mut p = StringInterner::new();
        // Pre-load the natural-suffix candidate, forcing the probe to skip it.
        let preexisting = p.intern("x:0");
        let fresh = p.intern_anonymous("x:");
        assert_ne!(preexisting, fresh);
        assert_eq!(p.resolve(fresh), Some("x:1"));
    }

    #[test]
    fn anonymous_concept_and_role_are_distinct() {
        let mut interner = Interner::new();
        let c = interner.intern_anonymous_concept();
        let r = interner.intern_anonymous_role();
        // They live in different sub-pools — same raw u32 is ok.
        assert_eq!(c.as_u32(), 0);
        assert_eq!(r.as_u32(), 0);
        assert_eq!(interner.resolve_concept(c), Some("__sroiq:concept:0"));
        assert_eq!(interner.resolve_role(r), Some("__sroiq:role:0"));
    }

    #[test]
    fn deterministic_across_repeats() {
        // Two interners fed the same IRI sequence must hand out identical IDs.
        // This is the foundation of the byte-identical hierarchy promise.
        let inputs = [
            "Pizza",
            "Topping",
            "Margherita",
            "Cheese",
            "Pizza",
            "Tomato",
        ];
        let mut a = Interner::new();
        let mut b = Interner::new();
        for s in inputs {
            assert_eq!(
                a.intern_concept(s).as_u32(),
                b.intern_concept(s).as_u32(),
                "interners diverged on {s}"
            );
        }
    }
}

#[cfg(test)]
mod private_symbol_tests {
    use super::*;

    #[test]
    fn equal_keys_reuse_and_forced_digest_collisions_do_not_alias() {
        let mut i = Interner::new();
        let a = i.intern_concept("A");
        let b = i.intern_concept("B");
        let ka = Concept::And(vec![Concept::Named(a), Concept::Named(b)]);
        let kb = Concept::Or(vec![Concept::Named(a), Concept::Named(b)]);
        let display = "__sroiq:concept:0000000000000000";
        let user = i.intern_concept(display);
        let x = i.intern_structural_concept(&ka, display);
        let y = i.intern_structural_concept(&kb, display);
        assert_ne!(x, y);
        assert_ne!(x, user);
        assert_eq!(
            i.intern_structural_concept(&ka, "different diagnostic label"),
            x
        );
        assert_eq!(i.get_concept(display), Some(user));
        assert!(i.is_public_concept(user));
        assert!(i.is_private_concept(x) && i.is_private_concept(y));
        let count = i.concept_count();
        let mut cloned = i.clone();
        assert_eq!(cloned.intern_structural_concept(&kb, display), y);
        assert_eq!(cloned.concept_count(), count);
        assert!(!cloned.is_public_concept(ConceptName::from_raw(u32::MAX)));
    }

    #[test]
    fn later_public_iri_never_promotes_a_private_concept_or_role() {
        let mut i = Interner::new();
        let private = i.intern_anonymous_concept();
        let label = i.resolve_concept(private).unwrap().to_owned();
        assert_eq!(i.get_concept(&label), None);
        let public = i.intern_concept_owned(label.clone());
        assert_ne!(private, public);
        assert_eq!(i.get_concept(&label), Some(public));
        assert!(i.is_private_concept(private) && i.is_public_concept(public));
        let private = i.intern_anonymous_role();
        let label = i.resolve_role(private).unwrap().to_owned();
        assert_eq!(i.get_role(&label), None);
        let public = i.intern_role_owned(label.clone());
        assert_ne!(private, public);
        assert_eq!(i.get_role(&label), Some(public));
        assert!(i.is_private_role(private) && i.is_public_role(public));
    }

    #[test]
    fn chain_keys_survive_clone_and_colliding_display_names() {
        let mut i = Interner::new();
        let [a, b, c, d] = ["a", "b", "c", "d"].map(|n| i.intern_role(n));
        let label = "__sroiq:cascade:0000000000000000:1";
        let original = i.intern_role(label);
        let chain: Arc<[RoleName]> = vec![a, b, c].into();
        let first = i.intern_chain_auxiliary(chain.clone(), d, 1, label);
        let other_target = i.intern_chain_auxiliary(chain.clone(), c, 1, label);
        let other_prefix = i.intern_chain_auxiliary(chain.clone(), d, 2, label);
        let reversed = i.intern_chain_auxiliary(vec![c, b, a].into(), d, 1, label);
        let distinct = FxSet::from_iter([original, first, other_target, other_prefix, reversed]);
        assert_eq!(distinct.len(), 5);
        assert_eq!(i.get_role(label), Some(original));
        let mut copy = i.clone();
        let count = copy.role_count();
        assert_eq!(copy.intern_chain_auxiliary(chain, d, 1, label), first);
        assert_eq!(copy.role_count(), count);
        let private_label = copy.resolve_role(first).unwrap().to_owned();
        let user = copy.intern_role(&private_label);
        assert_ne!(user, first);
        assert!(copy.is_public_role(user) && copy.is_private_role(first));
    }
}
