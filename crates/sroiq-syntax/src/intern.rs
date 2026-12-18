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
        Self::hash_bytes(s.as_bytes())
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
    fn bytes_of(&self, id: u32) -> &[u8] {
        let idx = id as usize;
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        &self.bytes[start..end]
    }

    #[inline]
    fn hash_bytes(bytes: &[u8]) -> u64 {
        let mut h = FxHasher::default();
        // Match `str::hash` (`write(bytes)` + `write_u8(0xff)`) so `hash_bytes`
        // and `hash_str` produce identical hashes for any valid UTF-8 `&str`.
        h.write(bytes);
        h.write_u8(0xff);
        h.finish()
    }

    fn get_named_with_hash(&self, iri: &str, hash: u64) -> Option<IndividualName> {
        if self.named_buckets.is_empty() {
            return None;
        }
        let target = iri.as_bytes();
        let mask = self.named_buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.named_buckets[slot];
            if entry == Self::EMPTY {
                return None;
            }
            if self.bytes_of(entry) == target {
                return Some(IndividualName::from_raw(entry));
            }
            slot = (slot + 1) & mask;
        }
    }

    fn get_named(&self, iri: &str) -> Option<IndividualName> {
        self.get_named_with_hash(iri, Self::hash_str(iri))
    }

    fn contains_named(&self, iri: &str) -> bool {
        self.get_named(iri).is_some()
    }

    fn intern_named(&mut self, iri: &str) -> IndividualName {
        self.intern_named_with_hash(iri, Self::hash_str(iri))
    }

    fn intern_named_with_hash(&mut self, iri: &str, hash: u64) -> IndividualName {
        let target = iri.as_bytes();
        if !self.named_buckets.is_empty() {
            let mask = self.named_buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let entry = self.named_buckets[slot];
                if entry == Self::EMPTY {
                    if (self.named_len + 1) * 10 <= self.named_buckets.len() * 6 {
                        let id_u32 = self.push_string(iri);
                        self.named_buckets[slot] = id_u32;
                        self.named_len += 1;
                        return IndividualName::from_raw(id_u32);
                    }
                    break;
                }
                if self.bytes_of(entry) == target {
                    return IndividualName::from_raw(entry);
                }
                slot = (slot + 1) & mask;
            }
        }
        let new_cap = (self.named_buckets.len() * 2).max(64);
        self.rehash(new_cap);
        let id_u32 = self.push_string(iri);
        let mask = self.named_buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.named_buckets[slot] != Self::EMPTY {
            slot = (slot + 1) & mask;
        }
        self.named_buckets[slot] = id_u32;
        self.named_len += 1;
        IndividualName::from_raw(id_u32)
    }

    fn reserve(&mut self, additional_individuals: usize, additional_bytes: usize) {
        if additional_bytes > 0 {
            self.bytes.reserve(additional_bytes);
        }
        if additional_individuals > 0 {
            self.offsets.reserve(additional_individuals);
            let target_named = self.named_len.saturating_add(additional_individuals);
            let min_buckets = target_named
                .saturating_mul(10)
                .div_ceil(6)
                .max(64)
                .next_power_of_two();
            if min_buckets > self.named_buckets.len() {
                self.rehash(min_buckets);
            }
        }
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
            let b = self.bytes_of(entry);
            let mut slot = (Self::hash_bytes(b) as usize) & mask;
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
    concepts: Arc<SymbolInterner>,
    roles: Arc<SymbolInterner>,
    /// Equality of complete keys controls reuse; labels and digests never do.
    /// The legacy transformer supplies a bounded tree; shared lowering supplies
    /// shallow keys over already allocated child wrappers.
    structural_concepts: Arc<FxMap<Arc<Concept>, ConceptName>>,
    chain_auxiliaries: Arc<FxMap<ChainAuxiliary, RoleName>>,
    // Named IRIs and anonymous labels occupy disjoint semantic identities,
    // even when their displayed strings happen to match. IDs stay dense and
    // insertion ordered across both categories inside a contiguous UTF-8 arena.
    individual_arena: Arc<IndividualArena>,
    /// Document-local blank-node labels.  A label identifies one anonymous
    /// individual within a parsed document, while remaining disjoint from
    /// named IRIs even when the displayed strings match.
    anonymous_individuals_by_label: Arc<FxMap<Arc<str>, IndividualName>>,
    anonymous_individuals: Arc<FxSet<IndividualName>>,
    next_anonymous_individual_label: usize,
    /// Phase 10 chunk 1 — fourth disjoint id space for data properties.
    /// Kept as a separate sub-pool so a data-property IRI never collides
    /// with an object-property IRI of the same string.
    data_properties: Arc<StringInterner>,
    /// Phase 10 hardening — fifth disjoint id space for literals.
    /// Interning literals allows [`crate::clause::Term`] to be Copy.
    literals: Arc<LiteralInterner>,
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
            concepts: Arc::clone(&self.concepts),
            roles: Arc::clone(&self.roles),
            structural_concepts: Arc::clone(&self.structural_concepts),
            chain_auxiliaries: Arc::clone(&self.chain_auxiliaries),
            individual_arena: Arc::new(IndividualArena::default()),
            anonymous_individuals_by_label: Arc::new(FxMap::default()),
            anonymous_individuals: Arc::new(FxSet::default()),
            next_anonymous_individual_label: 0,
            data_properties: Arc::clone(&self.data_properties),
            literals: Arc::clone(&self.literals),
        }
    }

    pub fn intern_concept(&mut self, iri: &str) -> ConceptName {
        if let Some(id) = self.concepts.get(iri) {
            return ConceptName::from_raw(id);
        }
        ConceptName::from_raw(Arc::make_mut(&mut self.concepts).intern(iri))
    }

    pub fn intern_role(&mut self, iri: &str) -> RoleName {
        if let Some(id) = self.roles.get(iri) {
            return RoleName::from_raw(id);
        }
        RoleName::from_raw(Arc::make_mut(&mut self.roles).intern(iri))
    }

    pub fn intern_individual(&mut self, iri: &str) -> IndividualName {
        if let Some(id) = self.individual_arena.get_named(iri) {
            return id;
        }
        Arc::make_mut(&mut self.individual_arena).intern_named(iri)
    }

    /// Pre-compute the exact arena hash for a named individual IRI.
    ///
    /// Used by parallel ingestion workers to hash IRIs off the main thread and
    /// pass the precomputed hash to [`Self::intern_individual_with_hash`].
    #[inline]
    #[must_use]
    pub fn hash_individual_str(iri: &str) -> u64 {
        IndividualArena::hash_str(iri)
    }

    /// Intern a named individual IRI using a hash previously computed by
    /// [`Self::hash_individual_str`], avoiding redundant hashing during bulk
    /// parallel merge.
    #[inline]
    pub fn intern_individual_with_hash(&mut self, iri: &str, hash: u64) -> IndividualName {
        debug_assert_eq!(hash, IndividualArena::hash_str(iri));
        if let Some(id) = self.individual_arena.get_named_with_hash(iri, hash) {
            return id;
        }
        Arc::make_mut(&mut self.individual_arena).intern_named_with_hash(iri, hash)
    }

    /// Pre-allocate contiguous UTF-8 arena and hash-table capacity for bulk
    /// individual ingestion, eliminating repeated rehash passes.
    pub fn reserve_individuals(&mut self, additional_individuals: usize, additional_bytes: usize) {
        Arc::make_mut(&mut self.individual_arena)
            .reserve(additional_individuals, additional_bytes);
    }

    /// Steal-the-allocation variants — the OFN parser's prefix-name
    /// path already allocates an owned `String` for the expanded IRI,
    /// so we hand it straight to the interner instead of forcing a
    /// `Box::from` copy.
    pub fn intern_concept_owned(&mut self, iri: String) -> ConceptName {
        if let Some(id) = self.concepts.get(iri.as_str()) {
            return ConceptName::from_raw(id);
        }
        ConceptName::from_raw(Arc::make_mut(&mut self.concepts).intern_owned(iri))
    }

    pub fn intern_role_owned(&mut self, iri: String) -> RoleName {
        if let Some(id) = self.roles.get(iri.as_str()) {
            return RoleName::from_raw(id);
        }
        RoleName::from_raw(Arc::make_mut(&mut self.roles).intern_owned(iri))
    }

    pub fn intern_individual_owned(&mut self, iri: String) -> IndividualName {
        if let Some(id) = self.individual_arena.get_named(iri.as_str()) {
            return id;
        }
        Arc::make_mut(&mut self.individual_arena).intern_named(iri.as_str())
    }

    /// Phase 10 chunk 1 — intern a data-property IRI in the
    /// (disjoint) data-property pool.
    pub fn intern_data_property(&mut self, iri: &str) -> DataPropertyName {
        if let Some(id) = self.data_properties.get(iri) {
            return DataPropertyName::from_raw(id);
        }
        DataPropertyName::from_raw(Arc::make_mut(&mut self.data_properties).intern(iri))
    }

    /// Phase 10 hardening — intern a full Literal value.
    pub fn intern_literal(&mut self, l: Literal) -> LiteralId {
        if let Some(idx) = self.literals.pool.get_index_of(&l) {
            return LiteralId::from_raw(u32::try_from(idx).expect("interner overflow"));
        }
        LiteralId::from_raw(Arc::make_mut(&mut self.literals).intern(l))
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
        ConceptName::from_raw(
            Arc::make_mut(&mut self.concepts).anonymous("__sroiq:concept:"),
        )
    }

    /// Mint a fresh, synthetic role name. Less commonly needed than concepts,
    /// but provided for symmetry.
    pub fn intern_anonymous_role(&mut self) -> RoleName {
        RoleName::from_raw(Arc::make_mut(&mut self.roles).anonymous("__sroiq:role:"))
    }

    /// Mint a private concept with a preferred diagnostic label. No public
    /// IRI, existing or added later, can resolve to this symbol by spelling.
    pub fn intern_private_concept(&mut self, preferred: &str) -> ConceptName {
        ConceptName::from_raw(Arc::make_mut(&mut self.concepts).fresh(preferred))
    }

    /// Reuse a structural wrapper only when the COMPLETE expression agrees.
    /// Hash collisions affect bucket lookup, never logical identity. Cloning
    /// the interner retains this registry for incremental normalization.
    pub fn intern_structural_concept(&mut self, key: &Concept, preferred: &str) -> ConceptName {
        if let Some(&name) = self.structural_concepts.get(key) {
            return name;
        }
        let name = self.intern_private_concept(preferred);
        Arc::make_mut(&mut self.structural_concepts).insert(Arc::new(key.clone()), name);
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
        let name = RoleName::from_raw(Arc::make_mut(&mut self.roles).fresh(preferred));
        Arc::make_mut(&mut self.chain_auxiliaries).insert(key, name);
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
        let id = Arc::make_mut(&mut self.individual_arena).push_anonymous_label(label.as_ref());
        Arc::make_mut(&mut self.anonymous_individuals_by_label).insert(label, id);
        Arc::make_mut(&mut self.anonymous_individuals).insert(id);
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
        assert!(
            checkpoint <= self.literals.len(),
            "literal checkpoint exceeds pool"
        );
        if self.literals.len() > checkpoint {
            Arc::make_mut(&mut self.literals).truncate(checkpoint);
        }
    }

    /// Write all vocabulary tables (concepts, roles, contiguous individual
    /// arena + pre-hashed named lookup table, anonymous individual registries,
    /// data properties, and literals) in a deterministic, zero-`unsafe`
    /// little-endian binary format suitable for fast snapshot persistence.
    pub fn write_binary(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        write_symbol_interner(&self.concepts, w)?;
        write_symbol_interner(&self.roles, w)?;
        write_individual_arena(&self.individual_arena, w)?;

        let mut anon_labels: Vec<(&str, u32)> = self
            .anonymous_individuals_by_label
            .iter()
            .map(|(k, v)| (k.as_ref(), v.as_u32()))
            .collect();
        anon_labels.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(b.0)));
        write_u64_le(w, anon_labels.len() as u64)?;
        for (label, id) in anon_labels {
            write_str_bin(w, label)?;
            write_u32_le(w, id)?;
        }

        let mut anon_ids: Vec<u32> = self
            .anonymous_individuals
            .iter()
            .map(|id| id.as_u32())
            .collect();
        anon_ids.sort_unstable();
        write_u32_slice_le(w, &anon_ids)?;
        write_u64_le(w, self.next_anonymous_individual_label as u64)?;

        write_u64_le(w, self.data_properties.len() as u64)?;
        for id in 0..self.data_properties.len() {
            let s = self
                .data_properties
                .resolve(id as u32)
                .expect("dense data property id");
            write_str_bin(w, s)?;
        }

        write_u64_le(w, self.literals.len() as u64)?;
        for id in 0..self.literals.len() {
            let lit = self
                .literals
                .resolve(id as u32)
                .expect("dense literal id");
            write_str_bin(w, &lit.lexical)?;
            write_str_bin(w, lit.datatype.iri())?;
            match &lit.lang {
                Some(lang) => {
                    w.write_all(&[1u8])?;
                    write_str_bin(w, lang)?;
                }
                None => {
                    w.write_all(&[0u8])?;
                }
            }
        }
        Ok(())
    }

    /// Restore an [`Interner`] previously written by [`Self::write_binary`].
    ///
    /// Restores the contiguous [`IndividualArena`] bytes, offsets, and
    /// open-addressing bucket table directly in bulk without re-hashing or
    /// per-IRI heap allocation, while validating UTF-8 boundaries, offset
    /// monotonicity, and bucket bounds.
    pub fn read_binary(r: &mut impl std::io::Read) -> std::io::Result<Self> {
        let concepts = read_symbol_interner(r)?;
        let roles = read_symbol_interner(r)?;
        let individual_arena = read_individual_arena(r)?;
        let ind_count = individual_arena.len();

        let anon_label_count = read_usize_checked(r)?;
        let mut anonymous_individuals_by_label: FxMap<Arc<str>, IndividualName> =
            FxMap::with_capacity_and_hasher(anon_label_count.min(65_536), Default::default());
        for _ in 0..anon_label_count {
            let label = read_string_bin(r)?;
            let raw = read_u32_le(r)?;
            if (raw as usize) >= ind_count {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "anonymous individual label id out of arena bounds",
                ));
            }
            anonymous_individuals_by_label
                .insert(Arc::from(label), IndividualName::from_raw(raw));
        }

        let anon_ids = read_u32_vec_le(r)?;
        let mut anonymous_individuals: FxSet<IndividualName> =
            FxSet::with_capacity_and_hasher(anon_ids.len(), Default::default());
        for raw in anon_ids {
            if (raw as usize) >= ind_count {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "anonymous individual id out of arena bounds",
                ));
            }
            anonymous_individuals.insert(IndividualName::from_raw(raw));
        }
        let next_anonymous_individual_label = read_usize_checked(r)?;

        let dp_count = read_usize_checked(r)?;
        let mut data_properties = StringInterner::with_capacity(dp_count.min(65_536));
        for _ in 0..dp_count {
            let s = read_string_bin(r)?;
            data_properties.intern_owned(s);
        }

        let lit_count = read_usize_checked(r)?;
        let mut literals = LiteralInterner::new();
        for _ in 0..lit_count {
            let lexical = read_string_bin(r)?;
            let dt_iri = read_string_bin(r)?;
            let mut has_lang = [0u8; 1];
            r.read_exact(&mut has_lang)?;
            let lang = match has_lang[0] {
                0 => None,
                1 => Some(read_string_bin(r)?),
                _ => {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "invalid literal language flag",
                    ));
                }
            };
            let datatype = crate::datatype::Datatype::from_iri(&dt_iri);
            literals.intern(Literal {
                lexical,
                datatype,
                lang,
            });
        }

        Ok(Self {
            concepts: Arc::new(concepts),
            roles: Arc::new(roles),
            structural_concepts: Arc::new(FxMap::default()),
            chain_auxiliaries: Arc::new(FxMap::default()),
            individual_arena: Arc::new(individual_arena),
            anonymous_individuals_by_label: Arc::new(anonymous_individuals_by_label),
            anonymous_individuals: Arc::new(anonymous_individuals),
            next_anonymous_individual_label,
            data_properties: Arc::new(data_properties),
            literals: Arc::new(literals),
        })
    }
}

const BIN_CHUNK_BYTES: usize = 64 * 1024;

fn write_u32_le(w: &mut impl std::io::Write, v: u32) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u64_le(w: &mut impl std::io::Write, v: u64) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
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
            "binary length overflows usize",
        )
    })
}

fn write_str_bin(w: &mut impl std::io::Write, s: &str) -> std::io::Result<()> {
    write_u64_le(w, s.len() as u64)?;
    w.write_all(s.as_bytes())
}

fn read_string_bin(r: &mut impl std::io::Read) -> std::io::Result<String> {
    let len = read_usize_checked(r)?;
    let mut buf = Vec::new();
    buf.try_reserve_exact(len).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "string length exceeds available memory",
        )
    })?;
    buf.resize(len, 0);
    r.read_exact(&mut buf)?;
    String::from_utf8(buf)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

fn write_u32_slice_le(w: &mut impl std::io::Write, slice: &[u32]) -> std::io::Result<()> {
    write_u64_le(w, slice.len() as u64)?;
    let mut buf = [0u8; BIN_CHUNK_BYTES];
    let elems_per_chunk = BIN_CHUNK_BYTES / 4;
    for chunk in slice.chunks(elems_per_chunk) {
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
            "u32 array length exceeds available memory",
        )
    })?;
    let mut buf = [0u8; BIN_CHUNK_BYTES];
    let elems_per_chunk = BIN_CHUNK_BYTES / 4;
    let mut remaining = len;
    while remaining > 0 {
        let take = remaining.min(elems_per_chunk);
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
    let mut buf = [0u8; BIN_CHUNK_BYTES];
    let elems_per_chunk = BIN_CHUNK_BYTES / 8;
    for chunk in slice.chunks(elems_per_chunk) {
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
            "u64 array length exceeds available memory",
        )
    })?;
    let mut buf = [0u8; BIN_CHUNK_BYTES];
    let elems_per_chunk = BIN_CHUNK_BYTES / 8;
    let mut remaining = len;
    while remaining > 0 {
        let take = remaining.min(elems_per_chunk);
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

fn write_symbol_interner(sym: &SymbolInterner, w: &mut impl std::io::Write) -> std::io::Result<()> {
    write_u64_le(w, sym.labels.len() as u64)?;
    for label in &sym.labels {
        write_str_bin(w, label.as_ref())?;
    }
    let mut priv_ids: Vec<u32> = sym.private.iter().copied().collect();
    priv_ids.sort_unstable();
    write_u32_slice_le(w, &priv_ids)
}

fn read_symbol_interner(r: &mut impl std::io::Read) -> std::io::Result<SymbolInterner> {
    let count = read_usize_checked(r)?;
    let mut labels: Vec<Arc<str>> = Vec::new();
    labels.try_reserve_exact(count).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "symbol interner length exceeds available memory",
        )
    })?;
    for _ in 0..count {
        labels.push(Arc::from(read_string_bin(r)?));
    }
    let priv_ids = read_u32_vec_le(r)?;
    let mut private: FxSet<u32> =
        FxSet::with_capacity_and_hasher(priv_ids.len(), Default::default());
    for id in priv_ids {
        if (id as usize) >= count {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "private symbol id out of bounds",
            ));
        }
        private.insert(id);
    }
    let mut named: FxMap<Arc<str>, u32> =
        FxMap::with_capacity_and_hasher(count.saturating_sub(private.len()), Default::default());
    let mut private_labels: FxSet<Arc<str>> =
        FxSet::with_capacity_and_hasher(private.len(), Default::default());
    for (idx, label) in labels.iter().enumerate() {
        let id = u32::try_from(idx).map_err(|_| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, "symbol id overflow")
        })?;
        if private.contains(&id) {
            private_labels.insert(Arc::clone(label));
        } else {
            named.insert(Arc::clone(label), id);
        }
    }
    Ok(SymbolInterner {
        labels,
        named,
        private_labels,
        private,
    })
}

fn write_individual_arena(
    arena: &IndividualArena,
    w: &mut impl std::io::Write,
) -> std::io::Result<()> {
    write_u64_le(w, arena.bytes.len() as u64)?;
    w.write_all(&arena.bytes)?;
    write_u64_slice_le(w, &arena.offsets)?;
    write_u32_slice_le(w, &arena.named_buckets)?;
    write_u64_le(w, arena.named_len as u64)
}

fn read_individual_arena(r: &mut impl std::io::Read) -> std::io::Result<IndividualArena> {
    let bytes_len = read_usize_checked(r)?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(bytes_len).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "individual arena bytes length exceeds available memory",
        )
    })?;
    bytes.resize(bytes_len, 0);
    r.read_exact(&mut bytes)?;
    let full_str = std::str::from_utf8(&bytes)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;

    let offsets = read_u64_vec_le(r)?;
    if offsets.is_empty() || offsets[0] != 0 || offsets[offsets.len() - 1] != bytes_len as u64 {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "corrupt individual arena offsets header/trailer",
        ));
    }
    let mut prev = 0u64;
    for &off in &offsets {
        if off < prev || (off as usize) > bytes_len || !full_str.is_char_boundary(off as usize) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "non-monotonic or non-UTF8-boundary individual arena offset",
            ));
        }
        prev = off;
    }

    let count = offsets.len() - 1;
    let named_buckets = read_u32_vec_le(r)?;
    if !named_buckets.is_empty() && !named_buckets.len().is_power_of_two() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "individual arena named_buckets length must be a power of two",
        ));
    }
    let mut observed_named = 0usize;
    for &entry in &named_buckets {
        if entry != IndividualArena::EMPTY {
            if (entry as usize) >= count {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "individual arena bucket entry out of bounds",
                ));
            }
            observed_named += 1;
        }
    }
    let named_len = read_usize_checked(r)?;
    if named_len != observed_named {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "individual arena named_len does not match populated buckets",
        ));
    }
    Ok(IndividualArena {
        bytes,
        offsets,
        named_buckets,
        named_len,
    })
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
