//! Zero-AST streaming and parallel chunked RDF loader for high-scale OWL 2 RL
//! ingestion.
//!
//! Streams N-Triples, Turtle, and N-Quads directly from any [`std::io::BufRead`]
//! (or byte slice) into interned `u32` IDs ([`ConceptName`], [`RoleName`],
//! [`IndividualName`]) and a caller-provided [`StreamingAboxSink`], without
//! ever buffering `Vec<oxrdf::Triple>` or materializing `Vec<sroiq_syntax::Axiom>`
//! AST nodes for ABox triples.
//!
//! For N-Triples and N-Quads, a strictly W3C-compliant zero-allocation fast-path
//! byte-slice scanner handles ordinary IRI, blank-node, and unescaped-literal
//! lines with zero per-triple heap allocations, falling back transparently to
//! `oxttl` on `\u`/`\U` escapes, escaped literals, Unicode blank-node labels, or
//! malformed syntax so conformance and error reporting match `oxttl` exactly.
//!
//! Parallel ingestion ([`stream_ntriples_abox_parallel`],
//! [`stream_nquads_abox_parallel`], [`stream_ntriples_slice_parallel`],
//! [`stream_nquads_slice_parallel`]) partitions input into newline-aligned chunks,
//! parses, deduplicates, and pre-hashes IRIs concurrently across Rayon workers,
//! and merges chunks in strict input order so assigned IDs and sink events are
//! **100% deterministic across thread counts** and identical to sequential
//! ingestion.

use crate::rdf::RdfLoadError;
use oxrdf::{NamedOrBlankNode, Term, Triple};
use oxttl::{NQuadsParser, NTriplesParser, TurtleParser};
use rayon::prelude::*;
use sroiq_syntax::{ConceptName, FxMap, IndividualName, Interner, RoleName};
use std::io::BufRead;

const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
const RDF_FIRST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#first";
const RDF_REST: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest";

const RDFS_PREFIX: &str = "http://www.w3.org/2000/01/rdf-schema#";
const OWL_PREFIX: &str = "http://www.w3.org/2002/07/owl#";

const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_SAME_AS: &str = "http://www.w3.org/2002/07/owl#sameAs";
const OWL_DIFFERENT_FROM: &str = "http://www.w3.org/2002/07/owl#differentFrom";

/// Default per-chunk size (4 MiB) for parallel chunked N-Triples / N-Quads
/// ingestion.
const DEFAULT_PARALLEL_CHUNK_BYTES: usize = 4 * 1024 * 1024;
/// Default streaming batch cap (64 MiB) when reading from an arbitrary
/// [`BufRead`] in parallel mode, keeping peak extra RAM bounded on 100M+ triple
/// corpora.
const DEFAULT_PARALLEL_BATCH_BYTES: usize = 64 * 1024 * 1024;

/// Callback sink receiving interned ground ABox facts directly as triples
/// stream off disk, avoiding intermediate `Triple` and `Axiom` AST allocations.
pub trait StreamingAboxSink {
    /// Called for each ground `ClassAssertion(class, individual)`.
    fn on_class_assertion(&mut self, class: ConceptName, individual: IndividualName);

    /// Called for each ground `ObjectPropertyAssertion(role, subject, object)`.
    fn on_role_assertion(
        &mut self,
        role: RoleName,
        subject: IndividualName,
        object: IndividualName,
    );

    /// Called for each ground `SameIndividual([a, b])` (`owl:sameAs`).
    fn on_same_individual(&mut self, a: IndividualName, b: IndividualName) {
        let _ = (a, b);
    }

    /// Called for each ground `DifferentIndividuals([a, b])` (`owl:differentFrom`).
    fn on_different_individuals(&mut self, a: IndividualName, b: IndividualName) {
        let _ = (a, b);
    }
}

/// Configuration for zero-AST streaming ABox ingestion.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct StreamOptions {
    /// When `true` (default), class and object-property IRIs not already
    /// declared in `interner` are interned on the fly. When `false`, only
    /// classes and object properties already registered in `interner` from
    /// the TBox/RBox schema are routed to the sink.
    pub intern_undeclared_vocabulary: bool,
}

impl Default for StreamOptions {
    fn default() -> Self {
        Self {
            intern_undeclared_vocabulary: true,
        }
    }
}

/// Tuning options for parallel chunked N-Triples / N-Quads ingestion.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct ParallelStreamOptions {
    /// Core streaming options (vocabulary interning policy).
    pub stream: StreamOptions,
    /// Target byte size per parallel worker chunk (snapped to newline
    /// boundaries). Defaults to 4 MiB.
    pub chunk_bytes: usize,
    /// Maximum byte size buffered per reader batch in
    /// [`stream_ntriples_abox_parallel`] / [`stream_nquads_abox_parallel`].
    /// Defaults to 64 MiB.
    pub batch_bytes: usize,
}

impl Default for ParallelStreamOptions {
    fn default() -> Self {
        Self {
            stream: StreamOptions::default(),
            chunk_bytes: DEFAULT_PARALLEL_CHUNK_BYTES,
            batch_bytes: DEFAULT_PARALLEL_BATCH_BYTES,
        }
    }
}

/// Summary statistics returned by zero-AST streaming loaders.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct StreamingLoadStats {
    pub triples_scanned: usize,
    pub class_assertions: usize,
    pub role_assertions: usize,
    pub same_individual: usize,
    pub different_individuals: usize,
    pub skipped_non_abox: usize,
}

impl StreamingLoadStats {
    #[inline]
    fn add_assign(&mut self, other: Self) {
        self.triples_scanned += other.triples_scanned;
        self.class_assertions += other.class_assertions;
        self.role_assertions += other.role_assertions;
        self.same_individual += other.same_individual;
        self.different_individuals += other.different_individuals;
        self.skipped_non_abox += other.skipped_non_abox;
    }
}

// ============================================================================
// Sequential zero-AST streaming loaders (with zero-alloc NT/NQ fast path)
// ============================================================================

/// Stream N-Triples directly from `reader` into `interner` and `sink` with
/// zero `Vec<Triple>` / `Vec<Axiom>` buffering and zero per-triple `String`
/// allocations on the common fast path.
pub fn stream_ntriples_abox<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    stream_line_based_abox(reader, interner, sink, options, false)
}

/// Stream Turtle directly from `reader` into `interner` and `sink` with zero
/// `Vec<Triple>` / `Vec<Axiom>` buffering.
pub fn stream_turtle_abox<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    let mut stats = StreamingLoadStats::default();
    for item in TurtleParser::new().for_reader(reader) {
        let triple = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        dispatch_triple(&triple, interner, sink, options, &mut stats);
    }
    Ok(stats)
}

/// Stream N-Quads directly from `reader` into `interner` and `sink` (ignoring
/// graph labels) with zero `Vec<Quad>` / `Vec<Axiom>` buffering and zero
/// per-quad `String` allocations on the common fast path.
pub fn stream_nquads_abox<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    stream_line_based_abox(reader, interner, sink, options, true)
}

fn stream_line_based_abox<R: BufRead, S: StreamingAboxSink>(
    mut reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
    allow_graph: bool,
) -> Result<StreamingLoadStats, RdfLoadError> {
    let mut stats = StreamingLoadStats::default();
    let mut line_buf: Vec<u8> = Vec::with_capacity(512);
    loop {
        line_buf.clear();
        let n = reader
            .read_until(b'\n', &mut line_buf)
            .map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        if n == 0 {
            break;
        }
        process_single_line_seq(&line_buf, allow_graph, interner, sink, options, &mut stats)?;
    }
    Ok(stats)
}

#[inline]
fn process_single_line_seq<S: StreamingAboxSink>(
    line: &[u8],
    allow_graph: bool,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
    stats: &mut StreamingLoadStats,
) -> Result<(), RdfLoadError> {
    match parse_nt_or_nq_line_fast(line, allow_graph) {
        FastLine::EmptyOrComment => Ok(()),
        FastLine::Triple { subj, pred, obj } => {
            dispatch_fast_triple(subj, pred, obj, interner, sink, options, stats);
            Ok(())
        }
        FastLine::Fallback => {
            if allow_graph {
                for item in NQuadsParser::new().for_slice(line) {
                    let quad = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
                    let triple = Triple::new(quad.subject, quad.predicate, quad.object);
                    dispatch_triple(&triple, interner, sink, options, stats);
                }
            } else {
                for item in NTriplesParser::new().for_slice(line) {
                    let triple = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
                    dispatch_triple(&triple, interner, sink, options, stats);
                }
            }
            Ok(())
        }
    }
}

// ============================================================================
// Parallel chunked N-Triples / N-Quads ingestion (100% deterministic)
// ============================================================================

/// Parse and ingest an N-Triples byte slice in parallel across Rayon worker
/// threads, merging into `interner` and `sink` in strict input order.
///
/// Produces **100% identical** `ConceptName`, `RoleName`, `IndividualName` IDs,
/// [`StreamingLoadStats`], and sink emissions as [`stream_ntriples_abox`]
/// regardless of thread count or chunk boundaries.
pub fn stream_ntriples_slice_parallel<S: StreamingAboxSink>(
    bytes: &[u8],
    interner: &mut Interner,
    sink: &mut S,
    options: ParallelStreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    stream_slice_parallel_impl(bytes, false, interner, sink, options)
}

/// Parse and ingest an N-Quads byte slice in parallel across Rayon worker
/// threads (ignoring graph labels), merging into `interner` and `sink` in
/// strict input order.
pub fn stream_nquads_slice_parallel<S: StreamingAboxSink>(
    bytes: &[u8],
    interner: &mut Interner,
    sink: &mut S,
    options: ParallelStreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    stream_slice_parallel_impl(bytes, true, interner, sink, options)
}

/// Stream N-Triples from `reader` in bounded newline-aligned batches, parsing
/// and pre-hashing chunks concurrently across Rayon worker threads and merging
/// deterministically into `interner` and `sink`.
///
/// Keeps peak auxiliary batch RAM bounded by `options.batch_bytes` (default
/// 64 MiB) even for 100M+ triple corpora.
pub fn stream_ntriples_abox_parallel<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: ParallelStreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    stream_reader_parallel_impl(reader, false, interner, sink, options)
}

/// Stream N-Quads from `reader` in bounded newline-aligned batches, parsing
/// and pre-hashing chunks concurrently across Rayon worker threads and merging
/// deterministically into `interner` and `sink`.
pub fn stream_nquads_abox_parallel<R: BufRead, S: StreamingAboxSink>(
    reader: R,
    interner: &mut Interner,
    sink: &mut S,
    options: ParallelStreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    stream_reader_parallel_impl(reader, true, interner, sink, options)
}

fn stream_reader_parallel_impl<R: BufRead, S: StreamingAboxSink>(
    mut reader: R,
    allow_graph: bool,
    interner: &mut Interner,
    sink: &mut S,
    options: ParallelStreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    let chunk_bytes = options.chunk_bytes.max(1);
    let batch_target = options.batch_bytes.max(chunk_bytes);
    let mut batch_buf: Vec<u8> = Vec::with_capacity(batch_target.min(8 * 1024 * 1024));
    let mut total_stats = StreamingLoadStats::default();

    loop {
        batch_buf.clear();
        // Fill `batch_buf` up to `batch_target` bytes via raw `read` / `fill_buf`,
        // then extend to the next `\n` so every batch ends on a line boundary.
        while batch_buf.len() < batch_target {
            let avail = reader
                .fill_buf()
                .map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
            if avail.is_empty() {
                break;
            }
            let take = avail.len().min(batch_target - batch_buf.len());
            batch_buf.extend_from_slice(&avail[..take]);
            reader.consume(take);
        }
        if batch_buf.is_empty() {
            break;
        }
        if !batch_buf.ends_with(b"\n") {
            let _ = reader
                .read_until(b'\n', &mut batch_buf)
                .map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
        }
        let batch_stats =
            stream_slice_parallel_impl(&batch_buf, allow_graph, interner, sink, options)?;
        total_stats.add_assign(batch_stats);
    }

    Ok(total_stats)
}

fn split_newline_chunks(bytes: &[u8], chunk_bytes: usize) -> Vec<&[u8]> {
    if bytes.is_empty() {
        return Vec::new();
    }
    let step = chunk_bytes.max(1);
    let mut chunks = Vec::with_capacity(bytes.len() / step + 1);
    let mut start = 0usize;
    while start < bytes.len() {
        let mut end = (start + step).min(bytes.len());
        if end < bytes.len() {
            // Advance to include the newline terminating the line straddling `end`.
            match bytes[end..].iter().position(|&b| b == b'\n') {
                Some(rel) => end = end + rel + 1,
                None => end = bytes.len(),
            }
        }
        chunks.push(&bytes[start..end]);
        start = end;
    }
    chunks
}

fn stream_slice_parallel_impl<S: StreamingAboxSink>(
    bytes: &[u8],
    allow_graph: bool,
    interner: &mut Interner,
    sink: &mut S,
    options: ParallelStreamOptions,
) -> Result<StreamingLoadStats, RdfLoadError> {
    if bytes.is_empty() {
        return Ok(StreamingLoadStats::default());
    }
    let chunks = split_newline_chunks(bytes, options.chunk_bytes);
    if chunks.len() <= 1 || rayon::current_num_threads() <= 1 {
        let mut stats = StreamingLoadStats::default();
        for line in bytes.split_inclusive(|&b| b == b'\n') {
            process_single_line_seq(line, allow_graph, interner, sink, options.stream, &mut stats)?;
        }
        return Ok(stats);
    }

    // Parse, deduplicate, and pre-hash each chunk concurrently using an
    // immutable `&Interner` view for existing vocabulary resolution.
    let existing: &Interner = interner;
    let parsed_chunks: Result<Vec<ParsedChunk>, RdfLoadError> = chunks
        .par_iter()
        .map(|chunk| parse_chunk_worker(chunk, allow_graph, existing, options.stream))
        .collect();
    let parsed_chunks = parsed_chunks?;

    // Merge chunks in strict input order so assigned IDs and sink emissions are
    // 100% deterministic and identical to sequential execution.
    let mut total_stats = StreamingLoadStats::default();
    let mut concept_remap: Vec<ConceptName> = Vec::new();
    let mut role_remap: Vec<RoleName> = Vec::new();
    let mut ind_remap: Vec<IndividualName> = Vec::new();

    for chunk in parsed_chunks {
        total_stats.add_assign(chunk.stats);

        concept_remap.clear();
        concept_remap.reserve(chunk.new_concepts.len());
        for iri in &chunk.new_concepts {
            concept_remap.push(interner.intern_concept(iri));
        }

        role_remap.clear();
        role_remap.reserve(chunk.new_roles.len());
        for iri in &chunk.new_roles {
            role_remap.push(interner.intern_role(iri));
        }

        ind_remap.clear();
        let ind_count = chunk.local_inds.len();
        ind_remap.reserve(ind_count);
        for local_id in 0..ind_count {
            let (s, hash, is_blank) = chunk.local_inds.get(local_id);
            let global_id = if is_blank {
                interner.intern_anonymous_individual_with_label(s)
            } else {
                interner.intern_individual_with_hash(s, hash)
            };
            ind_remap.push(global_id);
        }

        for (c_ref, local_ind) in chunk.classes {
            let concept = match c_ref {
                LocalVocabRef::Existing(id) => ConceptName::from_raw(id),
                LocalVocabRef::New(idx) => concept_remap[idx as usize],
            };
            sink.on_class_assertion(concept, ind_remap[local_ind as usize]);
        }

        for (r_ref, local_s, local_o) in chunk.roles {
            let role = match r_ref {
                LocalVocabRef::Existing(id) => RoleName::from_raw(id),
                LocalVocabRef::New(idx) => role_remap[idx as usize],
            };
            sink.on_role_assertion(
                role,
                ind_remap[local_s as usize],
                ind_remap[local_o as usize],
            );
        }

        for (local_a, local_b) in chunk.same {
            sink.on_same_individual(ind_remap[local_a as usize], ind_remap[local_b as usize]);
        }

        for (local_a, local_b) in chunk.diff {
            sink.on_different_individuals(
                ind_remap[local_a as usize],
                ind_remap[local_b as usize],
            );
        }
    }

    Ok(total_stats)
}

#[derive(Copy, Clone)]
enum LocalVocabRef {
    Existing(u32),
    New(u32),
}

/// Thread-local compact individual arena storing both named IRIs and blank-node
/// labels in strict first-appearance order while keeping their lookup tables
/// disjoint and pre-computing exact [`Interner::hash_individual_str`] hashes.
struct LocalIndArena {
    bytes: Vec<u8>,
    offsets: Vec<u32>,
    hashes: Vec<u64>,
    is_blank: Vec<u8>,
    named_buckets: Vec<u32>,
    named_len: usize,
    blank_buckets: Vec<u32>,
    blank_len: usize,
}

impl LocalIndArena {
    const EMPTY: u32 = u32::MAX;

    fn with_estimated_bytes(chunk_len: usize) -> Self {
        let est_inds = (chunk_len / 256).clamp(64, 1 << 20);
        let bucket_cap = (est_inds * 2).next_power_of_two();
        Self {
            bytes: Vec::with_capacity(chunk_len / 4),
            offsets: {
                let mut v = Vec::with_capacity(est_inds + 1);
                v.push(0u32);
                v
            },
            hashes: Vec::with_capacity(est_inds),
            is_blank: Vec::with_capacity(est_inds),
            named_buckets: vec![Self::EMPTY; bucket_cap],
            named_len: 0,
            blank_buckets: Vec::new(),
            blank_len: 0,
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.hashes.len()
    }

    #[inline]
    fn bytes_of(&self, id: u32) -> &[u8] {
        let idx = id as usize;
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        &self.bytes[start..end]
    }

    #[inline]
    fn get(&self, idx: usize) -> (&str, u64, bool) {
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        let s = std::str::from_utf8(&self.bytes[start..end]).expect("local arena holds valid UTF-8");
        (s, self.hashes[idx], self.is_blank[idx] != 0)
    }

    #[inline]
    fn intern_named(&mut self, iri: &str) -> u32 {
        let hash = Interner::hash_individual_str(iri);
        let target = iri.as_bytes();
        let mask = self.named_buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.named_buckets[slot];
            if entry == Self::EMPTY {
                if (self.named_len + 1) * 10 <= self.named_buckets.len() * 6 {
                    let id = self.push(iri, hash, false);
                    self.named_buckets[slot] = id;
                    self.named_len += 1;
                    return id;
                }
                break;
            }
            if self.hashes[entry as usize] == hash && self.bytes_of(entry) == target {
                return entry;
            }
            slot = (slot + 1) & mask;
        }
        let new_cap = (self.named_buckets.len() * 2).max(64);
        self.rehash_named(new_cap);
        let id = self.push(iri, hash, false);
        let mask = self.named_buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.named_buckets[slot] != Self::EMPTY {
            slot = (slot + 1) & mask;
        }
        self.named_buckets[slot] = id;
        self.named_len += 1;
        id
    }

    #[inline]
    fn intern_blank(&mut self, label: &str) -> u32 {
        let hash = Interner::hash_individual_str(label);
        let target = label.as_bytes();
        if !self.blank_buckets.is_empty() {
            let mask = self.blank_buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let entry = self.blank_buckets[slot];
                if entry == Self::EMPTY {
                    if (self.blank_len + 1) * 10 <= self.blank_buckets.len() * 6 {
                        let id = self.push(label, hash, true);
                        self.blank_buckets[slot] = id;
                        self.blank_len += 1;
                        return id;
                    }
                    break;
                }
                if self.hashes[entry as usize] == hash && self.bytes_of(entry) == target {
                    return entry;
                }
                slot = (slot + 1) & mask;
            }
        }
        let new_cap = (self.blank_buckets.len() * 2).max(64);
        self.rehash_blank(new_cap);
        let id = self.push(label, hash, true);
        let mask = self.blank_buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.blank_buckets[slot] != Self::EMPTY {
            slot = (slot + 1) & mask;
        }
        self.blank_buckets[slot] = id;
        self.blank_len += 1;
        id
    }

    #[inline]
    fn push(&mut self, s: &str, hash: u64, is_blank: bool) -> u32 {
        let id = u32::try_from(self.hashes.len()).expect("chunk individual overflow");
        self.bytes.extend_from_slice(s.as_bytes());
        let end = u32::try_from(self.bytes.len()).expect("chunk byte arena overflow");
        self.offsets.push(end);
        self.hashes.push(hash);
        self.is_blank.push(u8::from(is_blank));
        id
    }

    fn rehash_named(&mut self, new_cap: usize) {
        let mut next = vec![Self::EMPTY; new_cap];
        let mask = new_cap - 1;
        for &entry in &self.named_buckets {
            if entry == Self::EMPTY {
                continue;
            }
            let mut slot = (self.hashes[entry as usize] as usize) & mask;
            while next[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            next[slot] = entry;
        }
        self.named_buckets = next;
    }

    fn rehash_blank(&mut self, new_cap: usize) {
        let mut next = vec![Self::EMPTY; new_cap];
        let mask = new_cap - 1;
        for &entry in &self.blank_buckets {
            if entry == Self::EMPTY {
                continue;
            }
            let mut slot = (self.hashes[entry as usize] as usize) & mask;
            while next[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            next[slot] = entry;
        }
        self.blank_buckets = next;
    }
}

struct ParsedChunk {
    stats: StreamingLoadStats,
    new_concepts: Vec<String>,
    new_concept_map: FxMap<String, u32>,
    new_roles: Vec<String>,
    new_role_map: FxMap<String, u32>,
    local_inds: LocalIndArena,
    classes: Vec<(LocalVocabRef, u32)>,
    roles: Vec<(LocalVocabRef, u32, u32)>,
    same: Vec<(u32, u32)>,
    diff: Vec<(u32, u32)>,
}

impl ParsedChunk {
    fn new(chunk_len: usize) -> Self {
        let est_triples = (chunk_len / 128).clamp(64, 1 << 20);
        Self {
            stats: StreamingLoadStats::default(),
            new_concepts: Vec::new(),
            new_concept_map: FxMap::default(),
            new_roles: Vec::new(),
            new_role_map: FxMap::default(),
            local_inds: LocalIndArena::with_estimated_bytes(chunk_len),
            classes: Vec::with_capacity(est_triples / 4),
            roles: Vec::with_capacity(est_triples),
            same: Vec::new(),
            diff: Vec::new(),
        }
    }

    #[inline]
    fn resolve_or_add_concept(
        &mut self,
        iri: &str,
        existing: &Interner,
        options: StreamOptions,
    ) -> Option<LocalVocabRef> {
        if let Some(c) = existing.get_concept(iri) {
            return Some(LocalVocabRef::Existing(c.as_u32()));
        }
        if !options.intern_undeclared_vocabulary {
            return None;
        }
        if let Some(&idx) = self.new_concept_map.get(iri) {
            return Some(LocalVocabRef::New(idx));
        }
        let idx = u32::try_from(self.new_concepts.len()).expect("chunk concept overflow");
        let owned = iri.to_owned();
        self.new_concepts.push(owned.clone());
        self.new_concept_map.insert(owned, idx);
        Some(LocalVocabRef::New(idx))
    }

    #[inline]
    fn resolve_or_add_role(
        &mut self,
        iri: &str,
        existing: &Interner,
        options: StreamOptions,
    ) -> Option<LocalVocabRef> {
        if let Some(r) = existing.get_role(iri) {
            return Some(LocalVocabRef::Existing(r.as_u32()));
        }
        if !options.intern_undeclared_vocabulary {
            return None;
        }
        if let Some(&idx) = self.new_role_map.get(iri) {
            return Some(LocalVocabRef::New(idx));
        }
        let idx = u32::try_from(self.new_roles.len()).expect("chunk role overflow");
        let owned = iri.to_owned();
        self.new_roles.push(owned.clone());
        self.new_role_map.insert(owned, idx);
        Some(LocalVocabRef::New(idx))
    }

    #[inline]
    fn intern_subject(&mut self, subj: FastSubject<'_>) -> u32 {
        match subj {
            FastSubject::Iri(iri) => self.local_inds.intern_named(iri),
            FastSubject::Blank(label) => self.local_inds.intern_blank(label),
        }
    }

    #[inline]
    fn dispatch_fast(
        &mut self,
        subj: FastSubject<'_>,
        pred: &str,
        obj: FastObject<'_>,
        existing: &Interner,
        options: StreamOptions,
    ) {
        self.stats.triples_scanned += 1;

        if pred == RDF_TYPE {
            let FastObject::Iri(cls_iri) = obj else {
                self.stats.skipped_non_abox += 1;
                return;
            };
            if cls_iri == OWL_THING || is_meta_vocabulary(cls_iri) {
                self.stats.skipped_non_abox += 1;
                return;
            }
            let Some(concept) = self.resolve_or_add_concept(cls_iri, existing, options) else {
                self.stats.skipped_non_abox += 1;
                return;
            };
            let ind = self.intern_subject(subj);
            self.classes.push((concept, ind));
            self.stats.class_assertions += 1;
            return;
        }

        if pred == OWL_SAME_AS {
            let obj_id = match obj {
                FastObject::Iri(iri) => self.local_inds.intern_named(iri),
                FastObject::Blank(label) => self.local_inds.intern_blank(label),
                FastObject::Literal => {
                    self.stats.skipped_non_abox += 1;
                    return;
                }
            };
            let subj_id = self.intern_subject(subj);
            self.same.push((subj_id, obj_id));
            self.stats.same_individual += 1;
            return;
        }

        if pred == OWL_DIFFERENT_FROM {
            let obj_id = match obj {
                FastObject::Iri(iri) => self.local_inds.intern_named(iri),
                FastObject::Blank(label) => self.local_inds.intern_blank(label),
                FastObject::Literal => {
                    self.stats.skipped_non_abox += 1;
                    return;
                }
            };
            let subj_id = self.intern_subject(subj);
            self.diff.push((subj_id, obj_id));
            self.stats.different_individuals += 1;
            return;
        }

        if is_meta_vocabulary(pred) {
            self.stats.skipped_non_abox += 1;
            return;
        }
        let obj_subj = match obj {
            FastObject::Iri(iri) => FastSubject::Iri(iri),
            FastObject::Blank(label) => FastSubject::Blank(label),
            FastObject::Literal => {
                self.stats.skipped_non_abox += 1;
                return;
            }
        };
        let Some(role) = self.resolve_or_add_role(pred, existing, options) else {
            self.stats.skipped_non_abox += 1;
            return;
        };
        let subj_id = self.intern_subject(subj);
        let obj_id = self.intern_subject(obj_subj);
        self.roles.push((role, subj_id, obj_id));
        self.stats.role_assertions += 1;
    }

    fn dispatch_oxrdf(&mut self, triple: &Triple, existing: &Interner, options: StreamOptions) {
        let subj = match &triple.subject {
            NamedOrBlankNode::NamedNode(n) => FastSubject::Iri(n.as_str()),
            NamedOrBlankNode::BlankNode(b) => FastSubject::Blank(b.as_str()),
        };
        let obj = match &triple.object {
            Term::NamedNode(n) => FastObject::Iri(n.as_str()),
            Term::BlankNode(b) => FastObject::Blank(b.as_str()),
            Term::Literal(_) => FastObject::Literal,
            #[allow(unreachable_patterns)]
            _ => FastObject::Literal,
        };
        self.dispatch_fast(subj, triple.predicate.as_str(), obj, existing, options);
    }
}

fn parse_chunk_worker(
    chunk: &[u8],
    allow_graph: bool,
    existing: &Interner,
    options: StreamOptions,
) -> Result<ParsedChunk, RdfLoadError> {
    let mut out = ParsedChunk::new(chunk.len());
    for line in chunk.split_inclusive(|&b| b == b'\n') {
        match parse_nt_or_nq_line_fast(line, allow_graph) {
            FastLine::EmptyOrComment => {}
            FastLine::Triple { subj, pred, obj } => {
                out.dispatch_fast(subj, pred, obj, existing, options);
            }
            FastLine::Fallback => {
                if allow_graph {
                    for item in NQuadsParser::new().for_slice(line) {
                        let quad = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
                        let triple = Triple::new(quad.subject, quad.predicate, quad.object);
                        out.dispatch_oxrdf(&triple, existing, options);
                    }
                } else {
                    for item in NTriplesParser::new().for_slice(line) {
                        let triple = item.map_err(|e| RdfLoadError::Parse(format!("{e}")))?;
                        out.dispatch_oxrdf(&triple, existing, options);
                    }
                }
            }
        }
    }
    Ok(out)
}

// ============================================================================
// Zero-allocation W3C N-Triples / N-Quads fast-path byte-slice scanner
// ============================================================================

#[derive(Copy, Clone)]
enum FastSubject<'a> {
    Iri(&'a str),
    Blank(&'a str),
}

#[derive(Copy, Clone)]
enum FastObject<'a> {
    Iri(&'a str),
    Blank(&'a str),
    Literal,
}

enum FastLine<'a> {
    EmptyOrComment,
    Triple {
        subj: FastSubject<'a>,
        pred: &'a str,
        obj: FastObject<'a>,
    },
    Fallback,
}

#[inline]
fn skip_ws(bytes: &[u8], mut pos: usize) -> usize {
    while pos < bytes.len() && (bytes[pos] == b' ' || bytes[pos] == b'\t') {
        pos += 1;
    }
    pos
}

/// Parse `<iri>` strictly without `\u`/`\U` escapes. Returns `None` on any
/// escape, forbidden IRI character, invalid UTF-8, or unclosed angle bracket
/// (triggering transparent `oxttl` fallback).
#[inline]
fn parse_fast_iri(bytes: &[u8], start: usize) -> Option<(&str, usize)> {
    if start >= bytes.len() || bytes[start] != b'<' {
        return None;
    }
    let mut i = start + 1;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'>' {
            let iri_bytes = &bytes[(start + 1)..i];
            if iri_bytes.is_empty() {
                return None;
            }
            let iri = std::str::from_utf8(iri_bytes).ok()?;
            return Some((iri, i + 1));
        }
        // Reject ASCII control/space, backslash escapes, and RFC 3987 / NT
        // disallowed IRIREF characters so `oxttl` handles escapes & validation.
        if b <= 0x20
            || matches!(
                b,
                b'<' | b'"' | b'{' | b'}' | b'|' | b'^' | b'`' | b'\\'
            )
        {
            return None;
        }
        i += 1;
    }
    None
}

/// Parse ASCII blank-node label `_:label` (falling back to `oxttl` for Unicode
/// labels or tricky `.`-delimited edges).
#[inline]
fn parse_fast_blank(bytes: &[u8], start: usize) -> Option<(&str, usize)> {
    if start + 2 >= bytes.len() || bytes[start] != b'_' || bytes[start + 1] != b':' {
        return None;
    }
    let label_start = start + 2;
    let first = bytes[label_start];
    if !(first.is_ascii_alphanumeric() || first == b'_') {
        return None;
    }
    let mut i = label_start + 1;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' || b == b'.' {
            i += 1;
        } else {
            break;
        }
    }
    // W3C N-Triples forbids a trailing `.` inside BLANK_NODE_LABEL (e.g. `_:a.`).
    if bytes[i - 1] == b'.' {
        return None;
    }
    // If immediately followed by non-ASCII byte, fall back to `oxttl`.
    if i < bytes.len() && bytes[i] >= 0x80 {
        return None;
    }
    let label = std::str::from_utf8(&bytes[label_start..i]).ok()?;
    Some((label, i))
}

/// Parse an unescaped N-Triples literal `"..."(@lang | ^^<dt>)?`.
/// Any backslash escape or malformed tail triggers `oxttl` fallback.
#[inline]
fn parse_fast_literal(bytes: &[u8], start: usize) -> Option<usize> {
    if start >= bytes.len() || bytes[start] != b'"' {
        return None;
    }
    let mut i = start + 1;
    let mut closed = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            // Verify literal body is valid UTF-8.
            std::str::from_utf8(&bytes[(start + 1)..i]).ok()?;
            i += 1;
            closed = true;
            break;
        }
        if b == b'\\' || b == b'\n' || b == b'\r' {
            return None;
        }
        i += 1;
    }
    if !closed {
        return None;
    }
    if i < bytes.len() && bytes[i] == b'@' {
        // Language tag: `[a-zA-Z]+ ('-' [a-zA-Z0-9]+)*`
        i += 1;
        let tag_start = i;
        while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
            i += 1;
        }
        if i == tag_start {
            return None;
        }
        while i < bytes.len() && bytes[i] == b'-' {
            i += 1;
            let sub_start = i;
            while i < bytes.len() && bytes[i].is_ascii_alphanumeric() {
                i += 1;
            }
            if i == sub_start {
                return None;
            }
        }
        if i < bytes.len() && !matches!(bytes[i], b' ' | b'\t' | b'.' | b'#') {
            return None;
        }
    } else if i + 2 <= bytes.len() && bytes[i] == b'^' && bytes[i + 1] == b'^' {
        let (_, next) = parse_fast_iri(bytes, i + 2)?;
        i = next;
    }
    Some(i)
}

#[inline]
fn parse_nt_or_nq_line_fast(raw_line: &[u8], allow_graph: bool) -> FastLine<'_> {
    let mut end = raw_line.len();
    while end > 0 && (raw_line[end - 1] == b'\n' || raw_line[end - 1] == b'\r') {
        end -= 1;
    }
    let line = &raw_line[..end];
    let pos = skip_ws(line, 0);
    if pos >= line.len() || line[pos] == b'#' {
        return FastLine::EmptyOrComment;
    }

    // Subject
    let (subj, pos) = if line[pos] == b'<' {
        let Some((iri, next)) = parse_fast_iri(line, pos) else {
            return FastLine::Fallback;
        };
        (FastSubject::Iri(iri), next)
    } else if line[pos] == b'_' {
        let Some((label, next)) = parse_fast_blank(line, pos) else {
            return FastLine::Fallback;
        };
        (FastSubject::Blank(label), next)
    } else {
        return FastLine::Fallback;
    };

    let pos = skip_ws(line, pos);
    // Predicate (must be IRI)
    let Some((pred, pos)) = parse_fast_iri(line, pos) else {
        return FastLine::Fallback;
    };

    let pos = skip_ws(line, pos);
    if pos >= line.len() {
        return FastLine::Fallback;
    }
    // Object
    let (obj, mut pos) = match line[pos] {
        b'<' => {
            let Some((iri, next)) = parse_fast_iri(line, pos) else {
                return FastLine::Fallback;
            };
            (FastObject::Iri(iri), next)
        }
        b'_' => {
            let Some((label, next)) = parse_fast_blank(line, pos) else {
                return FastLine::Fallback;
            };
            (FastObject::Blank(label), next)
        }
        b'"' => {
            let Some(next) = parse_fast_literal(line, pos) else {
                return FastLine::Fallback;
            };
            (FastObject::Literal, next)
        }
        _ => return FastLine::Fallback,
    };

    pos = skip_ws(line, pos);
    // Optional 4th graph label for N-Quads
    if allow_graph && pos < line.len() && line[pos] != b'.' {
        pos = match line[pos] {
            b'<' => {
                let Some((_, next)) = parse_fast_iri(line, pos) else {
                    return FastLine::Fallback;
                };
                next
            }
            b'_' => {
                let Some((_, next)) = parse_fast_blank(line, pos) else {
                    return FastLine::Fallback;
                };
                next
            }
            _ => return FastLine::Fallback,
        };
        pos = skip_ws(line, pos);
    }

    if pos >= line.len() || line[pos] != b'.' {
        return FastLine::Fallback;
    }
    pos = skip_ws(line, pos + 1);
    if pos < line.len() && line[pos] != b'#' {
        return FastLine::Fallback;
    }

    FastLine::Triple { subj, pred, obj }
}

// ============================================================================
// Shared dispatch helpers
// ============================================================================

#[inline]
fn intern_fast_subject(subj: FastSubject<'_>, interner: &mut Interner) -> IndividualName {
    match subj {
        FastSubject::Iri(iri) => interner.intern_individual(iri),
        FastSubject::Blank(label) => interner.intern_anonymous_individual_with_label(label),
    }
}

#[inline]
fn is_meta_vocabulary(iri: &str) -> bool {
    iri.starts_with(OWL_PREFIX)
        || iri.starts_with(RDFS_PREFIX)
        || iri == RDF_FIRST
        || iri == RDF_REST
}

#[inline]
fn dispatch_fast_triple<S: StreamingAboxSink>(
    subj: FastSubject<'_>,
    pred: &str,
    obj: FastObject<'_>,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
    stats: &mut StreamingLoadStats,
) {
    stats.triples_scanned += 1;

    if pred == RDF_TYPE {
        let FastObject::Iri(cls_iri) = obj else {
            stats.skipped_non_abox += 1;
            return;
        };
        if cls_iri == OWL_THING || is_meta_vocabulary(cls_iri) {
            stats.skipped_non_abox += 1;
            return;
        }
        let concept = if let Some(c) = interner.get_concept(cls_iri) {
            c
        } else if options.intern_undeclared_vocabulary {
            interner.intern_concept(cls_iri)
        } else {
            stats.skipped_non_abox += 1;
            return;
        };
        let ind = intern_fast_subject(subj, interner);
        sink.on_class_assertion(concept, ind);
        stats.class_assertions += 1;
        return;
    }

    if pred == OWL_SAME_AS {
        let obj_id = match obj {
            FastObject::Iri(iri) => interner.intern_individual(iri),
            FastObject::Blank(label) => interner.intern_anonymous_individual_with_label(label),
            FastObject::Literal => {
                stats.skipped_non_abox += 1;
                return;
            }
        };
        let subj_id = intern_fast_subject(subj, interner);
        sink.on_same_individual(subj_id, obj_id);
        stats.same_individual += 1;
        return;
    }

    if pred == OWL_DIFFERENT_FROM {
        let obj_id = match obj {
            FastObject::Iri(iri) => interner.intern_individual(iri),
            FastObject::Blank(label) => interner.intern_anonymous_individual_with_label(label),
            FastObject::Literal => {
                stats.skipped_non_abox += 1;
                return;
            }
        };
        let subj_id = intern_fast_subject(subj, interner);
        sink.on_different_individuals(subj_id, obj_id);
        stats.different_individuals += 1;
        return;
    }

    if is_meta_vocabulary(pred) {
        stats.skipped_non_abox += 1;
        return;
    }
    let obj_subj = match obj {
        FastObject::Iri(iri) => FastSubject::Iri(iri),
        FastObject::Blank(label) => FastSubject::Blank(label),
        FastObject::Literal => {
            stats.skipped_non_abox += 1;
            return;
        }
    };

    let role = if let Some(r) = interner.get_role(pred) {
        r
    } else if options.intern_undeclared_vocabulary {
        interner.intern_role(pred)
    } else {
        stats.skipped_non_abox += 1;
        return;
    };
    let subj_id = intern_fast_subject(subj, interner);
    let obj_id = intern_fast_subject(obj_subj, interner);
    sink.on_role_assertion(role, subj_id, obj_id);
    stats.role_assertions += 1;
}

#[inline]
fn dispatch_triple<S: StreamingAboxSink>(
    triple: &Triple,
    interner: &mut Interner,
    sink: &mut S,
    options: StreamOptions,
    stats: &mut StreamingLoadStats,
) {
    let subj = match &triple.subject {
        NamedOrBlankNode::NamedNode(n) => FastSubject::Iri(n.as_str()),
        NamedOrBlankNode::BlankNode(b) => FastSubject::Blank(b.as_str()),
    };
    let obj = match &triple.object {
        Term::NamedNode(n) => FastObject::Iri(n.as_str()),
        Term::BlankNode(b) => FastObject::Blank(b.as_str()),
        Term::Literal(_) => FastObject::Literal,
        #[allow(unreachable_patterns)]
        _ => FastObject::Literal,
    };
    dispatch_fast_triple(
        subj,
        triple.predicate.as_str(),
        obj,
        interner,
        sink,
        options,
        stats,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[derive(Default, Debug, PartialEq, Eq)]
    struct CollectSink {
        classes: Vec<(ConceptName, IndividualName)>,
        roles: Vec<(RoleName, IndividualName, IndividualName)>,
        same: Vec<(IndividualName, IndividualName)>,
        diff: Vec<(IndividualName, IndividualName)>,
    }

    impl StreamingAboxSink for CollectSink {
        fn on_class_assertion(&mut self, class: ConceptName, individual: IndividualName) {
            self.classes.push((class, individual));
        }

        fn on_role_assertion(
            &mut self,
            role: RoleName,
            subject: IndividualName,
            object: IndividualName,
        ) {
            self.roles.push((role, subject, object));
        }

        fn on_same_individual(&mut self, a: IndividualName, b: IndividualName) {
            self.same.push((a, b));
        }

        fn on_different_individuals(&mut self, a: IndividualName, b: IndividualName) {
            self.diff.push((a, b));
        }
    }

    #[test]
    fn streams_ntriples_and_turtle_without_ast() {
        let nt = r#"
# Leading comment
<http://ex.org/alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/Student> .
<http://ex.org/alice> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#NamedIndividual> .
<http://ex.org/alice> <http://ex.org/takesCourse> <http://ex.org/cs101> . # trailing comment
<http://ex.org/alice> <http://www.w3.org/2000/01/rdf-schema#label> "Alice"@en .
<http://ex.org/alice> <http://www.w3.org/2002/07/owl#sameAs> <http://ex.org/alice2> .
<http://ex.org/alice> <http://www.w3.org/2002/07/owl#differentFrom> <http://ex.org/bob> .
_:b1 <http://ex.org/takesCourse> <http://ex.org/cs101> .
<http://ex.org/escaped\u0041> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/Student> .
"#;
        let mut interner = Interner::new();
        let mut sink = CollectSink::default();
        let stats = stream_ntriples_abox(
            Cursor::new(nt.as_bytes()),
            &mut interner,
            &mut sink,
            StreamOptions::default(),
        )
        .unwrap();

        assert_eq!(stats.triples_scanned, 8);
        assert_eq!(stats.class_assertions, 2);
        assert_eq!(stats.role_assertions, 2);
        assert_eq!(stats.same_individual, 1);
        assert_eq!(stats.different_individuals, 1);
        assert_eq!(stats.skipped_non_abox, 2);
        assert_eq!(sink.classes.len(), 2);
        assert_eq!(sink.roles.len(), 2);
        assert_eq!(sink.same.len(), 1);
        assert_eq!(sink.diff.len(), 1);
        assert_eq!(
            interner.resolve_concept(sink.classes[0].0),
            Some("http://ex.org/Student")
        );
        assert_eq!(
            interner.resolve_individual(sink.classes[1].1),
            Some("http://ex.org/escapedA")
        );
        assert_eq!(
            interner.resolve_role(sink.roles[0].0),
            Some("http://ex.org/takesCourse")
        );
    }

    #[test]
    fn streams_turtle_strict_schema_filter() {
        let ttl = r#"
@prefix ex: <http://ex.org/> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
ex:a rdf:type ex:KnownClass , ex:UnknownClass ;
     ex:knownRole ex:b ;
     ex:unknownRole ex:c .
"#;
        let mut interner = Interner::new();
        interner.intern_concept("http://ex.org/KnownClass");
        interner.intern_role("http://ex.org/knownRole");
        let mut sink = CollectSink::default();
        let stats = stream_turtle_abox(
            Cursor::new(ttl.as_bytes()),
            &mut interner,
            &mut sink,
            StreamOptions {
                intern_undeclared_vocabulary: false,
            },
        )
        .unwrap();
        assert_eq!(stats.class_assertions, 1);
        assert_eq!(stats.role_assertions, 1);
        assert_eq!(stats.skipped_non_abox, 2);
    }

    #[test]
    fn parallel_ntriples_and_nquads_identical_to_sequential_across_thread_counts() {
        let mut nt = String::new();
        let mut nq = String::new();
        for i in 0..400 {
            let line_t = format!(
                "<http://ex.org/u{i}> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/Student> .\n\
                 <http://ex.org/u{i}> <http://ex.org/takesCourse> <http://ex.org/c{}> .\n\
                 <http://ex.org/u{i}> <http://ex.org/age> \"{}\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n\
                 _:bn{} <http://ex.org/knows> <http://ex.org/u{}> .\n",
                i % 25,
                18 + (i % 10),
                i % 40,
                (i + 7) % 400
            );
            nt.push_str(&line_t);
            let line_q = format!(
                "<http://ex.org/u{i}> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/Student> <http://ex.org/g{}> .\n\
                 <http://ex.org/u{i}> <http://ex.org/takesCourse> <http://ex.org/c{}> _:g{} .\n",
                i % 3,
                i % 25,
                i % 5
            );
            nq.push_str(&line_q);
            if i % 50 == 0 {
                nt.push_str(&format!(
                    "<http://ex.org/u{i}> <http://www.w3.org/2002/07/owl#sameAs> <http://ex.org/alias{i}> .\n\
                     <http://ex.org/u{i}> <http://www.w3.org/2002/07/owl#differentFrom> <http://ex.org/other{i}> .\n\
                     <http://ex.org/esc\\u0042{i}> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://ex.org/DynamicClass> .\n"
                ));
            }
        }

        // Sequential baseline for N-Triples
        let mut seq_interner = Interner::new();
        seq_interner.intern_concept("http://ex.org/Student");
        seq_interner.intern_role("http://ex.org/takesCourse");
        let mut seq_sink = CollectSink::default();
        let seq_stats = stream_ntriples_abox(
            Cursor::new(nt.as_bytes()),
            &mut seq_interner,
            &mut seq_sink,
            StreamOptions::default(),
        )
        .unwrap();

        for threads in [1usize, 2, 4] {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap();
            let (par_stats, par_sink, par_interner) = pool.install(|| {
                let mut interner = Interner::new();
                interner.intern_concept("http://ex.org/Student");
                interner.intern_role("http://ex.org/takesCourse");
                let mut sink = CollectSink::default();
                let opts = ParallelStreamOptions {
                    stream: StreamOptions::default(),
                    chunk_bytes: 2048,
                    batch_bytes: 8192,
                };
                let stats = stream_ntriples_abox_parallel(
                    Cursor::new(nt.as_bytes()),
                    &mut interner,
                    &mut sink,
                    opts,
                )
                .unwrap();
                (stats, sink, interner)
            });

            assert_eq!(par_stats, seq_stats, "stats mismatch at {threads} threads");
            assert_eq!(par_sink, seq_sink, "sink mismatch at {threads} threads");
            assert_eq!(
                par_interner.individual_count(),
                seq_interner.individual_count()
            );
            for raw in 0..seq_interner.individual_count() {
                let id = IndividualName::from_raw(raw as u32);
                assert_eq!(
                    par_interner.resolve_individual(id),
                    seq_interner.resolve_individual(id),
                    "individual {raw} mismatch at {threads} threads"
                );
                assert_eq!(
                    par_interner.is_anonymous_individual(id),
                    seq_interner.is_anonymous_individual(id)
                );
            }
        }

        // N-Quads sequential vs parallel parity
        let mut nq_seq_int = Interner::new();
        let mut nq_seq_sink = CollectSink::default();
        let nq_seq_stats = stream_nquads_abox(
            Cursor::new(nq.as_bytes()),
            &mut nq_seq_int,
            &mut nq_seq_sink,
            StreamOptions::default(),
        )
        .unwrap();

        let mut nq_par_int = Interner::new();
        let mut nq_par_sink = CollectSink::default();
        let nq_par_stats = stream_nquads_slice_parallel(
            nq.as_bytes(),
            &mut nq_par_int,
            &mut nq_par_sink,
            ParallelStreamOptions {
                stream: StreamOptions::default(),
                chunk_bytes: 2048,
                batch_bytes: 8192,
            },
        )
        .unwrap();
        assert_eq!(nq_par_stats, nq_seq_stats);
        assert_eq!(nq_par_sink, nq_seq_sink);
    }

    #[test]
    fn malformed_ntriples_rejected_in_both_seq_and_parallel() {
        let bad = "<http://ex.org/a> <http://ex.org/p> <http://ex.org/b>\n"; // missing dot
        let mut i1 = Interner::new();
        let mut s1 = CollectSink::default();
        assert!(
            stream_ntriples_abox(Cursor::new(bad.as_bytes()), &mut i1, &mut s1, StreamOptions::default())
                .is_err()
        );
        let mut i2 = Interner::new();
        let mut s2 = CollectSink::default();
        assert!(
            stream_ntriples_slice_parallel(
                bad.as_bytes(),
                &mut i2,
                &mut s2,
                ParallelStreamOptions {
                    chunk_bytes: 16,
                    ..ParallelStreamOptions::default()
                }
            )
            .is_err()
        );
    }
}
