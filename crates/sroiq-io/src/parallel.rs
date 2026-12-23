//! Parallel OFN parser — work-stealing variant of [`crate::ofn::parse`]
//! for ABox-heavy ontologies where the lexer dominates wall time.
//!
//! Strategy: parse the prefix declarations and `Ontology(...)` header
//! sequentially (small, deterministic), then split the axiom-list
//! body into byte-aligned chunks, parse each chunk on a rayon worker
//! with its own [`Interner`], and merge the per-chunk ontologies
//! back into a single result via per-kind ID remap tables.
//!
//! A lexical scan chooses boundaries between complete axioms and validates
//! the ontology wrapper. Inputs smaller than ~5 MB or with too few boundaries
//! use the sequential parser to avoid dispatch and merge overhead.
//!
//! See [`crate::ofn::parse`] for the sequential entry point and
//! shared OFN-coverage notes.

use crate::ofn::{
    ParseError, parse as parse_serial, parse_chunk_body, parse_prelude_capture, split_axiom_chunks,
};
use rayon::prelude::*;
use sroiq_syntax::{
    Axiom, Concept, ConceptName, DataPropertyName, IndividualName, Interner, Ontology, Role,
    RoleName, SubRoleExpression, datatype::DataRange,
};

/// Per-kind remap from a chunk-local ID space into the merged
/// master ID space. Each `Vec<u32>` is indexed by the local id and
/// holds the master id; the `Vec` length equals the chunk's
/// per-kind interner size.
///
/// `literals` is built but never read by the current `Axiom`
/// variants — `DataPropertyAssertion`/`DataHasValue` carry
/// `Literal` by value rather than by interned `LiteralId`. The
/// pool is still mirrored into the master interner so the chunk's
/// LiteralIds (used by clausifier-emitted `Atom::Literal`) remap
/// cleanly when downstream wires them in.
pub(crate) struct Remap {
    pub concepts: Vec<u32>,
    pub roles: Vec<u32>,
    pub individuals: Vec<u32>,
    pub data_properties: Vec<u32>,
    #[allow(dead_code)] // see struct doc
    pub literals: Vec<u32>,
}

impl Remap {
    /// Build a remap by re-interning every entry in `chunk`'s
    /// per-kind sub-interners into `master`. Walks each pool once
    /// in insertion order so the resulting master interner picks
    /// up new strings deterministically.
    pub(crate) fn build(
        master: &mut Interner,
        chunk: &Interner,
        preserve_anonymous_labels: bool,
    ) -> Self {
        let mut concepts = Vec::with_capacity(chunk.concept_count());
        for i in 0..chunk.concept_count() {
            let name = chunk
                .resolve_concept(ConceptName::from_raw(i as u32))
                .expect("local concept id must resolve");
            concepts.push(master.intern_concept(name).as_u32());
        }
        let mut roles = Vec::with_capacity(chunk.role_count());
        for i in 0..chunk.role_count() {
            let name = chunk
                .resolve_role(RoleName::from_raw(i as u32))
                .expect("local role id must resolve");
            roles.push(master.intern_role(name).as_u32());
        }
        let mut individuals = Vec::with_capacity(chunk.individual_count());
        for i in 0..chunk.individual_count() {
            let name = chunk
                .resolve_individual(IndividualName::from_raw(i as u32))
                .expect("local individual id must resolve");
            let individual = sroiq_syntax::IndividualName::from_raw(i as u32);
            individuals.push(if chunk.is_anonymous_individual(individual) {
                if preserve_anonymous_labels {
                    master.intern_anonymous_individual_with_label(name).as_u32()
                } else {
                    master.intern_anonymous_individual().as_u32()
                }
            } else {
                master.intern_individual(name).as_u32()
            });
        }
        let mut data_properties = Vec::with_capacity(chunk.data_property_count());
        for i in 0..chunk.data_property_count() {
            let name = chunk
                .resolve_data_property(DataPropertyName::from_raw(i as u32))
                .expect("local data-property id must resolve");
            data_properties.push(master.intern_data_property(name).as_u32());
        }
        let mut literals = Vec::with_capacity(chunk.literal_count());
        for i in 0..chunk.literal_count() {
            let lit = chunk
                .resolve_literal(sroiq_syntax::LiteralId::from_raw(i as u32))
                .expect("local literal id must resolve")
                .clone();
            literals.push(master.intern_literal(lit).as_u32());
        }
        Self {
            concepts,
            roles,
            individuals,
            data_properties,
            literals,
        }
    }

    #[inline]
    fn concept(&self, n: ConceptName) -> ConceptName {
        ConceptName::from_raw(self.concepts[n.as_u32() as usize])
    }
    #[inline]
    fn role_name(&self, n: RoleName) -> RoleName {
        RoleName::from_raw(self.roles[n.as_u32() as usize])
    }
    #[inline]
    fn individual(&self, n: IndividualName) -> IndividualName {
        IndividualName::from_raw(self.individuals[n.as_u32() as usize])
    }
    #[inline]
    fn data_property(&self, n: DataPropertyName) -> DataPropertyName {
        DataPropertyName::from_raw(self.data_properties[n.as_u32() as usize])
    }
    #[allow(dead_code)] // see [`Remap`] doc — wired for future LiteralId-bearing axiom shapes
    #[inline]
    fn literal(&self, n: sroiq_syntax::LiteralId) -> sroiq_syntax::LiteralId {
        sroiq_syntax::LiteralId::from_raw(self.literals[n.as_u32() as usize])
    }
}

/// Walk a [`Concept`] applying `remap` to every embedded
/// [`ConceptName`] / [`IndividualName`] / [`Role`].
pub(crate) fn remap_concept(c: Concept, remap: &Remap) -> Concept {
    match c {
        Concept::Top | Concept::Bottom => c,
        Concept::Named(n) => Concept::Named(remap.concept(n)),
        Concept::Nominal(n) => Concept::Nominal(remap.individual(n)),
        Concept::Not(inner) => Concept::Not(Box::new(remap_concept(*inner, remap))),
        Concept::And(parts) => {
            Concept::And(parts.into_iter().map(|p| remap_concept(p, remap)).collect())
        }
        Concept::Or(parts) => {
            Concept::Or(parts.into_iter().map(|p| remap_concept(p, remap)).collect())
        }
        Concept::Exists(r, inner) => {
            Concept::Exists(remap_role(r, remap), Box::new(remap_concept(*inner, remap)))
        }
        Concept::Forall(r, inner) => {
            Concept::Forall(remap_role(r, remap), Box::new(remap_concept(*inner, remap)))
        }
        Concept::AtLeast(n, r, inner) => Concept::AtLeast(
            n,
            remap_role(r, remap),
            Box::new(remap_concept(*inner, remap)),
        ),
        Concept::AtMost(n, r, inner) => Concept::AtMost(
            n,
            remap_role(r, remap),
            Box::new(remap_concept(*inner, remap)),
        ),
        Concept::HasSelf(r) => Concept::HasSelf(remap_role(r, remap)),
        Concept::DataSomeValuesFrom(p, dr) => {
            Concept::DataSomeValuesFrom(remap.data_property(p), remap_data_range(dr, remap))
        }
        Concept::DataAllValuesFrom(p, dr) => {
            Concept::DataAllValuesFrom(remap.data_property(p), remap_data_range(dr, remap))
        }
        Concept::DataHasValue(p, lit) => Concept::DataHasValue(
            remap.data_property(p),
            sroiq_syntax::datatype::Literal::clone(&lit),
        ),
        Concept::DataMinCardinality(n, p, dr) => {
            Concept::DataMinCardinality(n, remap.data_property(p), remap_data_range(dr, remap))
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            Concept::DataMaxCardinality(n, remap.data_property(p), remap_data_range(dr, remap))
        }
    }
}

#[inline]
pub(crate) fn remap_role(r: Role, remap: &Remap) -> Role {
    match r {
        Role::Atomic(n) => Role::Atomic(remap.role_name(n)),
        Role::Inverse(n) => Role::Inverse(remap.role_name(n)),
        Role::Top => Role::Top,
    }
}

#[inline]
pub(crate) fn remap_subrole(e: SubRoleExpression, remap: &Remap) -> SubRoleExpression {
    match e {
        SubRoleExpression::Role(r) => SubRoleExpression::Role(remap_role(r, remap)),
        SubRoleExpression::Chain(rs) => {
            SubRoleExpression::Chain(rs.into_iter().map(|r| remap_role(r, remap)).collect())
        }
    }
}

pub(crate) fn remap_data_range(dr: DataRange, _remap: &Remap) -> DataRange {
    // DataRange terms reference Datatype enums (not interner-backed)
    // and embed [`Literal`]s by value (not by id) — nothing in the
    // current shape needs a remap. Kept as a function so future
    // datatype-with-id variants can extend without touching call
    // sites in remap_concept.
    dr
}

/// Walk an [`Axiom`] applying `remap` to every embedded interned
/// id. Recursive in [`Concept`] / [`SubRoleExpression`] arms.
pub(crate) fn remap_axiom(a: Axiom, remap: &Remap) -> Axiom {
    match a {
        Axiom::SubClassOf(lhs, rhs) => {
            Axiom::SubClassOf(remap_concept(lhs, remap), remap_concept(rhs, remap))
        }
        Axiom::EquivalentClasses(parts) => {
            Axiom::EquivalentClasses(parts.into_iter().map(|p| remap_concept(p, remap)).collect())
        }
        Axiom::DisjointClasses(parts) => {
            Axiom::DisjointClasses(parts.into_iter().map(|p| remap_concept(p, remap)).collect())
        }
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            Axiom::SubObjectPropertyOf(remap_subrole(lhs, remap), remap_role(rhs, remap))
        }
        Axiom::EquivalentObjectProperties(rs) => Axiom::EquivalentObjectProperties(
            rs.into_iter().map(|r| remap_role(r, remap)).collect(),
        ),
        Axiom::DisjointObjectProperties(rs) => {
            Axiom::DisjointObjectProperties(rs.into_iter().map(|r| remap_role(r, remap)).collect())
        }
        Axiom::InverseObjectProperties(a, b) => {
            Axiom::InverseObjectProperties(remap_role(a, remap), remap_role(b, remap))
        }
        Axiom::ObjectPropertyDomain(r, c) => {
            Axiom::ObjectPropertyDomain(remap_role(r, remap), remap_concept(c, remap))
        }
        Axiom::ObjectPropertyRange(r, c) => {
            Axiom::ObjectPropertyRange(remap_role(r, remap), remap_concept(c, remap))
        }
        Axiom::FunctionalObjectProperty(r) => Axiom::FunctionalObjectProperty(remap_role(r, remap)),
        Axiom::InverseFunctionalObjectProperty(r) => {
            Axiom::InverseFunctionalObjectProperty(remap_role(r, remap))
        }
        Axiom::ReflexiveObjectProperty(r) => Axiom::ReflexiveObjectProperty(remap_role(r, remap)),
        Axiom::IrreflexiveObjectProperty(r) => {
            Axiom::IrreflexiveObjectProperty(remap_role(r, remap))
        }
        Axiom::SymmetricObjectProperty(r) => Axiom::SymmetricObjectProperty(remap_role(r, remap)),
        Axiom::AsymmetricObjectProperty(r) => Axiom::AsymmetricObjectProperty(remap_role(r, remap)),
        Axiom::TransitiveObjectProperty(r) => Axiom::TransitiveObjectProperty(remap_role(r, remap)),
        Axiom::ClassAssertion(c, ind) => {
            Axiom::ClassAssertion(remap_concept(c, remap), remap.individual(ind))
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => Axiom::ObjectPropertyAssertion(
            remap_role(r, remap),
            remap.individual(a),
            remap.individual(b),
        ),
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => Axiom::NegativeObjectPropertyAssertion(
            remap_role(r, remap),
            remap.individual(a),
            remap.individual(b),
        ),
        Axiom::SameIndividual(parts) => {
            Axiom::SameIndividual(parts.into_iter().map(|i| remap.individual(i)).collect())
        }
        Axiom::DifferentIndividuals(parts) => {
            Axiom::DifferentIndividuals(parts.into_iter().map(|i| remap.individual(i)).collect())
        }
        Axiom::DataPropertyAssertion(p, ind, lit) => {
            Axiom::DataPropertyAssertion(remap.data_property(p), remap.individual(ind), lit)
        }
        Axiom::NegativeDataPropertyAssertion(p, ind, lit) => {
            Axiom::NegativeDataPropertyAssertion(remap.data_property(p), remap.individual(ind), lit)
        }
        Axiom::DataPropertyDomain(p, c) => {
            Axiom::DataPropertyDomain(remap.data_property(p), remap_concept(c, remap))
        }
        Axiom::DataPropertyRange(p, dr) => {
            Axiom::DataPropertyRange(remap.data_property(p), remap_data_range(dr, remap))
        }
        Axiom::FunctionalDataProperty(p) => Axiom::FunctionalDataProperty(remap.data_property(p)),
        Axiom::SubDataPropertyOf(a, b) => {
            Axiom::SubDataPropertyOf(remap.data_property(a), remap.data_property(b))
        }
        Axiom::EquivalentDataProperties(parts) => Axiom::EquivalentDataProperties(
            parts.into_iter().map(|p| remap.data_property(p)).collect(),
        ),
        Axiom::DisjointDataProperties(parts) => Axiom::DisjointDataProperties(
            parts.into_iter().map(|p| remap.data_property(p)).collect(),
        ),
        Axiom::DatatypeDefinition(dt, dr) => {
            Axiom::DatatypeDefinition(dt, remap_data_range(dr, remap))
        }
        Axiom::HasKey(class, roles, data_props) => Axiom::HasKey(
            remap_concept(class, remap),
            roles.into_iter().map(|r| remap_role(r, remap)).collect(),
            data_props
                .into_iter()
                .map(|p| remap.data_property(p))
                .collect(),
        ),
        Axiom::DlSafeRule(mut rule) => {
            rule.body = rule
                .body
                .into_iter()
                .map(|atom| remap_rule_atom(atom, remap))
                .collect();
            rule.head = rule
                .head
                .into_iter()
                .map(|atom| remap_rule_atom(atom, remap))
                .collect();
            Axiom::DlSafeRule(rule)
        }
    }
}

fn remap_rule_atom(atom: sroiq_syntax::Atom, remap: &Remap) -> sroiq_syntax::Atom {
    use sroiq_syntax::{Atom, Term};
    let term = |term| match term {
        Term::Ind(individual) => Term::Ind(remap.individual(individual)),
        other => other,
    };
    match atom {
        Atom::Concept { c, polarity, x } => Atom::Concept {
            c: remap.concept(c),
            polarity,
            x: term(x),
        },
        Atom::Role { r, x, y } => Atom::Role {
            r: remap_role(r, remap),
            x: term(x),
            y: term(y),
        },
        other => other,
    }
}

/// Drain `chunk`'s axioms (re-interning each name into `target`'s
/// interner) and append to `target`. Idempotent: calling with an
/// empty `chunk` is a no-op.
///
/// **Sharded interner negative result** (2026-05-07): tried
/// replacing this serial intern walk with a 16-shard
/// `Mutex<StringInterner>` for parallel intern. Microbench: 1M
/// unique strings — sequential 45ms; sharded parallel intern +
/// flatten 222ms. The Mutex acquisition cost (~135ns/call under
/// contention) and the unavoidable hash-throughput cost of
/// flattening back to a sequential `StringInterner` (~86ms for
/// 1M deduped strings) both exceed the sequential baseline. A
/// true win requires keeping shard-encoded IDs throughout the
/// codebase — too much call-site churn for a contested win on a
/// merge phase that's already ~64ms at 50univ-DL.
pub(crate) fn merge_chunk_into(target: &mut Ontology, chunk: Ontology) {
    merge_chunk_into_with_mode(target, chunk, false);
}

/// Merge a parser chunk whose blank-node labels share the enclosing document
/// scope.  Parallel OFN parsing uses this path so a repeated `_:b0` in two
/// byte chunks still denotes one individual.  Import merging deliberately
/// uses [`merge_chunk_into`] instead, because blank-node identity is scoped to
/// each imported document.
pub(crate) fn merge_chunk_into_preserving_anonymous_labels(target: &mut Ontology, chunk: Ontology) {
    merge_chunk_into_with_mode(target, chunk, true);
}

fn merge_chunk_into_with_mode(
    target: &mut Ontology,
    chunk: Ontology,
    preserve_anonymous_labels: bool,
) {
    // Declaration-only imports still contribute to the complete signature.
    // Model certificates must interpret their named individuals and builtins.
    let (chunk_interner, chunk_axioms) = chunk.into_parts();
    let remap = Remap::build(
        target.interner_mut(),
        &chunk_interner,
        preserve_anonymous_labels,
    );
    // Per-axiom remap is each ~25ns; tried `par_iter().collect()`
    // for cross-chunk parallelism but the rayon dispatch overhead
    // overwhelmed the win and disturbed the downstream compile
    // rayon pool. Sequential is the right call here.
    target.extend_axioms(chunk_axioms.into_iter().map(|a| remap_axiom(a, &remap)));
}

/// Parallel-parse entry point. Sequential prelude + chunked
/// rayon-parallel body + sequential merge-with-remap.
///
/// Uses the serial parser below the payoff threshold or when the lexical scan
/// yields one chunk. Invalid documents return errors without a partial ontology.
///
/// On success, returns an [`Ontology`] byte-equivalent (for the
/// inputs in our corpus) to what [`crate::ofn::parse`] would
/// produce, modulo the order in which fresh ids are minted (which
/// downstream phases canonicalise via the [`Interner`] resolves).
pub fn parse(text: &str) -> Result<Ontology, Vec<ParseError>> {
    // Below ~5 MB the single-threaded parser is faster than
    // chunk dispatch + merge.
    const PARALLEL_THRESHOLD_BYTES: usize = 5 * 1024 * 1024;
    if text.len() < PARALLEL_THRESHOLD_BYTES {
        return parse_serial(text);
    }
    let phase_log = std::env::var("SROIQ_PARALLEL_PARSE_PHASES").is_ok();
    let t_prelude = std::time::Instant::now();
    let prelude = match parse_prelude_capture(text) {
        Ok(p) => p,
        Err(e) => return Err(vec![e]),
    };
    let prelude_elapsed = t_prelude.elapsed();
    let body_start = prelude.body_start;
    let num_chunks = rayon::current_num_threads().clamp(2, 16);
    let t_boundaries = std::time::Instant::now();
    let chunks = split_axiom_chunks(text, body_start, num_chunks).map_err(|e| vec![e])?;
    let boundaries_elapsed = t_boundaries.elapsed();
    if chunks.len() <= 1 {
        return parse_serial(text);
    }
    // Each rayon worker parses one chunk into a chunk-local
    // Ontology. The prefixes map is shared read-only — entries
    // borrow into `text`, which outlives this scope.
    let t_chunks = std::time::Instant::now();
    let chunk_results: Vec<Result<Ontology, Vec<ParseError>>> = chunks
        .par_iter()
        .map(|chunk| {
            parse_chunk_body(&text[chunk.start..chunk.end], &prelude.prefixes).map_err(
                |mut errors| {
                    for error in &mut errors {
                        if error.line > 0 {
                            if error.line == 1 {
                                error.col += chunk.col - 1;
                            }
                            error.line += chunk.line - 1;
                        }
                    }
                    errors
                },
            )
        })
        .collect();
    let chunks_elapsed = t_chunks.elapsed();

    // Pre-size the master ontology's axiom vec to the total chunk
    // axiom count so the merge doesn't trigger the doubling-realloc
    // cascade as each chunk's axioms get appended. Same heuristic
    // shape as the sequential parser's `Ontology::with_capacity`
    // hint, but exact rather than estimated.
    let total_axioms: usize = chunk_results
        .iter()
        .map(|r| r.as_ref().map(|o| o.len()).unwrap_or(0))
        .sum();
    let mut master = Ontology::with_capacity(total_axioms);
    let mut errors: Vec<ParseError> = Vec::new();
    let t_merge = std::time::Instant::now();
    for result in chunk_results {
        match result {
            Ok(chunk) => merge_chunk_into_preserving_anonymous_labels(&mut master, chunk),
            Err(mut errs) => errors.append(&mut errs),
        }
    }
    let merge_elapsed = t_merge.elapsed();
    if phase_log {
        eprintln!(
            "parallel-parse phases: prelude={:?} boundaries={:?} chunks={:?} merge={:?} (chunks={}, total_axioms={})",
            prelude_elapsed,
            boundaries_elapsed,
            chunks_elapsed,
            merge_elapsed,
            chunks.len(),
            total_axioms
        );
    }
    if errors.is_empty() {
        Ok(master)
    } else {
        Err(errors)
    }
}

/// Streaming wave-parallel OFN parser over any [`std::io::BufRead`] source.
///
/// Reads bounded waves of `W = threads.clamp(2, 8)` complete axiom batches
/// (~4 MiB each, capping raw in-flight input text at ~32 MiB instead of holding
/// a 500 MiB–multi-GiB file in one `String`), parses each wave in parallel via
/// Rayon, merges deterministically in wave order (preserving document-local
/// anonymous individual labels), drops the raw batch buffers, and repeats until EOF.
pub fn parse_reader<R: std::io::BufRead>(reader: R) -> Result<Ontology, Vec<ParseError>> {
    parse_reader_with_batch_bytes(reader, 4 * 1024 * 1024)
}

pub(crate) fn parse_reader_with_batch_bytes<R: std::io::BufRead>(
    reader: R,
    batch_bytes: usize,
) -> Result<Ontology, Vec<ParseError>> {
    let wave_size = rayon::current_num_threads().clamp(2, 8);
    let mut stream = crate::ofn::OfnChunkStream::new(reader);
    let prefixes_owned = stream.read_prelude()?;
    let prefix_refs: sroiq_syntax::FxMap<&str, &str> = prefixes_owned
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();

    let mut master = Ontology::new();
    let mut errors: Vec<ParseError> = Vec::new();
    let mut wave: Vec<crate::ofn::OwnedOfnChunk> = Vec::with_capacity(wave_size);

    loop {
        wave.clear();
        for _ in 0..wave_size {
            match stream.next_batch(batch_bytes) {
                Ok(Some(chunk)) => wave.push(chunk),
                Ok(None) => break,
                Err(e) => return Err(vec![e]),
            }
        }
        if wave.is_empty() {
            break;
        }
        let chunk_results: Vec<Result<Ontology, Vec<ParseError>>> = if wave.len() == 1 {
            vec![
                parse_chunk_body(&wave[0].text, &prefix_refs).map_err(|mut errs| {
                    for error in &mut errs {
                        if error.line > 0 {
                            if error.line == 1 {
                                error.col += wave[0].col.saturating_sub(1);
                            }
                            error.line += wave[0].line.saturating_sub(1);
                        }
                    }
                    errs
                }),
            ]
        } else {
            wave.par_iter()
                .map(|chunk| {
                    parse_chunk_body(&chunk.text, &prefix_refs).map_err(|mut errs| {
                        for error in &mut errs {
                            if error.line > 0 {
                                if error.line == 1 {
                                    error.col += chunk.col.saturating_sub(1);
                                }
                                error.line += chunk.line.saturating_sub(1);
                            }
                        }
                        errs
                    })
                })
                .collect()
        };

        for result in chunk_results {
            match result {
                Ok(chunk_ont) => {
                    merge_chunk_into_preserving_anonymous_labels(&mut master, chunk_ont);
                }
                Err(mut errs) => errors.append(&mut errs),
            }
        }
    }

    if errors.is_empty() {
        Ok(master)
    } else {
        Err(errors)
    }
}

#[cfg(test)]
mod parallel_parse_tests {
    use super::parse as parallel_parse;
    use crate::ofn::parse as serial_parse;

    fn synthetic_ontology(num_axioms: usize) -> String {
        let mut s = String::new();
        s.push_str("Prefix(:=<http://example/>)\n");
        s.push_str("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n");
        s.push_str("Ontology(<http://example>\n");
        for i in 0..num_axioms {
            // Mix ClassAssertion and ObjectPropertyAssertion to exercise
            // both fast paths plus the cross-chunk remap.
            if i % 19 == 0 {
                // The same blank label deliberately appears in many chunks;
                // parallel merging must retain document-wide identity.
                s.push_str("ClassAssertion(:Cls0 AnonymousIndividual(_:shared))\n");
            } else if i % 2 == 0 {
                s.push_str(&format!("ClassAssertion(:Cls{} :Ind{:09})\n", i % 17, i));
            } else {
                s.push_str(&format!(
                    "ObjectPropertyAssertion(:R{} :Ind{:09} :Ind{:09})\n",
                    i % 7,
                    i,
                    i + 1,
                ));
            }
        }
        s.push_str(")\n");
        s
    }

    #[test]
    fn small_input_falls_back_to_serial() {
        // Below the 5MB parallel threshold — must match serial bit-exactly.
        let text = synthetic_ontology(100);
        let serial = serial_parse(&text).unwrap();
        let parallel = parallel_parse(&text).unwrap();
        assert_eq!(serial.len(), parallel.len());
    }

    /// Project an `Ontology`'s axiom set into a sorted vec of
    /// debug-format strings — gives us a content comparator that
    /// is invariant under id renumbering (different ConceptName
    /// values for the same IRI between serial and parallel paths).
    fn axiom_strings(o: &sroiq_syntax::Ontology) -> Vec<String> {
        let interner = o.interner();
        let mut s: Vec<String> = o
            .axioms()
            .map(|(_, a)| match a {
                sroiq_syntax::Axiom::ClassAssertion(sroiq_syntax::Concept::Named(c), ind) => {
                    format!(
                        "ClassAssertion({} {})",
                        interner.resolve_concept(*c).unwrap_or("?"),
                        interner.resolve_individual(*ind).unwrap_or("?"),
                    )
                }
                sroiq_syntax::Axiom::ObjectPropertyAssertion(
                    sroiq_syntax::Role::Atomic(r),
                    a_ind,
                    b_ind,
                ) => format!(
                    "ObjectPropertyAssertion({} {} {})",
                    interner.resolve_role(*r).unwrap_or("?"),
                    interner.resolve_individual(*a_ind).unwrap_or("?"),
                    interner.resolve_individual(*b_ind).unwrap_or("?"),
                ),
                other => format!("{other:?}"),
            })
            .collect();
        s.sort();
        s
    }

    #[test]
    fn parallel_axiom_set_matches_serial() {
        let text = synthetic_ontology(120_000);
        let serial = serial_parse(&text).unwrap();
        let parallel = parallel_parse(&text).unwrap();
        let s_strings = axiom_strings(&serial);
        let p_strings = axiom_strings(&parallel);
        assert_eq!(s_strings.len(), p_strings.len());
        // Spot-check: head & tail of sorted strings.
        assert_eq!(&s_strings[..5], &p_strings[..5]);
        assert_eq!(
            &s_strings[s_strings.len() - 5..],
            &p_strings[p_strings.len() - 5..]
        );
        // Full equality — serializing 120K strings is fast enough
        // for a unit test, and gives us strong guarantee that the
        // two paths produce semantically identical ontologies.
        assert_eq!(s_strings, p_strings);

        let shared: Vec<_> = parallel
            .axioms()
            .filter_map(|(_, axiom)| match axiom {
                sroiq_syntax::Axiom::ClassAssertion(_, individual)
                    if parallel.interner().resolve_individual(*individual) == Some("shared") =>
                {
                    Some(*individual)
                }
                _ => None,
            })
            .collect();
        assert!(shared.len() > 1, "fixture must cross chunk boundaries");
        assert!(
            shared.windows(2).all(|pair| pair[0] == pair[1]),
            "a repeated blank label must retain one document-local ID"
        );
    }

    #[test]
    fn large_input_round_trips_through_parallel() {
        // Build something past the 5MB threshold so parallel actually
        // dispatches. ~20K axioms × ~50 bytes ≈ 1MB; need 100K axioms
        // for a >5MB body.
        let text = synthetic_ontology(120_000);
        assert!(
            text.len() > 5 * 1024 * 1024,
            "test ontology too small for parallel ({} bytes)",
            text.len()
        );
        let serial = serial_parse(&text).unwrap();
        let parallel = parallel_parse(&text).unwrap();
        assert_eq!(serial.len(), parallel.len());
        assert_eq!(
            serial.interner().concept_count(),
            parallel.interner().concept_count(),
            "concept count mismatch (serial vs parallel)",
        );
        assert_eq!(
            serial.interner().role_count(),
            parallel.interner().role_count(),
        );
        assert_eq!(
            serial.interner().individual_count(),
            parallel.interner().individual_count(),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Concept;

    #[test]
    fn empty_chunk_merge_is_noop() {
        let mut target = Ontology::new();
        let chunk = Ontology::new();
        merge_chunk_into(&mut target, chunk);
        assert_eq!(target.len(), 0);
        assert_eq!(target.interner().concept_count(), 0);
    }

    #[test]
    fn merging_documents_keeps_blank_identity_fresh_and_named_iris_shared() {
        let mut target = Ontology::new();
        for _ in 0..2 {
            let mut chunk = Ontology::new();
            let blank = chunk
                .interner_mut()
                .intern_anonymous_individual_with_label("shared");
            let label = chunk
                .interner()
                .resolve_individual(blank)
                .unwrap()
                .to_owned();
            let named = chunk.interner_mut().intern_individual(&label);
            chunk.add_axiom(Axiom::ClassAssertion(Concept::Top, blank));
            chunk.add_axiom(Axiom::ClassAssertion(Concept::Top, named));
            merge_chunk_into(&mut target, chunk);
        }
        let individuals: Vec<_> = target
            .axioms()
            .map(|(_, axiom)| {
                let Axiom::ClassAssertion(_, individual) = axiom else {
                    panic!("class assertion expected")
                };
                *individual
            })
            .collect();
        assert_ne!(individuals[0], individuals[2]);
        assert_eq!(individuals[1], individuals[3]);
        assert!(target.interner().is_anonymous_individual(individuals[0]));
        assert!(target.interner().is_anonymous_individual(individuals[2]));
        assert!(target.interner().is_named_individual(individuals[1]));
    }

    #[test]
    fn class_assertion_remaps_through_merge() {
        // Target already has `:Foo` interned at id 0.
        let mut target = Ontology::new();
        let foo_in_target = target.interner_mut().intern_concept("urn:ex:Foo");

        // Chunk is independent — interns `:Bar` at 0, `:Foo` at 1.
        let mut chunk = Ontology::new();
        let bar_in_chunk = chunk.interner_mut().intern_concept("urn:ex:Bar");
        let foo_in_chunk = chunk.interner_mut().intern_concept("urn:ex:Foo");
        let alice_in_chunk = chunk.interner_mut().intern_individual("urn:ex:alice");
        chunk.add_axiom(Axiom::ClassAssertion(
            Concept::Named(foo_in_chunk),
            alice_in_chunk,
        ));
        chunk.add_axiom(Axiom::ClassAssertion(
            Concept::Named(bar_in_chunk),
            alice_in_chunk,
        ));

        merge_chunk_into(&mut target, chunk);

        // Target now holds `:Foo` (still id 0) and `:Bar` (newly id 1).
        assert_eq!(foo_in_target.as_u32(), 0);
        let bar_in_target = target
            .interner()
            .resolve_concept(ConceptName::from_raw(1))
            .unwrap();
        assert_eq!(bar_in_target, "urn:ex:Bar");

        // Both axioms got their concept ids rewired correctly.
        let axioms: Vec<_> = target.axioms().map(|(_, a)| a.clone()).collect();
        assert_eq!(axioms.len(), 2);
        match &axioms[0] {
            Axiom::ClassAssertion(Concept::Named(c), _) => assert_eq!(c.as_u32(), 0),
            _ => panic!("axiom 0 wrong shape: {:?}", axioms[0]),
        }
        match &axioms[1] {
            Axiom::ClassAssertion(Concept::Named(c), _) => assert_eq!(c.as_u32(), 1),
            _ => panic!("axiom 1 wrong shape: {:?}", axioms[1]),
        }
    }

    #[test]
    fn role_chain_axiom_remaps() {
        let mut target = Ontology::new();
        let mut chunk = Ontology::new();
        let r = chunk.interner_mut().intern_role("urn:ex:r");
        let s = chunk.interner_mut().intern_role("urn:ex:s");
        let t = chunk.interner_mut().intern_role("urn:ex:t");
        chunk.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r), Role::Atomic(s)]),
            Role::Atomic(t),
        ));

        merge_chunk_into(&mut target, chunk);
        assert_eq!(target.len(), 1);
        match target.axiom(sroiq_syntax::AxiomId::from_raw(0)).unwrap() {
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), Role::Atomic(t_id)) => {
                assert_eq!(rs.len(), 2);
                assert_eq!(target.interner().resolve_role(*t_id).unwrap(), "urn:ex:t");
            }
            other => panic!("unexpected: {other:?}"),
        }
    }

    #[test]
    fn dl_safe_rule_atoms_and_constants_remap_through_merge() {
        use sroiq_syntax::{Atom, DlSafeRule, Polarity, Term};

        let mut target = Ontology::new();
        target.interner_mut().intern_concept("urn:decoy:concept");
        target.interner_mut().intern_role("urn:decoy:role");
        target
            .interner_mut()
            .intern_individual("urn:decoy:individual");

        let mut chunk = Ontology::new();
        let a = chunk.interner_mut().intern_concept("urn:ex:A");
        let b = chunk.interner_mut().intern_concept("urn:ex:B");
        let r = chunk.interner_mut().intern_role("urn:ex:r");
        let alice = chunk.interner_mut().intern_individual("urn:ex:alice");
        chunk.add_axiom(Axiom::DlSafeRule(DlSafeRule {
            body: vec![
                Atom::Concept {
                    c: a,
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                },
                Atom::Role {
                    r: Role::Atomic(r),
                    x: Term::Var(0),
                    y: Term::Ind(alice),
                },
            ],
            head: vec![Atom::Concept {
                c: b,
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            num_vars: 1,
        }));

        merge_chunk_into(&mut target, chunk);
        let Axiom::DlSafeRule(rule) = target.axiom(sroiq_syntax::AxiomId::from_raw(0)).unwrap()
        else {
            panic!("rule expected")
        };
        let Atom::Concept { c, .. } = &rule.body[0] else {
            panic!("class atom expected")
        };
        assert_eq!(target.interner().resolve_concept(*c), Some("urn:ex:A"));
        let Atom::Role {
            r: Role::Atomic(role),
            y: Term::Ind(individual),
            ..
        } = &rule.body[1]
        else {
            panic!("object-property atom with constant expected")
        };
        assert_eq!(target.interner().resolve_role(*role), Some("urn:ex:r"));
        assert_eq!(
            target.interner().resolve_individual(*individual),
            Some("urn:ex:alice")
        );
        let Atom::Concept { c, .. } = &rule.head[0] else {
            panic!("head class atom expected")
        };
        assert_eq!(target.interner().resolve_concept(*c), Some("urn:ex:B"));
    }

    #[test]
    fn streaming_wave_parallel_reader_matches_serial_across_tiny_chunks() {
        let mut src = String::from(
            "Prefix(:=<http://example.org/>)\n# leading comment\nOntology(<http://example.org/ont>\n",
        );
        for i in 0..400 {
            src.push_str(&format!(
                "  ClassAssertion(:C{i} _:shared_bnode) # comment with (parens)\n  SubClassOf(:C{i} :Root)\n  DataPropertyAssertion(:label :ind{i} \"quoted (paren) \\\"esc\\\" #{i}\"^^<http://www.w3.org/2001/XMLSchema#string>)\n"
            ));
        }
        src.push_str(")\n");
        let expected = crate::ofn::parse(&src).unwrap();
        let tiny_reader = std::io::BufReader::with_capacity(17, std::io::Cursor::new(src.as_bytes()));
        let streamed_serial = crate::ofn::parse_reader(tiny_reader).unwrap();
        assert_eq!(streamed_serial.len(), expected.len());
        assert_eq!(
            streamed_serial.interner().concept_count(),
            expected.interner().concept_count()
        );
        assert_eq!(
            streamed_serial.interner().individual_count(),
            expected.interner().individual_count()
        );

        // Force multiple waves with 2 KiB batches and tiny 19-byte BufReader refills.
        let wave_reader =
            std::io::BufReader::with_capacity(19, std::io::Cursor::new(src.as_bytes()));
        let streamed_parallel = super::parse_reader_with_batch_bytes(wave_reader, 2048).unwrap();
        assert_eq!(streamed_parallel.len(), expected.len());
        assert_eq!(
            streamed_parallel.interner().concept_count(),
            expected.interner().concept_count()
        );
        assert_eq!(
            streamed_parallel.interner().individual_count(),
            expected.interner().individual_count()
        );
    }
}
