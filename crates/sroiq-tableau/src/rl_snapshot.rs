//! Checksummed, zero-`unsafe` binary snapshot persistence for [`RlProgram`] and
//! [`Interner`].
//!
//! Serializes a compiled/saturated [`RlProgram`] together with its [`Interner`]
//! (including the contiguous UTF-8 individual IRI arena, pre-hashed named lookup
//! buckets, paged class bitsets, flat reverse bit-matrix, and compacted `u32`
//! `PSO`/`POS` CSR role indexes) directly to any [`std::io::Write`] / file in a
//! deterministic, little-endian format framed with:
//!
//! - 8-byte magic (`b"SROIQRL1"`)
//! - 4-byte format version (`1u32` LE)
//! - Payload bytes hashed incrementally via streaming 64-bit FNV-1a
//! - 8-byte trailing 64-bit FNV-1a integrity checksum
//!
//! Reloading bypasses text parsing, IRI re-hashing, CSR sorting, and fixpoint
//! saturation — rebuilding only the tiny static TBox/RBox trigger tables via
//! `compile_static_rules()` in sub-millisecond time while preserving 100%
//! fidelity for queries, zero-copy CSR WCOJ joins, and post-reload FBF
//! incremental [`RlProgram::apply_delta`] mutations.

use super::*;
use crate::snapshot_codec::{read_u8, write_u8};
use sroiq_syntax::Interner;
use std::fmt;
use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;

const SNAPSHOT_MAGIC: &[u8; 8] = b"SROIQRL1";
const SNAPSHOT_VERSION: u32 = 1;
const SNAPSHOT_IO_BUF_BYTES: usize = 256 * 1024;
const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;

/// Error returned by [`RlProgram::save_snapshot`] / [`RlProgram::load_snapshot`]
/// and their file-backed convenience wrappers.
#[derive(Debug)]
pub enum SnapshotError {
    /// Underlying I/O error (read/write failure, unexpected EOF, etc.).
    Io(std::io::Error),
    /// Header magic did not match `b"SROIQRL1"`.
    InvalidMagic,
    /// Snapshot format version is unsupported by this build.
    UnsupportedVersion(u32),
    /// Trailing 64-bit FNV-1a integrity checksum did not match payload bytes.
    ChecksumMismatch { expected: u64, actual: u64 },
    /// Payload failed structural or bounds validation.
    CorruptData(String),
}

impl fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "snapshot I/O error: {e}"),
            Self::InvalidMagic => write!(f, "invalid SROIQ RL snapshot magic header"),
            Self::UnsupportedVersion(v) => {
                write!(f, "unsupported SROIQ RL snapshot format version {v}")
            }
            Self::ChecksumMismatch { expected, actual } => write!(
                f,
                "SROIQ RL snapshot checksum mismatch (expected {expected:#018x}, computed {actual:#018x})"
            ),
            Self::CorruptData(msg) => write!(f, "corrupt SROIQ RL snapshot: {msg}"),
        }
    }
}

impl std::error::Error for SnapshotError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(e) => Some(e),
            _ => None,
        }
    }
}

impl From<std::io::Error> for SnapshotError {
    fn from(err: std::io::Error) -> Self {
        if err.kind() == std::io::ErrorKind::InvalidData {
            Self::CorruptData(err.to_string())
        } else {
            Self::Io(err)
        }
    }
}

#[inline]
fn fnv1a_update(mut state: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        state ^= u64::from(b);
        state = state.wrapping_mul(FNV_PRIME);
    }
    state
}

struct Fnv64Writer<'a, W: Write> {
    inner: &'a mut W,
    hash: u64,
}

impl<'a, W: Write> Fnv64Writer<'a, W> {
    fn new(inner: &'a mut W) -> Self {
        Self {
            inner,
            hash: FNV_OFFSET_BASIS,
        }
    }

    fn finish(self) -> u64 {
        self.hash
    }
}

impl<W: Write> Write for Fnv64Writer<'_, W> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let n = self.inner.write(buf)?;
        self.hash = fnv1a_update(self.hash, &buf[..n]);
        Ok(n)
    }

    fn write_all(&mut self, buf: &[u8]) -> std::io::Result<()> {
        self.inner.write_all(buf)?;
        self.hash = fnv1a_update(self.hash, buf);
        Ok(())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.inner.flush()
    }
}

struct Fnv64Reader<'a, R: Read> {
    inner: &'a mut R,
    hash: u64,
}

impl<'a, R: Read> Fnv64Reader<'a, R> {
    fn new(inner: &'a mut R) -> Self {
        Self {
            inner,
            hash: FNV_OFFSET_BASIS,
        }
    }

    fn finish(self) -> u64 {
        self.hash
    }
}

impl<R: Read> Read for Fnv64Reader<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.inner.read(buf)?;
        self.hash = fnv1a_update(self.hash, &buf[..n]);
        Ok(n)
    }
}

// ---- primitive helpers ----

fn write_bool(w: &mut impl Write, v: bool) -> std::io::Result<()> {
    w.write_all(&[u8::from(v)])
}

fn read_bool(r: &mut impl Read) -> std::io::Result<bool> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    match b[0] {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "invalid boolean byte",
        )),
    }
}

fn write_u32(w: &mut impl Write, v: u32) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn read_u32(r: &mut impl Read) -> std::io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn write_u64(w: &mut impl Write, v: u64) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn read_u64(r: &mut impl Read) -> std::io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_usize(r: &mut impl Read) -> std::io::Result<usize> {
    usize::try_from(read_u64(r)?).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "snapshot count overflows usize",
        )
    })
}

fn write_bool_vec_packed(w: &mut impl Write, bits: &[bool]) -> std::io::Result<()> {
    write_u64(w, bits.len() as u64)?;
    let n_bytes = bits.len().div_ceil(8);
    let mut packed = vec![0u8; n_bytes];
    for (i, &flag) in bits.iter().enumerate() {
        if flag {
            packed[i >> 3] |= 1u8 << (i & 7);
        }
    }
    w.write_all(&packed)
}

fn read_bool_vec_packed(r: &mut impl Read) -> std::io::Result<Vec<bool>> {
    let len = read_usize(r)?;
    let n_bytes = len.div_ceil(8);
    let mut packed = Vec::new();
    packed.try_reserve_exact(n_bytes).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "packed bool vector exceeds available memory",
        )
    })?;
    packed.resize(n_bytes, 0);
    r.read_exact(&mut packed)?;
    let mut out = Vec::new();
    out.try_reserve_exact(len).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "bool vector exceeds available memory",
        )
    })?;
    for i in 0..len {
        out.push((packed[i >> 3] & (1u8 << (i & 7))) != 0);
    }
    Ok(out)
}

fn write_opt_concept(w: &mut impl Write, c: Option<ConceptName>) -> std::io::Result<()> {
    match c {
        Some(cn) => {
            write_bool(w, true)?;
            write_u32(w, cn.as_u32())
        }
        None => write_bool(w, false),
    }
}

fn read_opt_concept(r: &mut impl Read) -> std::io::Result<Option<ConceptName>> {
    if read_bool(r)? {
        Ok(Some(ConceptName::from_raw(read_u32(r)?)))
    } else {
        Ok(None)
    }
}

fn write_role(w: &mut impl Write, role: Role) -> std::io::Result<()> {
    match role {
        Role::Atomic(r) => {
            w.write_all(&[0u8])?;
            write_u32(w, r.as_u32())
        }
        Role::Inverse(r) => {
            w.write_all(&[1u8])?;
            write_u32(w, r.as_u32())
        }
        Role::Top => w.write_all(&[2u8]),
    }
}

fn read_role(r: &mut impl Read) -> std::io::Result<Role> {
    let mut tag = [0u8; 1];
    r.read_exact(&mut tag)?;
    match tag[0] {
        0 => Ok(Role::Atomic(RoleName::from_raw(read_u32(r)?))),
        1 => Ok(Role::Inverse(RoleName::from_raw(read_u32(r)?))),
        2 => Ok(Role::Top),
        _ => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "invalid Role tag",
        )),
    }
}

fn write_concept_vec(w: &mut impl Write, cs: &[ConceptName]) -> std::io::Result<()> {
    write_u64(w, cs.len() as u64)?;
    for &c in cs {
        write_u32(w, c.as_u32())?;
    }
    Ok(())
}

fn read_concept_vec(r: &mut impl Read) -> std::io::Result<Vec<ConceptName>> {
    let n = read_usize(r)?;
    let mut out = Vec::new();
    out.try_reserve_exact(n).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "concept vec length exceeds available memory",
        )
    })?;
    for _ in 0..n {
        out.push(ConceptName::from_raw(read_u32(r)?));
    }
    Ok(out)
}

fn write_ind_vec(w: &mut impl Write, inds: &[IndividualName]) -> std::io::Result<()> {
    write_u64(w, inds.len() as u64)?;
    for &i in inds {
        write_u32(w, i.as_u32())?;
    }
    Ok(())
}

fn read_ind_vec(r: &mut impl Read) -> std::io::Result<Vec<IndividualName>> {
    let n = read_usize(r)?;
    let mut out = Vec::new();
    out.try_reserve_exact(n).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "individual vec length exceeds available memory",
        )
    })?;
    for _ in 0..n {
        out.push(IndividualName::from_raw(read_u32(r)?));
    }
    Ok(out)
}

fn write_equiv_table(eq: &EquivTable, w: &mut impl Write) -> std::io::Result<()> {
    let mut reps: Vec<IndividualName> = eq.members.keys().copied().collect();
    reps.sort_unstable();
    write_u64(w, reps.len() as u64)?;
    for rep in reps {
        write_u32(w, rep.as_u32())?;
        write_bool(w, eq.has_named.get(&rep).copied().unwrap_or(false))?;
        write_ind_vec(w, &eq.members[&rep])?;
    }
    Ok(())
}

fn read_equiv_table(r: &mut impl Read) -> std::io::Result<EquivTable> {
    let n = read_usize(r)?;
    let mut eq = EquivTable::default();
    for _ in 0..n {
        let rep = IndividualName::from_raw(read_u32(r)?);
        let named = read_bool(r)?;
        let members = read_ind_vec(r)?;
        for &m in &members {
            if m != rep {
                eq.parent.insert(m, rep);
            }
        }
        eq.members.insert(rep, members);
        eq.has_named.insert(rep, named);
    }
    Ok(eq)
}

impl RlProgram {
    /// Serialize this [`RlProgram`] together with its [`Interner`] into a
    /// checksummed, zero-`unsafe`, deterministic binary snapshot stream.
    ///
    /// Preserves all TBox/RBox rules, explicit assertion multiplicities,
    /// materialized class/role bitsets & CSRs, `owl:sameAs` equivalence
    /// classes, and inconsistency status.
    pub fn save_snapshot(
        &self,
        interner: &Interner,
        writer: &mut impl Write,
    ) -> Result<(), SnapshotError> {
        writer.write_all(SNAPSHOT_MAGIC)?;
        write_u32(writer, SNAPSHOT_VERSION)?;

        let checksum = {
            let mut hw = Fnv64Writer::new(writer);

            // 1. Vocabulary & contiguous individual arena.
            interner.write_binary(&mut hw)?;

            // 2. Program flags & vocabulary slots.
            write_bool_vec_packed(&mut hw, &self.public_concept_slots)?;
            write_bool_vec_packed(&mut hw, &self.named_individual_slots)?;
            write_u32(&mut hw, self.next_synth_concept)?;
            write_u32(&mut hw, self.next_synth_role)?;
            write_bool(&mut hw, self.saturated)?;
            write_bool(&mut hw, self.inconsistent)?;

            // 3. TBox / RBox input rule tables (deterministic order).
            write_u64(&mut hw, self.intersection_def.len() as u64)?;
            for (&c, ds) in &self.intersection_def {
                write_u32(&mut hw, c.as_u32())?;
                write_concept_vec(&mut hw, ds)?;
            }

            write_u64(&mut hw, self.domain.len() as u64)?;
            for (&r, cs) in &self.domain {
                write_u32(&mut hw, r.as_u32())?;
                write_u64(&mut hw, cs.len() as u64)?;
                for &c in cs {
                    write_u32(&mut hw, c.as_u32())?;
                }
            }

            write_u64(&mut hw, self.range.len() as u64)?;
            for (&r, cs) in &self.range {
                write_u32(&mut hw, r.as_u32())?;
                write_u64(&mut hw, cs.len() as u64)?;
                for &c in cs {
                    write_u32(&mut hw, c.as_u32())?;
                }
            }

            write_u64(&mut hw, self.transitive.len() as u64)?;
            for &r in &self.transitive {
                write_u32(&mut hw, r.as_u32())?;
            }

            write_u64(&mut hw, self.symmetric.len() as u64)?;
            for &r in &self.symmetric {
                write_u32(&mut hw, r.as_u32())?;
            }

            write_u64(&mut hw, self.inverse.len() as u64)?;
            for &(p, q) in &self.inverse {
                write_u32(&mut hw, p.as_u32())?;
                write_u32(&mut hw, q.as_u32())?;
            }

            write_u64(&mut hw, self.bottom_classes.len() as u64)?;
            for &c in &self.bottom_classes {
                write_u32(&mut hw, c.as_u32())?;
            }

            write_u64(&mut hw, self.disjoint_pairs.len() as u64)?;
            for &(a, b) in &self.disjoint_pairs {
                write_u32(&mut hw, a.as_u32())?;
                write_u32(&mut hw, b.as_u32())?;
            }

            write_u64(&mut hw, self.one_way_intersections.len() as u64)?;
            for (&head, defs) in &self.one_way_intersections {
                write_u32(&mut hw, head.as_u32())?;
                write_u64(&mut hw, defs.len() as u64)?;
                for conj in defs {
                    write_concept_vec(&mut hw, conj)?;
                }
            }

            write_u64(&mut hw, self.raw_chain_rules.len() as u64)?;
            for &rule in &self.raw_chain_rules {
                write_u32(&mut hw, rule.left.as_u32())?;
                write_u32(&mut hw, rule.right.as_u32())?;
                write_u32(&mut hw, rule.head.as_u32())?;
            }

            write_u64(&mut hw, self.raw_forall_rules.len() as u64)?;
            for &rule in &self.raw_forall_rules {
                write_u32(&mut hw, rule.class.as_u32())?;
                write_u32(&mut hw, rule.role.as_u32())?;
                write_u32(&mut hw, rule.target.as_u32())?;
            }

            write_u64(&mut hw, self.raw_exists_rules.len() as u64)?;
            for &rule in &self.raw_exists_rules {
                write_u32(&mut hw, rule.role.as_u32())?;
                write_opt_concept(&mut hw, rule.filler)?;
                write_u32(&mut hw, rule.head.as_u32())?;
            }

            write_u64(&mut hw, self.asymmetric_roles.len() as u64)?;
            for &r in &self.asymmetric_roles {
                write_u32(&mut hw, r.as_u32())?;
            }

            write_u64(&mut hw, self.irreflexive_roles.len() as u64)?;
            for &r in &self.irreflexive_roles {
                write_u32(&mut hw, r.as_u32())?;
            }

            write_u64(&mut hw, self.disjoint_role_pairs.len() as u64)?;
            for &(p, q) in &self.disjoint_role_pairs {
                write_u32(&mut hw, p.as_u32())?;
                write_u32(&mut hw, q.as_u32())?;
            }

            write_u64(&mut hw, self.has_value_rhs.len() as u64)?;
            for &(c, r, a) in &self.has_value_rhs {
                write_u32(&mut hw, c.as_u32())?;
                write_u32(&mut hw, r.as_u32())?;
                write_u32(&mut hw, a.as_u32())?;
            }

            write_u64(&mut hw, self.has_value_lhs.len() as u64)?;
            for &(c, r, a) in &self.has_value_lhs {
                write_u32(&mut hw, c.as_u32())?;
                write_u32(&mut hw, r.as_u32())?;
                write_u32(&mut hw, a.as_u32())?;
            }

            write_u64(&mut hw, self.has_value_unsat.len() as u64)?;
            for &c in &self.has_value_unsat {
                write_u32(&mut hw, c.as_u32())?;
            }

            write_u64(&mut hw, self.max_cardinality_zero.len() as u64)?;
            for &(c, r, d) in &self.max_cardinality_zero {
                write_u32(&mut hw, c.as_u32())?;
                write_u32(&mut hw, r.as_u32())?;
                write_opt_concept(&mut hw, d)?;
            }

            write_u64(&mut hw, self.functional_roles.len() as u64)?;
            for &r in &self.functional_roles {
                write_u32(&mut hw, r.as_u32())?;
            }

            write_u64(&mut hw, self.inverse_functional_roles.len() as u64)?;
            for &r in &self.inverse_functional_roles {
                write_u32(&mut hw, r.as_u32())?;
            }

            write_u64(&mut hw, self.raw_maxc1_rules.len() as u64)?;
            for &rule in &self.raw_maxc1_rules {
                write_u32(&mut hw, rule.class.as_u32())?;
                write_u32(&mut hw, rule.role.as_u32())?;
                write_opt_concept(&mut hw, rule.filler)?;
            }

            write_u64(&mut hw, self.raw_has_key_rules.len() as u64)?;
            for rule in &self.raw_has_key_rules {
                write_u32(&mut hw, rule.class.as_u32())?;
                write_u64(&mut hw, rule.roles.len() as u64)?;
                for &role in &rule.roles {
                    write_role(&mut hw, role)?;
                }
            }

            // Explicit SameIndividual / DifferentIndividuals multiplicities.
            let mut same_entries: Vec<(&[IndividualName], usize)> = self
                .explicit_same_axioms
                .iter()
                .map(|(k, &v)| (k.as_slice(), v))
                .collect();
            same_entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
            write_u64(&mut hw, same_entries.len() as u64)?;
            for (inds, cnt) in same_entries {
                write_ind_vec(&mut hw, inds)?;
                write_u64(&mut hw, cnt as u64)?;
            }

            let mut diff_entries: Vec<(&[IndividualName], usize)> = self
                .explicit_diff_axioms
                .iter()
                .map(|(k, &v)| (k.as_slice(), v))
                .collect();
            diff_entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
            write_u64(&mut hw, diff_entries.len() as u64)?;
            for (inds, cnt) in diff_entries {
                write_ind_vec(&mut hw, inds)?;
                write_u64(&mut hw, cnt as u64)?;
            }

            // Initial subclass & subproperty seeds.
            let mut sc_keys: Vec<ConceptName> = self.subclass_seed.keys().copied().collect();
            sc_keys.sort_unstable();
            write_u64(&mut hw, sc_keys.len() as u64)?;
            for k in sc_keys {
                write_u32(&mut hw, k.as_u32())?;
                let mut sups: Vec<ConceptName> =
                    self.subclass_seed[&k].iter().copied().collect();
                sups.sort_unstable();
                write_concept_vec(&mut hw, &sups)?;
            }

            let mut sp_keys: Vec<RoleName> = self.subprop_seed.keys().copied().collect();
            sp_keys.sort_unstable();
            write_u64(&mut hw, sp_keys.len() as u64)?;
            for k in sp_keys {
                write_u32(&mut hw, k.as_u32())?;
                let mut sups: Vec<RoleName> = self.subprop_seed[&k].iter().copied().collect();
                sups.sort_unstable();
                write_u64(&mut hw, sups.len() as u64)?;
                for s in sups {
                    write_u32(&mut hw, s.as_u32())?;
                }
            }

            // Source TBox/RBox axioms & structural synthetic-key hash-consing tables.
            let mut tbox_entries: Vec<(Vec<u8>, usize)> =
                Vec::with_capacity(self.source_tbox_axioms.len());
            for (ax, &cnt) in &self.source_tbox_axioms {
                if cnt == 0 {
                    continue;
                }
                let mut buf = Vec::new();
                crate::snapshot_codec::write_axiom(&mut buf, ax)?;
                tbox_entries.push((buf, cnt));
            }
            tbox_entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            write_u64(&mut hw, tbox_entries.len() as u64)?;
            for (bytes, cnt) in tbox_entries {
                hw.write_all(&bytes)?;
                write_u64(&mut hw, cnt as u64)?;
            }

            let mut synth_c_entries: Vec<(u32, Vec<u8>)> =
                Vec::with_capacity(self.synth_concept_keys.len());
            for (key, &cid) in &self.synth_concept_keys {
                let mut buf = Vec::new();
                match key {
                    SynthConceptKey::Or(cs) => {
                        write_u8(&mut buf, 0)?;
                        write_concept_vec(&mut buf, cs)?;
                    }
                    SynthConceptKey::And(cs) => {
                        write_u8(&mut buf, 1)?;
                        write_concept_vec(&mut buf, cs)?;
                    }
                    SynthConceptKey::ExistsValue(r, a) => {
                        write_u8(&mut buf, 2)?;
                        write_u32(&mut buf, r.as_u32())?;
                        write_u32(&mut buf, a.as_u32())?;
                    }
                    SynthConceptKey::Exists(r, filler) => {
                        write_u8(&mut buf, 3)?;
                        write_u32(&mut buf, r.as_u32())?;
                        write_opt_concept(&mut buf, *filler)?;
                    }
                    SynthConceptKey::NestedForall(r, inner) => {
                        write_u8(&mut buf, 4)?;
                        write_u32(&mut buf, r.as_u32())?;
                        crate::snapshot_codec::write_concept(&mut buf, inner)?;
                    }
                }
                synth_c_entries.push((cid.as_u32(), buf));
            }
            synth_c_entries.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            write_u64(&mut hw, synth_c_entries.len() as u64)?;
            for (cid, bytes) in synth_c_entries {
                write_u32(&mut hw, cid)?;
                hw.write_all(&bytes)?;
            }

            let mut synth_r_entries: Vec<(u32, u32, u32)> = self
                .synth_role_keys
                .iter()
                .map(|(&(l, r), &rid)| (rid.as_u32(), l.as_u32(), r.as_u32()))
                .collect();
            synth_r_entries.sort_unstable();
            write_u64(&mut hw, synth_r_entries.len() as u64)?;
            for (rid, l, r) in synth_r_entries {
                write_u32(&mut hw, rid)?;
                write_u32(&mut hw, l)?;
                write_u32(&mut hw, r)?;
            }

            // 4. Equivalence quotient + compact columnar class & CSR role stores.
            write_equiv_table(&self.equiv, &mut hw)?;
            self.class_store.write_binary(&mut hw)?;
            self.role_store.write_binary(&mut hw)?;

            hw.finish()
        };

        write_u64(writer, checksum)?;
        writer.flush()?;
        Ok(())
    }

    /// Restore an [`RlProgram`] and its [`Interner`] from a binary snapshot
    /// previously written by [`Self::save_snapshot`], validating header magic,
    /// format version, structural bounds, and the trailing 64-bit FNV-1a
    /// integrity checksum.
    pub fn load_snapshot(reader: &mut impl Read) -> Result<(Self, Interner), SnapshotError> {
        let mut magic = [0u8; 8];
        reader.read_exact(&mut magic)?;
        if &magic != SNAPSHOT_MAGIC {
            return Err(SnapshotError::InvalidMagic);
        }
        let version = read_u32(reader)?;
        if version != SNAPSHOT_VERSION {
            return Err(SnapshotError::UnsupportedVersion(version));
        }

        let (mut prog, interner, computed_checksum) = {
            let mut hr = Fnv64Reader::new(reader);

            let interner = Interner::read_binary(&mut hr)?;
            let mut prog = Self {
                public_concept_slots: read_bool_vec_packed(&mut hr)?,
                named_individual_slots: read_bool_vec_packed(&mut hr)?,
                next_synth_concept: read_u32(&mut hr)?,
                next_synth_role: read_u32(&mut hr)?,
                saturated: read_bool(&mut hr)?,
                inconsistent: read_bool(&mut hr)?,
                ..Self::default()
            };

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let c = ConceptName::from_raw(read_u32(&mut hr)?);
                let ds = read_concept_vec(&mut hr)?;
                prog.intersection_def.insert(c, ds);
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let r = RoleName::from_raw(read_u32(&mut hr)?);
                let m = read_usize(&mut hr)?;
                let mut set = BTreeSet::new();
                for _ in 0..m {
                    set.insert(ConceptName::from_raw(read_u32(&mut hr)?));
                }
                prog.domain.insert(r, set);
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let r = RoleName::from_raw(read_u32(&mut hr)?);
                let m = read_usize(&mut hr)?;
                let mut set = BTreeSet::new();
                for _ in 0..m {
                    set.insert(ConceptName::from_raw(read_u32(&mut hr)?));
                }
                prog.range.insert(r, set);
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.transitive.insert(RoleName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.symmetric.insert(RoleName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let p = RoleName::from_raw(read_u32(&mut hr)?);
                let q = RoleName::from_raw(read_u32(&mut hr)?);
                prog.inverse.insert((p, q));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.bottom_classes
                    .insert(ConceptName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let a = ConceptName::from_raw(read_u32(&mut hr)?);
                let b = ConceptName::from_raw(read_u32(&mut hr)?);
                prog.disjoint_pairs.insert((a, b));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let head = ConceptName::from_raw(read_u32(&mut hr)?);
                let m = read_usize(&mut hr)?;
                let mut defs = Vec::with_capacity(m.min(65_536));
                for _ in 0..m {
                    defs.push(read_concept_vec(&mut hr)?);
                }
                prog.one_way_intersections.insert(head, defs);
            }

            let n = read_usize(&mut hr)?;
            prog.raw_chain_rules.reserve(n.min(65_536));
            for _ in 0..n {
                let left = RoleName::from_raw(read_u32(&mut hr)?);
                let right = RoleName::from_raw(read_u32(&mut hr)?);
                let head = RoleName::from_raw(read_u32(&mut hr)?);
                prog.raw_chain_rules.push(BinaryChainRule { left, right, head });
            }

            let n = read_usize(&mut hr)?;
            prog.raw_forall_rules.reserve(n.min(65_536));
            for _ in 0..n {
                let class = ConceptName::from_raw(read_u32(&mut hr)?);
                let role = RoleName::from_raw(read_u32(&mut hr)?);
                let target = ConceptName::from_raw(read_u32(&mut hr)?);
                prog.raw_forall_rules.push(ForallRule {
                    class,
                    role,
                    target,
                });
            }

            let n = read_usize(&mut hr)?;
            prog.raw_exists_rules.reserve(n.min(65_536));
            for _ in 0..n {
                let role = RoleName::from_raw(read_u32(&mut hr)?);
                let filler = read_opt_concept(&mut hr)?;
                let head = ConceptName::from_raw(read_u32(&mut hr)?);
                prog.raw_exists_rules.push(ExistsRule { role, filler, head });
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.asymmetric_roles
                    .insert(RoleName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.irreflexive_roles
                    .insert(RoleName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let p = RoleName::from_raw(read_u32(&mut hr)?);
                let q = RoleName::from_raw(read_u32(&mut hr)?);
                prog.disjoint_role_pairs.insert((p, q));
            }

            let n = read_usize(&mut hr)?;
            prog.has_value_rhs.reserve(n.min(65_536));
            for _ in 0..n {
                let c = ConceptName::from_raw(read_u32(&mut hr)?);
                let r = RoleName::from_raw(read_u32(&mut hr)?);
                let a = IndividualName::from_raw(read_u32(&mut hr)?);
                prog.has_value_rhs.push((c, r, a));
            }

            let n = read_usize(&mut hr)?;
            prog.has_value_lhs.reserve(n.min(65_536));
            for _ in 0..n {
                let c = ConceptName::from_raw(read_u32(&mut hr)?);
                let r = RoleName::from_raw(read_u32(&mut hr)?);
                let a = IndividualName::from_raw(read_u32(&mut hr)?);
                prog.has_value_lhs.push((c, r, a));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.has_value_unsat
                    .insert(ConceptName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            prog.max_cardinality_zero.reserve(n.min(65_536));
            for _ in 0..n {
                let c = ConceptName::from_raw(read_u32(&mut hr)?);
                let r = RoleName::from_raw(read_u32(&mut hr)?);
                let d = read_opt_concept(&mut hr)?;
                prog.max_cardinality_zero.push((c, r, d));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.functional_roles
                    .insert(RoleName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                prog.inverse_functional_roles
                    .insert(RoleName::from_raw(read_u32(&mut hr)?));
            }

            let n = read_usize(&mut hr)?;
            prog.raw_maxc1_rules.reserve(n.min(65_536));
            for _ in 0..n {
                let class = ConceptName::from_raw(read_u32(&mut hr)?);
                let role = RoleName::from_raw(read_u32(&mut hr)?);
                let filler = read_opt_concept(&mut hr)?;
                prog.raw_maxc1_rules.push(MaxCardOneRule {
                    class,
                    role,
                    filler,
                });
            }

            let n = read_usize(&mut hr)?;
            prog.raw_has_key_rules.reserve(n.min(65_536));
            for _ in 0..n {
                let class = ConceptName::from_raw(read_u32(&mut hr)?);
                let m = read_usize(&mut hr)?;
                let mut roles = Vec::with_capacity(m.min(65_536));
                for _ in 0..m {
                    roles.push(read_role(&mut hr)?);
                }
                prog.raw_has_key_rules.push(HasKeyRule { class, roles });
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let inds = read_ind_vec(&mut hr)?;
                let cnt = read_usize(&mut hr)?;
                prog.set_explicit_same_count(&inds, cnt);
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let inds = read_ind_vec(&mut hr)?;
                let cnt = read_usize(&mut hr)?;
                if cnt > 0 {
                    prog.explicit_diff_axioms.insert(inds, cnt);
                }
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let k = ConceptName::from_raw(read_u32(&mut hr)?);
                let sups = read_concept_vec(&mut hr)?;
                prog.subclass_seed.insert(k, sups.into_iter().collect());
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let k = RoleName::from_raw(read_u32(&mut hr)?);
                let m = read_usize(&mut hr)?;
                let mut sups = FxSet::default();
                for _ in 0..m {
                    sups.insert(RoleName::from_raw(read_u32(&mut hr)?));
                }
                prog.subprop_seed.insert(k, sups);
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let ax = crate::snapshot_codec::read_axiom(&mut hr)?;
                let cnt = read_usize(&mut hr)?;
                if cnt > 0 {
                    prog.source_tbox_axioms.insert(ax, cnt);
                }
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let cid = ConceptName::from_raw(read_u32(&mut hr)?);
                let key = match read_u8(&mut hr)? {
                    0 => SynthConceptKey::Or(read_concept_vec(&mut hr)?),
                    1 => SynthConceptKey::And(read_concept_vec(&mut hr)?),
                    2 => {
                        let r = RoleName::from_raw(read_u32(&mut hr)?);
                        let a = IndividualName::from_raw(read_u32(&mut hr)?);
                        SynthConceptKey::ExistsValue(r, a)
                    }
                    3 => {
                        let r = RoleName::from_raw(read_u32(&mut hr)?);
                        let f = read_opt_concept(&mut hr)?;
                        SynthConceptKey::Exists(r, f)
                    }
                    4 => {
                        let r = RoleName::from_raw(read_u32(&mut hr)?);
                        let inner = crate::snapshot_codec::read_concept_root(&mut hr)?;
                        SynthConceptKey::NestedForall(r, inner)
                    }
                    tag => {
                        return Err(SnapshotError::CorruptData(format!(
                            "invalid SynthConceptKey tag {tag}"
                        )));
                    }
                };
                prog.synth_concept_keys.insert(key, cid);
            }

            let n = read_usize(&mut hr)?;
            for _ in 0..n {
                let rid = RoleName::from_raw(read_u32(&mut hr)?);
                let l = RoleName::from_raw(read_u32(&mut hr)?);
                let r = RoleName::from_raw(read_u32(&mut hr)?);
                prog.synth_role_keys.insert((l, r), rid);
            }

            prog.equiv = read_equiv_table(&mut hr)?;
            prog.class_store = CompactClassStore::read_binary(&mut hr)?;
            prog.role_store = CompactRoleStore::read_binary(&mut hr)?;

            (prog, interner, hr.finish())
        };

        let expected_checksum = read_u64(reader)?;
        if expected_checksum != computed_checksum {
            return Err(SnapshotError::ChecksumMismatch {
                expected: expected_checksum,
                actual: computed_checksum,
            });
        }

        // Deterministically rebuild static TBox/RBox trigger & B-step reverse
        // indexes (including the incremental `DifferentIndividuals` clash index).
        prog.compile_static_rules();

        Ok((prog, interner))
    }

    /// Convenience wrapper around [`Self::save_snapshot`] writing to a file via
    /// a 256 KiB buffered writer.
    pub fn save_snapshot_file(
        &self,
        interner: &Interner,
        path: impl AsRef<Path>,
    ) -> Result<(), SnapshotError> {
        let file = File::create(path)?;
        let mut writer = BufWriter::with_capacity(SNAPSHOT_IO_BUF_BYTES, file);
        self.save_snapshot(interner, &mut writer)
    }

    /// Convenience wrapper around [`Self::load_snapshot`] reading from a file
    /// via a 256 KiB buffered reader.
    pub fn load_snapshot_file(path: impl AsRef<Path>) -> Result<(Self, Interner), SnapshotError> {
        let file = File::open(path)?;
        let mut reader = BufReader::with_capacity(SNAPSHOT_IO_BUF_BYTES, file);
        Self::load_snapshot(&mut reader)
    }
}
