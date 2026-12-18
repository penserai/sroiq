//! Checksummed, zero-`unsafe` binary snapshot persistence (`SROIQHB1`) for
//! [`HybridReasoner`] (embedded `SROIQRL1` bulk RL/CSR store + `Interner`,
//! TBox/RBox axioms, DL residue partition, and escalated component boundary).

use super::*;
use crate::rl::SnapshotError;
use crate::snapshot_codec::{
    Fnv64Reader, Fnv64Writer, SNAPSHOT_IO_BUF_BYTES, read_axiom, read_bool, read_u32, read_u64,
    read_usize, write_axiom, write_bool, write_u32, write_u64,
};
use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;

const HYBRID_SNAPSHOT_MAGIC: &[u8; 8] = b"SROIQHB1";
const HYBRID_SNAPSHOT_VERSION: u32 = 1;

fn write_sorted_axiom_multiset(
    w: &mut impl Write,
    map: &FxMap<Axiom, usize>,
) -> std::io::Result<()> {
    let mut encoded: Vec<(Vec<u8>, usize)> = Vec::with_capacity(map.len());
    for (ax, &cnt) in map {
        if cnt == 0 {
            continue;
        }
        let mut buf = Vec::new();
        write_axiom(&mut buf, ax)?;
        encoded.push((buf, cnt));
    }
    encoded.sort_by(|a, b| a.0.cmp(&b.0));
    write_u64(w, encoded.len() as u64)?;
    for (bytes, cnt) in encoded {
        w.write_all(&bytes)?;
        write_u64(w, cnt as u64)?;
    }
    Ok(())
}

impl HybridReasoner {
    /// Persist this [`HybridReasoner`] into a checksummed, zero-`unsafe`,
    /// byte-deterministic `SROIQHB1` binary stream.
    ///
    /// Embeds the saturated Phase 2 `SROIQRL1` columnar/CSR store and
    /// `Interner` verbatim so reload bypasses 100% of RL saturation on the
    /// bulk RL-pure graph and reconstructs only the compact escalated DL
    /// session.
    pub fn save_snapshot(&self, writer: &mut impl Write) -> Result<(), SnapshotError> {
        writer.write_all(HYBRID_SNAPSHOT_MAGIC)?;
        write_u32(writer, HYBRID_SNAPSHOT_VERSION)?;

        let checksum = {
            let mut hw = Fnv64Writer::new(writer);

            // 1. Embedded saturated `RlProgram` + `Interner` (`SROIQRL1`).
            self.rl_program
                .save_snapshot(self.tbox_rbox.interner(), &mut hw)?;

            // 2. `tbox_rbox` axioms in exact `AxiomId` insertion order.
            let tbox_axioms: Vec<&Axiom> = self.tbox_rbox.axioms().map(|(_, ax)| ax).collect();
            write_u64(&mut hw, tbox_axioms.len() as u64)?;
            for ax in tbox_axioms {
                write_axiom(&mut hw, ax)?;
            }

            // 3. `dl_residue_tbox_ids` & `tbox_nominals` (sorted).
            let mut dl_tids: Vec<u32> = self
                .dl_residue_tbox_ids
                .iter()
                .map(|id| id.as_u32())
                .collect();
            dl_tids.sort_unstable();
            write_u64(&mut hw, dl_tids.len() as u64)?;
            for tid in dl_tids {
                write_u32(&mut hw, tid)?;
            }

            let mut noms: Vec<u32> = self.tbox_nominals.iter().map(|i| i.as_u32()).collect();
            noms.sort_unstable();
            write_u64(&mut hw, noms.len() as u64)?;
            for n in noms {
                write_u32(&mut hw, n)?;
            }

            // 4. Exact RL and DL ABox multisets (deterministically ordered).
            write_sorted_axiom_multiset(&mut hw, &self.rl_abox_counts)?;
            write_sorted_axiom_multiset(&mut hw, &self.dl_abox_counts)?;

            // 5. Partition flags, escalated individuals, and stats.
            write_bool(&mut hw, self.global_escalation)?;
            let mut esc: Vec<u32> = self
                .escalated_individuals
                .iter()
                .map(|i| i.as_u32())
                .collect();
            esc.sort_unstable();
            write_u64(&mut hw, esc.len() as u64)?;
            for e in esc {
                write_u32(&mut hw, e)?;
            }

            write_u64(&mut hw, self.stats.total_axioms as u64)?;
            write_u64(&mut hw, self.stats.rl_axioms as u64)?;
            write_u64(&mut hw, self.stats.dl_residue_axioms as u64)?;
            write_u64(&mut hw, self.stats.total_individuals as u64)?;
            write_u64(&mut hw, self.stats.rl_pure_individuals as u64)?;
            write_u64(&mut hw, self.stats.escalated_individuals as u64)?;
            write_u64(&mut hw, self.stats.total_components as u64)?;
            write_u64(&mut hw, self.stats.rl_pure_components as u64)?;
            write_u64(&mut hw, self.stats.escalated_components as u64)?;

            hw.finish()
        };

        write_u64(writer, checksum)?;
        writer.flush()?;
        Ok(())
    }

    /// Restore a [`HybridReasoner`] previously written by
    /// [`Self::save_snapshot`], validating magic, version, streaming 64-bit
    /// FNV-1a checksum, and structural bounds.
    ///
    /// Skips 100% of RL saturation and full-graph component partitioning;
    /// rebuilds only the compact escalated DL session over the already-known
    /// `escalated_individuals` set.
    pub fn load_snapshot(reader: &mut impl Read) -> Result<Self, SnapshotError> {
        let mut magic = [0u8; 8];
        reader.read_exact(&mut magic)?;
        if &magic != HYBRID_SNAPSHOT_MAGIC {
            return Err(SnapshotError::InvalidMagic);
        }
        let version = read_u32(reader)?;
        if version != HYBRID_SNAPSHOT_VERSION {
            return Err(SnapshotError::UnsupportedVersion(version));
        }

        let (mut hybrid, computed_checksum) = {
            let mut hr = Fnv64Reader::new(reader);

            let (rl_program, interner) = RlProgram::load_snapshot(&mut hr)?;
            let mut tbox_rbox = Ontology::with_interner(interner);
            let tbox_len = read_usize(&mut hr)?;
            for _ in 0..tbox_len {
                tbox_rbox.add_axiom(read_axiom(&mut hr)?);
            }

            let mut dl_residue_tbox_ids = FxSet::default();
            let dt_len = read_usize(&mut hr)?;
            for _ in 0..dt_len {
                let raw = read_u32(&mut hr)?;
                if (raw as usize) >= tbox_len {
                    return Err(SnapshotError::CorruptData(format!(
                        "dl_residue_tbox_id {raw} out of bounds ({tbox_len})"
                    )));
                }
                dl_residue_tbox_ids.insert(AxiomId::from_raw(raw));
            }

            let mut tbox_nominals = FxSet::default();
            let nom_len = read_usize(&mut hr)?;
            for _ in 0..nom_len {
                tbox_nominals.insert(IndividualName::from_raw(read_u32(&mut hr)?));
            }

            let mut rl_abox_counts = FxMap::default();
            let mut rl_abox_by_ind = FxMap::default();
            let rl_len = read_usize(&mut hr)?;
            for _ in 0..rl_len {
                let ax = read_axiom(&mut hr)?;
                let cnt = read_usize(&mut hr)?;
                if cnt > 0 {
                    rl_abox_counts.insert(ax.clone(), cnt);
                    for _ in 0..cnt {
                        index_abox_axiom_by_ind(&ax, &mut rl_abox_by_ind);
                    }
                }
            }

            let mut dl_abox_counts = FxMap::default();
            let mut dl_abox_by_ind = FxMap::default();
            let mut dl_direct_individuals = tbox_nominals.clone();
            let dl_len = read_usize(&mut hr)?;
            for _ in 0..dl_len {
                let ax = read_axiom(&mut hr)?;
                let cnt = read_usize(&mut hr)?;
                if cnt > 0 {
                    collect_abox_individuals(&ax, &mut dl_direct_individuals);
                    dl_abox_counts.insert(ax.clone(), cnt);
                    for _ in 0..cnt {
                        index_abox_axiom_by_ind(&ax, &mut dl_abox_by_ind);
                    }
                }
            }

            let global_escalation = read_bool(&mut hr)?;
            let mut escalated_individuals = FxSet::default();
            let esc_len = read_usize(&mut hr)?;
            for _ in 0..esc_len {
                escalated_individuals.insert(IndividualName::from_raw(read_u32(&mut hr)?));
            }

            let stats = HybridStats {
                total_axioms: read_usize(&mut hr)?,
                rl_axioms: read_usize(&mut hr)?,
                dl_residue_axioms: read_usize(&mut hr)?,
                total_individuals: read_usize(&mut hr)?,
                rl_pure_individuals: read_usize(&mut hr)?,
                escalated_individuals: read_usize(&mut hr)?,
                total_components: read_usize(&mut hr)?,
                rl_pure_components: read_usize(&mut hr)?,
                escalated_components: read_usize(&mut hr)?,
                global_escalation,
            };

            let hybrid = Self {
                tbox_rbox,
                dl_residue_tbox_ids,
                tbox_nominals,
                dl_abox_counts,
                dl_abox_by_ind,
                dl_direct_individuals,
                rl_abox_counts,
                rl_abox_by_ind,
                rl_program,
                sig_coupled_cache: FxMap::default(),
                escalated_individuals,
                escalated_session_abox: FxMap::default(),
                escalated_session: None,
                global_escalation,
                stats,
            };

            (hybrid, hr.finish())
        };

        let expected_checksum = read_u64(reader)?;
        if expected_checksum != computed_checksum {
            return Err(SnapshotError::ChecksumMismatch {
                expected: expected_checksum,
                actual: computed_checksum,
            });
        }

        hybrid.rebuild_escalated_session_only().map_err(|e| {
            SnapshotError::CorruptData(format!("failed to rebuild escalated session: {e}"))
        })?;

        Ok(hybrid)
    }

    /// Convenience wrapper around [`Self::save_snapshot`] writing to a file via
    /// a 256 KiB buffered writer.
    pub fn save_snapshot_file(&self, path: impl AsRef<Path>) -> Result<(), SnapshotError> {
        let file = File::create(path)?;
        let mut writer = BufWriter::with_capacity(SNAPSHOT_IO_BUF_BYTES, file);
        self.save_snapshot(&mut writer)
    }

    /// Convenience wrapper around [`Self::load_snapshot`] reading from a file
    /// via a 256 KiB buffered reader.
    pub fn load_snapshot_file(path: impl AsRef<Path>) -> Result<Self, SnapshotError> {
        let file = File::open(path)?;
        let mut reader = BufReader::with_capacity(SNAPSHOT_IO_BUF_BYTES, file);
        Self::load_snapshot(&mut reader)
    }
}
