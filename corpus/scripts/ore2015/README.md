# Sparse ORE 2015 external-DL gate

`sparse.py` evaluates the deterministic prefix of the ORE 2015 DL
classification order without downloading or retaining the complete 725 MB ZIP.
It range-fetches and verifies the central directory, metadata, and each selected
ontology's CRC; only one uncompressed ontology exists locally at a time.

A passing cell requires native SROIQ, HermiT, and Openllet to complete and agree
on consistency and the closed named-class taxonomy. Installed additional
references are also compared. The outer controller enforces a hard process-group
deadline and retains every timeout, execution error, or disagreement.

```sh
cargo build --release -p sroiq-bench --bin reasoner-agreement
python3 corpus/scripts/ore2015/sparse.py \
  --exe target/release/reasoner-agreement \
  --output /tmp/ore2015-dl-100 \
  --limit 100 --timeout 180
```

Long gates write `run-state.json` before the first ontology. If a controller is
interrupted, repeat the identical command with `--resume`. Resume verifies the
binary, selection, limits, completed JSONL prefix, and every retained artifact
hash before appending the next ontology. A completed run cannot be resumed; use
a new output directory for a fresh independent sample.

Use `--dry-run` to materialize only the authenticated selection. The pinned
Zenodo record is DOI `10.5281/zenodo.18578`; the script records archive identity,
input CRC/SHA-256, executable SHA-256, commands, reports, and streaming JSONL.
The corpus license applies to downloaded ontology bytes; generated reports do
not redistribute the ontology inputs.

## Multi-Track Konclude Parity Runner (`run_konclude_track.py`)

Streams any of the three ORE 2015 DL tracks (`classification`, `instantiation`,
`consistency`) directly against `realize_agreement` (SROIQ vs. Konclude),
writing compressed streaming `.jsonl.gz` results and `summary.json`:

```sh
cargo build --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin realize_agreement
python3 sroiq/corpus/scripts/ore2015/run_konclude_track.py \
  --track instantiation \
  --exe sroiq/target/release/realize_agreement \
  --output .sroiq-deliverables/ore2015-instantiation-30-39 \
  --start 30 --limit 10 --timeout 45
```

### Verified ORE 2015 DL Instantiation Parity vs. Konclude v0.7.0
- **Ranks 0–29**: **30 / 30 (100%) EXACT PASS** vs. Konclude.
- **Ranks 30–39**: **9 / 9 evaluated (100%) EXACT PASS** vs. Konclude (1 >50 MB ontology skipped; includes 266,754-axiom / 43,298-individual `ALEHIF+` `ore_ont_16701.owl` in `5.37s`, 32,959-axiom `ALEHOIF+(D)` `ore_ont_10391.owl` in `11.20s`, and `SHOIN(D)` `ore_ont_10892.owl` / `ore_ont_11305.owl`).
- **Cumulative Ranks 0–39**: **39 / 39 (100%) exact bit-for-bit realization parity, 0 mismatches, 0 timeouts**.


