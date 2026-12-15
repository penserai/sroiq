# ORE 2015 6-Track Competition Report (SROIQ vs. Konclude / HermiT / ELK)

Verified head-to-head evaluation across **all 6 official ORE 2015 competition tracks** (`dl_classification`, `dl_consistency`, `dl_instantiation`, `el_classification`, `el_consistency`, `el_instantiation`) streamed directly from the pinned Zenodo archive (`DOI 10.5281/zenodo.18578`), plus real **GALEN** (`galen.owl.xml`, `ALEHIF+`).

## Reproduce

```bash
cargo build --release --manifest-path sroiq/Cargo.toml -p sroiq-bench \
  --bin realize_agreement --bin reasoner-agreement --bin time-classify

python3 sroiq/corpus/scripts/ore2015/run_6track_panel.py \
  --realize-exe sroiq/target/release/realize_agreement \
  --agreement-exe sroiq/target/release/reasoner-agreement \
  --time-classify-exe sroiq/target/release/time-classify \
  --konclude-bin sroiq/corpus/.konclude/Konclude \
  --output .sroiq-deliverables/ore2015-6track-2026-12-10 \
  --start 0 --limit 15 --timeout 20
```

## 6-Track Summary Scorecard (Apple Silicon, Release Build, 20s Timeout)

| ORE 2015 Track | Reference Engines | Evaluated | Exact Parity Pass | Mismatches | Timeouts | SROIQ Wins vs. Konclude | Konclude Wins | SROIQ Total | Konclude Total | Aggregate Speedup |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `dl_classification` | Konclude + HermiT | 15 (13 non-skipped) | **11 / 13** | **0** | 2 *(incl. HermiT)* | **11** | 1 | 0.75 s | 2.32 s | **3.09×** |
| `dl_consistency` | Konclude + HermiT | 15 (12 non-skipped) | **9 / 12** | **0** | 3 *(2 HermiT)* | **8** | 3 | 9.52 s | 1.27 s | 0.13× |
| `dl_instantiation` | Konclude | 15 (12 non-skipped) | **12 / 12** | **0** | **0** | 5 | 6 | 19.35 s | 7.77 s | 0.40× |
| `el_classification` | Konclude + ELK | 15 (13 non-skipped) | **13 / 13** | **0** | **0** | **13** | **0** | 0.61 s | 3.04 s | **4.98×** |
| `el_consistency` | Konclude + ELK | 15 (12 non-skipped) | **12 / 12** | **0** | **0** | **12** | **0** | 0.25 s | 1.42 s | **5.62×** |
| `el_instantiation` | Konclude | 15 (11 non-skipped) | **11 / 11** | **0** | **0** | **9** | 2 | 3.84 s | 7.13 s | **1.86×** |
| **ALL 6 TRACKS TOTAL** | **Konclude / HermiT / ELK** | **90 (73 non-skipped)** | **68 / 73 (0 mismatches)** | **0** | **5** | **58 (82.9%)** | **12 (17.1%)** | **34.32 s** | **22.95 s** | — |

### Notable Single-Ontology Highlights
- **`ore_ont_9567.owl`** (`ALE+`, `153,017` axioms, `dl_instantiation`): SROIQ **`0.10 s`** vs. Konclude `2.10 s` (**21.0× faster**, exact parity).
- **`ore_ont_13233.owl`** (`ALCRO`, `45,046` axioms, `el_instantiation`): SROIQ **`0.08 s`** vs. Konclude `3.49 s` (**43.6× faster**, exact parity).
- **`ore_ont_14543.owl`** (`ALE+`, `139,358` axioms, `dl_classification`): SROIQ **`0.32 s`** vs. Konclude `1.09 s` (**3.4× faster**, exact parity).
- **`ore_ont_7251.owl`** (`ALE`, `22,597` axioms, `dl_classification`): SROIQ **`0.021 s`** vs. Konclude `0.224 s` (**10.5× faster**, exact parity).
- **EL Tracks Sweep**: **25–0** (`el_classification` + `el_consistency`) vs. Konclude with **0 mismatches** vs. both Konclude and ELK.

## Flagship Biomedical Hard-DL Verification — Real GALEN (`ALEHIF+`)

Real GALEN (`galen.owl.xml`, `2,748` classes, `4,735` axioms, `413` roles, `699` `EquivalentClasses`, `3,291` inferred subsumptions):
- **SROIQ**: parse `9.26 ms`, compile `311.58 ms`, **classify `328.37 ms`** (`650.62 ms` total end-to-end).
- **Konclude v0.7.0**: `159 ms` (total).
- **Taxonomy Agreement**: **`PASS` — Missing: 0, Unexpected: 0, Taxonomy disputes: 0, Consistency agrees: yes** (verified via `reasoner-agreement --check --require-reference konclude`).
