# SROIQ Preprint & Machine-Checked Lean 4 Companion Artifact

This directory contains the LaTeX manuscript, compiled PDF preprint,
**zero-`sorry` Lean 4 formalization of every proposition and theorem in the paper**,
and raw empirical benchmark datasets accompanying:

> **SROIQ: A Byte-Deterministic, Source-Certified Hybrid OWL 2 DL Reasoner
> with Three-Tier Incremental Updates, Worst-Case Optimal
> SPARQL-OWL Joins, and Lean 4 Proof Verification**
>
> **Authors:** Renzo Sanchez-Silva (`renzo@tesserai.io`) and Gemini Neon

## Directory Layout

| Path | Contents |
| --- | --- |
| `sroiq-paper.tex`, `references.bib`, `Makefile` | Manuscript LaTeX source & Dockerized TeXLive build |
| `sroiq-paper.pdf` | Compiled camera-ready preprint PDF |
| `lean/` | **Self-contained Lean 4 (`v4.36.0`, core `Init`-only, zero Mathlib) proof suite** |
| `lean/SroiqProofs/Semantics.lean` | Formal Tarskian semantics of object-level $\mathcal{SROIQ}$ (incl. qualified cardinality via `List.Nodup`) |
| `lean/SroiqProofs/CountermodelSoundness.lean` | **Proposition 1**: Source-certified countermodel soundness + `Fin k` boolean decidability bridge |
| `lean/SroiqProofs/PopulationCancellation.lean` | **Proposition 2a & 2b**: Finite-population disjoint-union cancellation (`fin_pigeonhole`) & functional fibre divisibility |
| `lean/SroiqProofs/DisjointUnionIsolation.lean` | **Theorem 1**: Disjoint-union connected-component isolation (`I₁ ⊔ I₂`) |
| `lean/SroiqProofs/DirectedConeIsolation.lean` | **Theorem 2**: Intra-component directed influence-cone isolation via `Dom ⊕ Nat` clique top-extension |
| `lean/SroiqProofs/FbfSoundness.lean` | **Theorem 3a, 3b & 3c**: Backward-pruned FBF/DRed exactness, `O(\|touched\|)` cancellation rollback atomicity, & `O(\|net_added\|)` incremental clash soundness |
| `lean/SroiqProofs/WcojSoundness.lean` | **Theorem 4a & 4b**: `RoleQueryIndex` two-sided sandwich exactness & Leapfrog Triejoin sorted intersection / cyclic triangle exactness |
| `lean/SroiqProofs/StratifiedDatalog.lean` | **Theorem 5a–5n**: Stratified Datalog uniqueness, `O(1)` unchanged-stratum skip, stratum-by-stratum FBF exactness, key-local SHACL maintenance, canonical `owl:sameAs` quotient soundness/completeness, redundant `owl:sameAs` retraction & component-local split FBF exactness, `O(1)` `DifferentIndividuals` clash conservation, & component-local hybrid $\bot$-locality delta coupling |
| `lean/SroiqProofs/Track4Frontiers.lean` | **Theorem 6a–6e**: Monotonic TBox/RBox rule addition exactness, Rule-DRed TBox/RBox retraction & mixed delta exactness, always-exact W3C SPARQL 1.1 §8.2 Hash `MINUS`, CSR `owl:sameAs` canonical join & member expansion exactness, & parallel non-deterministic tableau three-valued verdict soundness |
| `lean/SroiqProofs/Track5Frontiers.lean` | **Theorem 7a–7d**: Demand-driven lock-free `OnceLock` lazy RBox DFA equivalence, branch-free deterministic pre-disjunction seed prefix reuse soundness, equality-rule-aware component-local `owl:sameAs` split exactness, & live SPARQL 1.1 Update incremental delta exactness |
| `lean/SroiqProofs/Track6Frontiers.lean` | **Theorem 8a–8d**: Generalized qualified `AtMost(k)` pigeonhole unsatisfiability, native dense `Rat` (`mkRat`) interval refutation soundness + open-interval witness, `O(1)` `NonemptyFastIndex` early-exit soundness, & immutable-snapshot SHIF coupling decline latching exactness |
| `lean/SroiqProofs/Track7Frontiers.lean` | **Theorem 9a–9e**: Individual-model non-subsumption pruning, component-local automorphism soundness, arbitrary-$k$ `List.Nodup` cardinality refutation, gap-free IEEE 754 order-rank soundness, & product-DFA disjointness induction |
| `lean/SroiqProofs/Track8Frontiers.lean` | **Theorem 10a–10d**: Separating empty-closure refutation soundness & necessity counterexample, monotonic snapshot IDs preventing ABA cache aliasing, inert-type pre-filtering completeness, & CR2-closed seeding completeness |
| `lean/SroiqProofs/Track9Frontiers.lean` | **Theorem 11a–11h**: Canonical-model non-subsumption & realization-denial harvesting soundness, vacuous property domain/range conservative removal, ABox-free TBox taxonomy reduction, necessary $\bot$-locality activator soundness, disjunctive equivalence splitting, Horn-strengthening sandwich completeness, & redundant edge-local filler skip exactness |
| `lean/SroiqProofs/Track10Frontiers.lean` | **Theorem 12a–12g**: Compact `DifferentIndividuals` clique group equivalence, inconsistent ontology taxonomy short-circuit exactness, finite `DataRange::OneOf` conservative extension, capacity-inert `ObjectHasValue` upper-cardinality non-merge soundness, zero-allocation subset+cardinality label equality, session-shared saturated base model witness soundness, & isolated fresh TBox probe equisatisfiability |
| `lean/SroiqProofs/Track11Frontiers.lean` | **Theorem 13a–13f**: Inert RHS existential-role elimination taxonomy exactness, positive 1-element total model consistency, Step-1 satisfiability caching & frontier partition exactness, retained prefix-cell assumption witness soundness, signed equivalence clause quotient equisatisfiability, & streaming annotation-filtered XML / parallel chunked OFN equivalence |
| `lean/SroiqProofs/Track12Frontiers.lean` | **Theorem 14a–14e**: Mixed zoned/unzoned `xsd:dateTime` (±14h XSD 1.1 §3.3.7.4) partial-order soundness, canonical `xsd:hexBinary`/`xsd:base64Binary` length & decode congruence, cyclic multi-pattern product-DFA + bounded-length DP induction, bounded-memory `BufRead` wave-parallel OFN & rolling XML annotation-skip equivalence, linear-bitset Hasse marking equivalence, & equality-free conflict-free `FunctionalDataProperty` soundness |
| `lean/SroiqProofs/Track13Frontiers.lean` | **Theorem 15a–15e**: Full-DL SPARQL semi-join domain pushdown exactness for `OPTIONAL` (`LeftJoin`) and `Join`, cross-subject batch negative data-property refutation soundness, `owl:Thing` LHS GCI & equivalence Horn-$\mathcal{SHIF}$ admission exactness, datatype-choice clash-free model harvesting soundness, & monotonic `node_epoch` dirty-check cache exactness |
| `lean/SroiqProofs/ExportedCertificates.lean` | Verbatim certificates emitted by `sroiq::certificates` / `kernel_cert` (**28 kernel-replayed proofs**), verified via `by decide`, constructive modus ponens, `rcases`/Skolem, `AtMost(k)` pigeonhole & arbitrary-$k$ `List.Nodup`, finite-population cancellation & functional fibre divisibility, `Eq.subst`, `Int`/zoned & unzoned ±14h temporal/IEEE-rank/`String.length` `omega`, native dense `Rat`, `Bool` `cases`, canonical `hexBinary`/`base64Binary`, & inline-DFA acyclic/cyclic multi-pattern regex DP induction |
| `lean/SroiqProofs/AxiomAudit.lean` | Kernel `#print axioms` audit across all **151** exported theorems & certificates |
| `lean/verify.sh`, `lean/Dockerfile` | One-command native or Dockerized Lean 4 verification script |
| `data/lean4-axiom-audit.txt` | Captured Lean 4 `v4.36.0` kernel `#print axioms` audit output |
| `data/ore2015_6track_per_ontology.csv` | All 90 ORE 2015 ontologies (Panel A: 6 tracks × 15 ranks, 20 MiB guard, 20 s timeout) |
| `data/ore2015_6track_summary.json` | Post-Track-13 Panel A summary (`73/73` SROIQ completions, `0` mismatches, `0` SROIQ timeouts, **`72–0` / `100.0%` clean sweep across all 6/6 tracks** vs. Konclude, `3.79×` aggregate / `8.24×` geomean / `7.97×` median) |
| `data/ore2015_expanded_180_per_ontology.csv` | Expanded 180-ontology ORE 2015 Panel B (6 tracks × 30 ranks, 600 MiB guard, 30 s timeout, **180/180 non-skipped**, up to 550.0 MiB / 3.14M axioms) |
| `data/ore2015_expanded_180_summary.json` | Post-Track-13 Panel B summary (**`180/180` non-skipped / `0` skipped**, **`0/180` SROIQ timeouts**, **`176–1` / `99.4%`** jointly timed wins vs. Konclude [5/6 tracks swept 100%, sole 10 ms margin on `ore_ont_10702`], `5.35×` aggregate / `7.54×` geomean / `7.25×` median, `0` true SROIQ mismatches) |
| `data/ore2015_expanded_300_per_ontology.csv` | Post-Track-13 expanded 300-ontology ORE 2015 Panel C (6 tracks × 50 ranks, 600 MiB guard, 30 s timeout, **300/300 non-skipped**, 55 ontologies $>20$ MiB up to 563.5 MiB / 3.18M axioms) |
| `data/ore2015_expanded_300_summary.json` | Post-Track-13 Panel C summary (**`300/300` non-skipped / `0` skipped**, **`0/300` SROIQ timeouts**, **`290–4` / `98.6%`** jointly timed wins—**4/6 tracks swept 100%**: `147–0` EL sweep + `50–0` `dl_classification`—`4.82×` aggregate / `7.28×` geomean / `7.11×` median, `0` true SROIQ mismatches, `ore_ont_1833` closed in `2.98 s`, `ore_ont_2574` solved in `26.92 s` while Konclude times out `>30 s`) |
| `data/track12_frontiers.csv` | Track 12 bounded-memory `BufRead` streaming ingestion RSS (`ore_ont_3524` `922.3 MiB`, `ore_ont_4572` `394.4 MiB`, `ore_ont_10621` `2143.7 MiB`) & 6 newly kernel-verified Lean 4 certificates |
| `data/track13_frontiers.csv` | Track 13 full-DL SPARQL `OPTIONAL` semi-join pushdown (`biopharma_large_abox` `q3`: `226,378 ms → 69 ms`, **3,281×**), 5 Panel C bottleneck closures + `ore_ont_1833` timeout closure (`0/300` SROIQ timeouts), and Theorem 15 (`151` Lean 4 proofs) |
| `data/head_to_head_reasoners.csv` | Cold-process 3-run median comparison vs. Konclude v0.7.0 and HermiT 1.4.5 |
| `data/docker_triple_stores_uobm.csv` | Live Dockerized GraphDB Free 10.8.1 & Virtuoso 7 (`rdfs_rule_set` + default) vs. SROIQ on `UOBM-DL-1` |
| `data/scale_stress_lubm.csv` | Linear $O(N)$ scaling & Leapfrog Triejoin WCOJ (`LUBM-1`–`LUBM-200`, up to 90,200 individuals / 282,232 axioms) |
| `data/incremental_updates.csv` | Tier 1 (1k–100k clusters), Tier 2 (single-hub `LUBM-1`), and conservative fallback (`UOBM-DL-1`, `BioPharma`) |
| `data/rl_fbf_hub_incremental.csv` | Tier 0 backward-pruned FBF/DRed on 100%-connected hub OWL 2 RL graphs (1k–100k ind) + Naive-DRed vs. FBF ablation |
| `data/track4_frontiers.csv` | Track 4 3-trial median benchmarks: incremental RL TBox/RBox deltas (100k ind), CSR SPARQL/bidirectional paths/Hash OPTIONAL+MINUS/CONSTRUCT, & parallel non-Horn tableau search (1k–4k leaves) |
| `data/track5_frontiers.csv` | Track 5 3-trial uncontended median benchmarks: kernel-replayed Lean 4 & typed LFSC export, lazy RBox DFAs + batched GALEN SHIF (`89.06 ms`), UOBM-DL-1 seed prefix cache (`181.20 ms`), 100k-ind equality-rule-aware local `owl:sameAs` splits (`2.5 µs`), & SPARQL 1.1 `DESCRIBE` / `GRAPH` / live Updates |
| `data/track6_frontiers.csv` | Track 6 3-run × 3–5-trial uncontended median benchmarks: ORE 2015 outlier closure (`ore_ont_14883` `793.56 ms` / 11.9×, `ore_ont_1066` `12.25 ms` consistency, `ore_ont_9724` `7.10 s`), real GALEN (`72.22 ms`), UOBM-DL-1 (`167.8 ms` cold / `3.19 ms` warm), & `AtMost(2)` / `Rat` / `Bool` / `String` Lean 4 kernel certificate export |
| `data/track7_frontiers.csv` | Track 7 3-run × 3–5-trial uncontended median benchmarks: ORE 2015 realization outliers (`ore_ont_5205` `82.29 ms` / 61.6×, `ore_ont_4780` `108.49 ms` / 30.6×, `ore_ont_10481` `107.49 ms` / 6.98×, `ore_ont_8359` `637.40 ms`, `ore_ont_12084` `569.06 ms`) & arbitrary-$k$ `List.Nodup`, zoned `xsd:dateTime`, IEEE 754 `xsd:double` gap, & inline-DFA `xsd:string` pattern Lean 4 certificates |
| `SHA256SUMS.txt` | Cryptographic SHA-256 manifest of every proof file, dataset, and manuscript source |

## 1. Machine-Verify All Paper Proofs in Lean 4 (< 5 seconds)

Zero Mathlib or external Lake packages are required—only Lean 4 `v4.36.0` core `Init`:

```bash
# Option A: Native Lean 4 / elan (reads lean-toolchain automatically)
cd paper/lean
./verify.sh

# Option B: Reproducible Docker container (no local Lean installation required)
cd paper/lean
./verify.sh --docker
```

Expected final line:
```text
==> PASS: 151 theorems & exported certificates kernel-verified (0 sorry, 0 custom axioms).
```

## 2. Verify Cryptographic Checksums

```bash
cd paper
shasum -a 256 -c SHA256SUMS.txt
```

## 3. Reproduce Empirical Benchmarks

All Rust benchmarks use the workspace release build (`cargo +1.88` matches CI):

```bash
# Soundness unit & differential tests (Tier-0 FBF, Tier-2 adversarial, Lean 4 export, WCOJ)
cargo +1.88 test -p sroiq-tableau --test rl_fbf_incremental
cargo +1.88 test -p sroiq-tableau --lib -- rl::tests ql::tests localized_abox::tests certificates::tests wcoj::tests role_queries::tests

# Table 4: Scale stress-test (compact LUBM-schema generator: 451 ind/univ, 1..200 universities)
cargo +1.88 run --release -p sroiq-bench --bin bench_scale_stress -- --tiers 1,10,50,100,200

# Table 5: Tier 0 (100%-connected hub RL FBF), Tier 1 (1k-100k clusters), and Tier 2 (single-hub LUBM-1 + fallback)
cargo +1.88 run --release -p sroiq-bench --bin bench_rl_fbf
cargo +1.88 run --release -p sroiq-bench --bin bench_localized_incremental
cargo +1.88 run --release -p sroiq-bench --bin bench_incremental_churn

# Table 6: Reproducible Standard-Corpus Suite (LUBM-10/100/1000, LUBM-Q9 CSR WCOJ, UOBM-DL + 10k OBDA, Claros, Reactome + 2k SHACL)
../benchmarks/reproducible/run_suite.sh --lubm-1000

# Table 7: Track 4 Core-Engine Frontiers (Incremental TBox/RBox Rule-DRed, CSR SPARQL Hash Joins & Bidirectional Paths, Parallel Tableau Search)
cargo +1.88 run --release -p sroiq-bench --bin bench_track4_frontiers

# Table 8: Track 5 Core-Engine Frontiers (Kernel-Replayed Lean 4/LFSC Export, Lazy RBox DFAs & GALEN 89.1 ms, Rule-Aware Local Splits, SPARQL 1.1 DESCRIBE/GRAPH/Updates)
cargo +1.88 run --release -p sroiq-bench --bin bench_track5_frontiers

# Table 9: Track 6 Non-Horn TBox Acceleration, ORE 2015 Outliers & Complete Kernel Certificates (AtMost(2), Rat, Bool, String)
cargo +1.88 run --release -p sroiq-bench --bin bench_track6_frontiers

# Table 10: Track 7 ORE 2015 Realization Acceleration & Arbitrary-k/Temporal/IEEE-754/Regex-DFA Kernel Certificates
cargo +1.88 run --release -p sroiq-bench --bin bench_track7_frontiers

# Table 1: ORE 2015 6-Track panel (streamed from Zenodo DOI 10.5281/zenodo.18578)
python3 corpus/scripts/ore2015/run_6track_panel.py --start 0 --limit 15 --timeout 20

# Tables 2 & 3: Head-to-head reasoners + Dockerized GraphDB Free 10.8.1 & Virtuoso 7 (rdfs_rule_set)
docker compose -f benchmarks/docker-head-to-head/docker-compose.yml up -d
python3 benchmarks/docker-head-to-head/run_head_to_head.py --output corpus/benchmarks/head-to-head-report.md
```

## 4. Recompile the Preprint PDF

```bash
cd paper
make docker-pdf
```
