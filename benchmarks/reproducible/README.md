# Reproducible Standard-Corpus Benchmark Suite

This directory provides automated, Dockerized reproduction scripts, cryptographic SHA-256 manifests, and compact compressed JSONL evidence (`evidence/results.jsonl.gz`) covering all four canonical evaluation corpora of the `sroiq` high-scale reasoning roadmap:

| Corpus | Workload Focus |
| :--- | :--- |
| **LUBM-10 / LUBM-100 / LUBM-1000** | Zero-AST streaming N-Triples ingestion, parallel BSP columnar CSR materialization throughput, RAM density (`B/fact`, `B/in` incl. IRI arena), peak RSS, p50/p99 FBF ADD/DEL latency, and parallel zero-copy CSR WCOJ (`LUBM-Q9`, byte-identical across `threads ∈ {1, 2, 4, 8}`). |
| **UOBM-DL + 10k-Asset Hybrid OBDA** | Full OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) consistency, classification, and realization parity between `HybridReasoner` and monolithic `ReasonerSession`, plus microsecond pure-RL FBF updates on 10,000-asset hybrid graphs mixing disjunctions and qualified cardinalities ($\ge 2$). |
| **Claros** | Dense cultural-heritage graph with inverse roles, symmetric roles, domain/range, 3-hop `prp-spo2` property chains, and `owl:sameAs` inverse-functional merges; cold saturation, RAM density, and dense-cycle FBF p50/p99 ADD/DEL latency. |
| **Reactome** | Biomedical pathway graph with ultra-high-degree metabolic cofactor hubs (ATP/ADP/H2O/NAD+/GTP across 10,000 biochemical reactions), backward-pruned hub FBF ADD/DEL latency, and sub-millisecond incremental W3C SHACL Core validation diffs. |

## Quick Reproduction

### Native (Rust 1.88+)

```bash
# Default suite (LUBM-10, LUBM-100, LUBM-Q9 WCOJ, UOBM-DL + 10k OBDA, Claros, Reactome)
./benchmarks/reproducible/run_suite.sh

# Full 273M-fact scale suite (adds LUBM-1000: 139.9M -> 273.1M facts, ~4.1 GiB RSS)
./benchmarks/reproducible/run_suite.sh --lubm-1000
```

### Docker (Pinned Rust 1.88 Toolchain)

```bash
docker build -f benchmarks/reproducible/Dockerfile -t sroiq-reproducible-bench .
docker run --rm -v "$(pwd)/benchmarks/reproducible/evidence:/workspace/benchmarks/reproducible/evidence" \
    sroiq-reproducible-bench
```

### Verify Published Evidence Checksums

```bash
cd benchmarks/reproducible/evidence
shasum -a 256 -c SHA256SUMS.txt
gzip -dc results.jsonl.gz
```
