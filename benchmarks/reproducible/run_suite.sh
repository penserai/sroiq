#!/usr/bin/env bash
# Automated reproducible standard-corpus benchmark runner for SROIQ.
#
# Runs LUBM-10, LUBM-100 (pass `--lubm-1000` for 139.9M -> 273.1M triples),
# LUBM-Q9 parallel zero-copy CSR WCOJ, UOBM-DL + 10k-asset Hybrid OBDA,
# Claros, and Reactome (high-degree hubs + incremental SHACL Core), streaming
# compact gzipped JSONL evidence and cryptographic SHA-256 checksums.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/../.." && pwd)"
OUT_DIR="${ROOT_DIR}/benchmarks/reproducible/evidence"
mkdir -p "${OUT_DIR}"

EXTRA_ARGS=("$@")
CARGO_CMD="${CARGO_CMD:-cargo}"

echo "==> Building release binary bench_reproducible_corpus..."
(cd "${ROOT_DIR}" && ${CARGO_CMD} build --release --locked -p sroiq-bench --bin bench_reproducible_corpus)

RAW_JSONL="${OUT_DIR}/results.jsonl"
GZ_JSONL="${OUT_DIR}/results.jsonl.gz"
SUMMARY_MD="${OUT_DIR}/SUMMARY.md"

echo "==> Running reproducible standard-corpus suite..."
"${ROOT_DIR}/target/release/bench_reproducible_corpus" \
    --jsonl "${RAW_JSONL}" \
    --summary "${SUMMARY_MD}" \
    "${EXTRA_ARGS[@]}"

gzip -9 -f "${RAW_JSONL}"

echo "==> Generating SHA-256 evidence manifest..."
(
    cd "${OUT_DIR}"
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum results.jsonl.gz SUMMARY.md > SHA256SUMS.txt
        sha256sum -c SHA256SUMS.txt
    else
        shasum -a 256 results.jsonl.gz SUMMARY.md > SHA256SUMS.txt
        shasum -a 256 -c SHA256SUMS.txt
    fi
)

echo "==> Done! Compact evidence written to ${OUT_DIR}:"
ls -lh "${OUT_DIR}"
