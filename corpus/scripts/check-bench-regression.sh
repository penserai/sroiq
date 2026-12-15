#!/usr/bin/env bash
# Phase 15 chunk 4 — numerical regression gate.
#
# Walks the criterion target/criterion tree, compares each bench's
# `new/estimates.json` against `previous/estimates.json`, computes
# the percentage change in the mean point estimate, and fails the
# job if any test regressed by more than the configured threshold.
#
# Usage:
#   check-bench-regression.sh <criterion-dir> [threshold-percent]
#
# Example:
#   check-bench-regression.sh sroiq/target/criterion 10
#
# Threshold default: 10 (i.e. 10% regression). Bumps are not
# enforced — only regressions trigger the gate.
#
# Requires: jq, find, bc.

set -euo pipefail

CRITERION_DIR="${1:?missing criterion dir}"
THRESHOLD_PCT="${2:-10}"

if ! command -v jq >/dev/null 2>&1; then
    echo "::error::jq not found on PATH" >&2
    exit 2
fi
if ! command -v bc >/dev/null 2>&1; then
    echo "::error::bc not found on PATH" >&2
    exit 2
fi

if [ ! -d "$CRITERION_DIR" ]; then
    echo "::warning::criterion dir not found at $CRITERION_DIR — skipping regression check"
    exit 0
fi

regressions=0
checked=0
report=""

# Find every `new/estimates.json` whose sibling `previous/estimates.json` exists.
while IFS= read -r -d '' new_json; do
    bench_dir="$(dirname "$(dirname "$new_json")")"
    previous_json="$bench_dir/previous/estimates.json"
    if [ ! -f "$previous_json" ]; then
        continue
    fi
    bench_name="${bench_dir#"$CRITERION_DIR"/}"

    new_mean=$(jq '.mean.point_estimate' "$new_json")
    prev_mean=$(jq '.mean.point_estimate' "$previous_json")

    # Percentage change. Positive = slower (regression).
    delta_pct=$(echo "scale=4; (($new_mean - $prev_mean) / $prev_mean) * 100" | bc -l)

    checked=$((checked + 1))

    # Compare against threshold via bc (handles floating point).
    is_regression=$(echo "$delta_pct > $THRESHOLD_PCT" | bc -l)
    if [ "$is_regression" -eq 1 ]; then
        regressions=$((regressions + 1))
        report="$report\n::error::REGRESSION $bench_name: ${delta_pct}% slower (threshold: ${THRESHOLD_PCT}%)"
    else
        # Print info line for non-regressions too — visible in CI logs.
        report="$report\nok $bench_name: ${delta_pct}%"
    fi
done < <(find "$CRITERION_DIR" -path '*/new/estimates.json' -print0)

echo -e "Phase 15 chunk 4 — bench regression gate"
echo -e "Threshold: ${THRESHOLD_PCT}%"
echo -e "Checked: $checked benches"
echo -e "Regressions: $regressions"
echo -e "$report"

if [ "$regressions" -gt 0 ]; then
    echo "::error::$regressions bench(es) exceeded the ${THRESHOLD_PCT}% regression threshold"
    exit 1
fi

if [ "$checked" -eq 0 ]; then
    echo "::warning::no bench had a previous baseline to compare against (first run?)"
fi

exit 0
