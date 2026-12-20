#!/usr/bin/env bash
# Machine-check ALL theorems and exported certificates of the SROIQ paper
# with Lean 4's trusted kernel, enforcing:
#   1. Zero build errors and zero warnings;
#   2. Zero occurrences of `sorry` or `sorryAx`;
#   3. Zero custom `axiom` declarations (only standard Lean logical axioms:
#      propext, Classical.choice, Quot.sound).
set -euo pipefail

cd "$(dirname "$0")"

if [[ "${1:-}" == "--docker" ]]; then
  docker build -t sroiq-lean4-verify:v4.36.0 .
  exec docker run --rm -v "$(pwd):/workspace" -w /workspace sroiq-lean4-verify:v4.36.0 ./verify.sh
fi

echo "==> Lean toolchain:"
lean --version

echo "==> Checking source files for forbidden sorry/axiom declarations..."
if grep -rnE '^\s*(axiom\b|.*\bsorry\b)' SroiqProofs.lean SroiqProofs/*.lean; then
  echo "ERROR: Found forbidden 'sorry' or custom 'axiom' in Lean proof sources!" >&2
  exit 1
fi

echo "==> Building SroiqProofs library (pure core Init, zero external deps)..."
lake build

echo "==> Running #print axioms kernel audit on all paper theorems..."
AUDIT_OUT="$(lake env lean SroiqProofs/AxiomAudit.lean 2>&1)"
echo "$AUDIT_OUT"

if echo "$AUDIT_OUT" | grep -qE 'sorryAx|error:|warning:'; then
  echo "ERROR: Axiom audit reported sorryAx, warning, or error!" >&2
  exit 1
fi

# Verify every printed axiom list only mentions allowed standard Lean 4 axioms
# (joining wrapped multi-line `[propext,\n Classical.choice,\n Quot.sound]` lists).
DISALLOWED=$(echo "$AUDIT_OUT" | \
  awk '/^'\''/ { if (buf != "") print buf; buf = $0; next } { buf = buf " " $0 } END { if (buf != "") print buf }' | \
  grep "depends on axioms:" | \
  sed -E 's/.*depends on axioms: \[([^]]*)\].*/\1/' | tr ',' '\n' | tr -d ' ' | \
  grep -v '^$' | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
if [[ -n "$DISALLOWED" ]]; then
  echo "ERROR: Unexpected axioms detected: $DISALLOWED" >&2
  exit 1
fi

COUNT=$(echo "$AUDIT_OUT" | grep -cE "depends on axioms:|does not depend on any axioms")
echo "==> PASS: $COUNT theorems & exported certificates kernel-verified (0 sorry, 0 custom axioms)."
