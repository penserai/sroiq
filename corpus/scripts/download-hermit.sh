#!/bin/sh
# Resolve the pinned HermiT/ELK graph and synchronize corpus/.hermit/.
# Version overrides require a matching update to hermit-deps/gradle.lockfile.
set -eu

script_dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
. "$script_dir/resolve-java.sh"

HERMIT_VERSION="${HERMIT_VERSION:-1.4.5.519}"
OWLAPI_VERSION="${OWLAPI_VERSION:-5.1.20}"

if ! command -v gradle >/dev/null 2>&1; then
    echo "error: Gradle is required to resolve the locked HermiT dependency graph." >&2
    exit 1
fi

corpus_dir="$(cd "$script_dir/.." && pwd)"
hermit_dir="$corpus_dir/.hermit"
mkdir -p "$hermit_dir"
(
    cd "$corpus_dir/scripts/hermit-deps"
    gradle --quiet --no-daemon \
        -PhermitVersion="$HERMIT_VERSION" \
        -PowlapiVersion="$OWLAPI_VERSION" \
        copyHermitDeps
)
echo "Locked HermiT/ELK jars synchronized in $hermit_dir"
