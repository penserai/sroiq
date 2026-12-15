#!/bin/sh
# Fetch Openllet (the maintained Pellet 2.x fork) + its transitive dep
# tree to `.openllet/`, relative to the corpus root, then compile
# `OpenlletDriver.java` against it. Mirrors `download-hermit.sh`;
# requires Gradle (no two-jar fallback — Openllet's dep tree is wide).
#
# Override the version via OPENLLET_VERSION.

set -eu

script_dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
. "$script_dir/resolve-java.sh"

OPENLLET_VERSION="${OPENLLET_VERSION:-2.6.5}"
OWLAPI_VERSION="${OWLAPI_VERSION:-5.1.20}"

corpus_dir="$(cd "$script_dir/.." && pwd)"
openllet_dir="$corpus_dir/.openllet"
gradle_proj="$corpus_dir/scripts/openllet-deps"

if ! command -v gradle >/dev/null 2>&1; then
    echo "error: 'gradle' is required (Openllet's transitive dep tree is wide)." >&2
    exit 1
fi

mkdir -p "$openllet_dir"

echo "Resolving Openllet transitive deps via Gradle..."
(
    cd "$gradle_proj"
    gradle \
        --quiet \
        --no-daemon \
        -PopenlletVersion="$OPENLLET_VERSION" \
        -PowlapiVersion="$OWLAPI_VERSION" \
        copyOpenlletDeps
)

echo "Compiling OpenlletDriver..."
cp_glob="$(printf '%s:' "$openllet_dir"/*.jar)"
"$JAVAC_BIN" -cp "$cp_glob" "$corpus_dir/scripts/OpenlletDriver.java" -d "$openllet_dir"

echo
echo "Openllet jars + driver in: $openllet_dir"
echo "Run: \"$JAVA_BIN\" -cp \"$openllet_dir/*:$openllet_dir\" OpenlletDriver <ontology>"
