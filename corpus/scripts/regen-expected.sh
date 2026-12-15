#!/bin/sh
# Regenerate expected.txt for every corpus entry using HermiT.
#
# Prerequisites:
#   - HermiT.jar + owlapi.jar in corpus/.hermit/ (run download-hermit.sh)
#   - JDK 11+ (SROIQ_JAVA_HOME/JAVA_HOME, Homebrew, or PATH)
#
# Usage:
#   $ corpus/scripts/regen-expected.sh
#   $ corpus/scripts/regen-expected.sh alc-toy   # regenerate one entry only
#
# After running, review the diff. Any change to expected.txt must be tied to
# either an intentional ontology edit or a documented HermiT version bump.

set -eu

corpus_dir="$(cd "$(dirname "$0")/.." && pwd)"
script_dir="$corpus_dir/scripts"
hermit_dir="$corpus_dir/.hermit"
. "$script_dir/resolve-java.sh"

hermit_jar="$hermit_dir/HermiT.jar"
owlapi_jar="$hermit_dir/owlapi.jar"
driver_class="$hermit_dir/HermitDriver.class"

if [ ! -f "$hermit_jar" ] || [ ! -f "$owlapi_jar" ]; then
    echo "HermiT not found. Run scripts/download-hermit.sh first." >&2
    exit 1
fi

# Build the driver if it's stale.
if [ ! -f "$driver_class" ] \
    || [ "$script_dir/HermitDriver.java" -nt "$driver_class" ]; then
    echo "Compiling HermitDriver..."
    "$JAVAC_BIN" -cp "$hermit_jar:$owlapi_jar:$hermit_dir/*" \
        -d "$hermit_dir" "$script_dir/HermitDriver.java"
fi

regen_one() {
    entry="$1"
    ofn="$corpus_dir/$entry/ontology.ofn"
    expected="$corpus_dir/$entry/expected.txt"
    if [ ! -f "$ofn" ]; then
        echo "skip $entry (no ontology.ofn)" >&2
        return
    fi
    echo "regen $entry"
    expected_tmp="$(mktemp "$expected.XXXXXX")"
    if "$JAVA_BIN" -cp "$hermit_jar:$owlapi_jar:$hermit_dir/*:$hermit_dir" \
        HermitDriver "$ofn" > "$expected_tmp"; then
        mv "$expected_tmp" "$expected"
    else
        rm -f "$expected_tmp"
        return 1
    fi
}

if [ $# -gt 0 ]; then
    for arg in "$@"; do
        regen_one "$arg"
    done
else
    for d in "$corpus_dir"/*/; do
        entry="$(basename "$d")"
        case "$entry" in
            scripts|.hermit) continue ;;
        esac
        regen_one "$entry"
    done
fi
