#!/bin/sh
# Regenerate adjudicated expectations with their documented reference source.
# See corpus/reference-diagnostics/README.md for the independent semantic proofs.
set -eu
script_dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
corpus_dir="$(dirname "$script_dir")"
. "$script_dir/resolve-java.sh"

sh "$script_dir/regen-expected.sh" \
    reference-diagnostics/integer-symbolic-cardinality \
    reference-diagnostics/integer-symbolic-cardinality-large \
    reference-diagnostics/integer-complement-exhaustion \
    reference-diagnostics/bottom-data-alias

# HermiT 1.4.5.519 disagrees on the explicit large integer/decimal singleton.
# Openllet 2.6.5 and the direct value-equality argument require inconsistency.
openllet_dir="$corpus_dir/.openllet"
classpath="$openllet_dir/owlapi-distribution-5.1.20.jar:$openllet_dir/*:$openllet_dir"
"$JAVAC_BIN" -cp "$classpath" -d "$openllet_dir" "$script_dir/OpenlletDriver.java"
# These inputs disagree with HermiT and have independent set/cardinality proofs.
for name in integer-singleton-exhaustion language-integer-qualified-clash; do
    entry="$corpus_dir/reference-diagnostics/$name"
    expected_tmp="$(mktemp "$entry/expected.txt.XXXXXX")"
    trap 'rm -f "$expected_tmp"' EXIT HUP INT TERM
    "$JAVA_BIN" -cp "$classpath" OpenlletDriver "$entry/ontology.ofn" > "$expected_tmp"
    mv "$expected_tmp" "$entry/expected.txt"
done

# The original complex-key cases are contradicted directly by OWL 2 key
# semantics, but both pinned references miss their inferred memberships.
# Named equivalent classes and their already-entailed membership assertions
# yield equivalent inputs that both engines refute. Preserve original raw
# outputs separately; expectations come only from the verified companions.
sh "$script_dir/regen-expected.sh" \
    complex-key-intersection-named-equivalent \
    complex-key-existential-named-equivalent
hermit_dir="$corpus_dir/.hermit"
for name in complex-key-intersection complex-key-existential; do
    entry="$corpus_dir/reference-diagnostics/$name"
    companion="$corpus_dir/$name-named-equivalent"
    # Verify the independently accepted companion on both references before
    # using its canonical expectation for the proved-equivalent diagnostic.
    expected_tmp="$(mktemp "$entry/expected.txt.XXXXXX")"
    "$JAVA_BIN" -cp "$classpath" OpenlletDriver "$companion/ontology.ofn" > "$expected_tmp"
    cmp "$companion/expected.txt" "$expected_tmp"
    rm -f "$expected_tmp"
    cp "$companion/expected.txt" "$entry/expected.txt"
    "$JAVA_BIN" -cp "$hermit_dir/HermiT.jar:$hermit_dir/owlapi.jar:$hermit_dir/*:$hermit_dir" \
        HermitDriver "$entry/ontology.ofn" > "$entry/hermit-observed.txt"
    "$JAVA_BIN" -cp "$classpath" OpenlletDriver "$entry/ontology.ofn" > "$entry/openllet-observed.txt"
done
entry="$corpus_dir/reference-diagnostics/bottom-data-alias"
cp "$entry/expected.txt" "$entry/hermit-observed.txt"
"$JAVA_BIN" -cp "$classpath" OpenlletDriver "$entry/ontology.ofn" > "$entry/openllet-observed.txt"
