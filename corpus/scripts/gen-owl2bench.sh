#!/bin/sh
# Generate an OWL2Bench OWL 2 DL dataset and convert to OFN.
#
# OWL2Bench is the modern (2020) SROIQ-with-ABox benchmark — successor
# to UOBM. Its precompiled JAR lives at https://github.com/kracr/owl2bench
# and emits a synthetic university-domain ABox at the requested scale.
#
# Usage:
#   ./gen-owl2bench.sh <universities> <profile> [outdir]
#   profile ∈ {EL, QL, RL, DL}
#
# 1 university ≈ 50K axioms; 200 universities ≈ 14M.
#
# Requirements:
#   - openjdk@17 (Java 25 chokes on cglib in Guice 4.x).
#   - The OwlToOfn helper compiled into corpus/.hermit/.
#   - --add-opens java.base/java.lang=ALL-UNNAMED for Guice/cglib reflection.
#
# Default output: /tmp/owl2bench/OWL2{PROFILE}-{N}.ofn

set -eu

# Resolve corpus_dir from the script location BEFORE any `cd`. This
# avoids the path-rebase bug that hit when the script was invoked from
# the repo root with `./sroiq/corpus/scripts/gen-owl2bench.sh ...`:
# the post-`cd $repo` `dirname "$0"/..` lookup couldn't find a matching
# path because `$0` is relative to the original cwd.
script_dir="$(cd "$(dirname "$0")" && pwd)"
corpus_dir="$(cd "$script_dir/.." && pwd)"
. "$script_dir/resolve-java.sh"

univ="${1:-1}"
profile="${2:-DL}"
outdir="${3:-/tmp/owl2bench}"

mkdir -p "$outdir"
repo="$outdir/owl2bench-src"
if [ ! -d "$repo" ]; then
    git clone --depth 1 https://github.com/kracr/owl2bench.git "$repo"
fi

cd "$repo"
"$JAVA_BIN" --add-opens java.base/java.lang=ALL-UNNAMED \
    -jar OWL2Bench.jar "$univ" "$profile" 1

# Output is RDF/XML; the OWL2Bench JAR places it in its working dir.
src_owl="$repo/OWL2${profile}-${univ}.owl"
dst_ofn="$outdir/OWL2${profile}-${univ}.ofn"

cp_glob="$(printf '%s:' "$corpus_dir"/.hermit/*.jar)"
"$JAVA_BIN" -cp "$corpus_dir/.hermit:$cp_glob" OwlToOfn "$src_owl" "$dst_ofn"

# OWL2Bench-1univ-DL contains exactly one ObjectHasValue axiom that
# our parser currently rejects; rewrite it inline as the equivalent
# ObjectSomeValuesFrom + ObjectOneOf wrap-around (which we support).
python3 - "$dst_ofn" <<'PY'
import re, sys
path = sys.argv[1]
with open(path) as f:
    text = f.read()
new = re.sub(r'ObjectHasValue\((\S+)\s+(\S+)\)',
             r'ObjectSomeValuesFrom(\1 ObjectOneOf(\2))', text)
with open(path, 'w') as f:
    f.write(new)
print(f'rewrote {text.count("ObjectHasValue") - new.count("ObjectHasValue")} ObjectHasValue axiom(s) in {path}')
PY

echo "wrote $dst_ofn"
