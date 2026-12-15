# Original approved OWL 2 audit

This controller uses the original [W3C approved archive](https://www.w3.org/2009/11/owl-test/approved/all.rdf),
SHA256 `6236dab71c2264903131042808e79e4aa41afab528f7cf6e633d2e3926b89b04`.
It selects `Approved AND DIRECT AND DL`: **266 of 355 records, 350 semantic
obligations** (169 consistency, 97 inconsistency, 75 positive and 9 negative
entailment). Every declared semantic type is a separate obligation. It prefers
an original complete Functional Syntax serialization, then RDF/XML, then OWL/XML;
it does not claim to test every serialization. Alternate original documents and
metadata for excluded records remain in the extracted corpus.

From the repository root, with a new output directory for each run:

```sh
python3 sroiq/corpus/scripts/official-owl2/prepare.py --output /tmp/official-owl2-corpus
cargo +1.88 build --locked --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin official-owl2
OFFICIAL_OWL2_ARCHIVE=/tmp/official-owl2-corpus/approved-all.rdf \
  python3 -m unittest discover -s sroiq/corpus/scripts/official-owl2 -v
python3 sroiq/corpus/scripts/official-owl2/run.py \
  --corpus /tmp/official-owl2-corpus --exe sroiq/target/release/official-owl2 \
  --output /tmp/official-owl2-results --timeout 5 --workers 2
```

`prepare.py --archive FILE` uses a local pinned archive without network access.
`run.py --only 'EXACT OFFICIAL IDENTIFIER'` selects all obligations for that record
for reproduction and can never claim full-suite success. The worker is POSIX
process-isolated by the controller. A hard deadline kills its process group;
Unknown, unsupported inputs/conclusions, engine rejection, parse error, crash,
missing inputs, wrong answers and malformed outputs are failures, never passes.
Both before and after evaluation, the controller authenticates input bytes and
executable identity. Expectations are re-derived from the pinned official
archive, not accepted from mutable job metadata. Worker answers cannot overwrite
identities or timing fields. A full-suite pass requires all 350 obligations.

`report.json`, `results.jsonl` and `raw/` preserve coverage, answers and stderr.
The worker also emits parsed ontology diagnostics into each task directory; those
are diagnostic translations, not official inputs. Until anonymous-individual
serialization is repaired, those emitted diagnostics may lose blank identity;
reasoning uses the parsed original objects directly. Input hashes and original
documents are the authoritative reproduction artifacts.

The current entailment adapter handles supported ground logical axioms through
countermodel probes. Joined anonymous-individual conclusions are conservatively
unsupported. An exact offline IRI-to-import mapping is not yet implemented.
Consequently this audit does not establish full OWL 2 conformance. Mismatches
must be triaged between input translation, entailment reduction and the kernel.
Concurrent conformance timings are not performance benchmarks.

The source archive/test documents belong to W3C and their contributors. Preserve
original attribution and status when redistributing the extracted documents;
see [W3C test suite licensing](https://www.w3.org/copyright/test-suites-licenses/).
The extractor preserves original document literal bytes rather than editing test
cases. Locally generated reductions are separate regression examples.
