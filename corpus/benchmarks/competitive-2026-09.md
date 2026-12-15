# First correctness-coupled competitive measurements

Measured on 2026-09-08 in an otherwise idle build/benchmark window on macOS
arm64, with release SROIQ and OpenJDK 17.0.19, HermiT 1.4.5.519 and Openllet
2.6.5. The protocol is consistency, closed named taxonomy, and named individual
types for every engine. Each sample is a fresh process, including a fresh JVM
for Java engines. Input hashing can warm the OS cache; these are not cold-storage
or warm-session measurements. Driver setup/first process is recorded separately.
The table uses the lower median of the two later fresh processes.

| Workload | SROIQ | HermiT | Openllet | Three-engine acceptance |
|---|---:|---:|---:|---|
| Six-input pinned regression panel | 5.19–10.25 ms | 204.66–258.85 ms | 222.57–270.68 ms | Pass: every canonical result agrees |
| GALEN, default configuration | 1,811.64 ms | 2,981.55 ms | StackOverflowError | Fail; completed engines agree |
| GALEN, both Java engines explicitly `-Xss8m` | 1,882.63 ms | 3,045.57 ms | StackOverflowError | Fail; completed engines agree |
| Integer Hall deficit, before finite-domain adapter repair | IncompleteReasoning, 4,347.88 ms | Timeout, 15,002.34 ms | Timeout, 15,002.99 ms | Fail; no complete result |

The panel comprises Pizza, existentials-toy, negative-role-branch-retry,
identity-delta-chain, fixed-mixed-capacity and negative-role-branch-clash. Its
54 process results establish a small exact-agreement check. JVM startup dominates
the small cases, so their timing ratios are not algorithmic speedup evidence.
The larger workloads remain in coverage even though the gate fails. No GALEN
cell or failed capacity result qualifies for performance under the selected
three-engine acceptance policy. The second GALEN run is a disclosed configuration
diagnostic; it does not replace the default failure or establish an Openllet
comparison.

GALEN is the bundled `Tests/galen.owl.xml` from the Konclude
`Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10` release archive, obtainable
through [the existing downloader](../scripts/download-konclude.sh) from the
[Konclude release](https://github.com/konclude/Konclude/releases/tag/v0.7.0-1138).
The actual measured file is 1,224,101 bytes, contains 2,748 named classes,
3,237 `SubClassOf` axioms and 699 `EquivalentClasses` axioms. Its SHA256 is
`0208b43a9ea49a10c0d21a9a76b936fab77c926bc80effd555a1261ea15e982f`.
This identifies this GALEN variant, not every distribution called GALEN. SROIQ
and HermiT produced byte-identical canonical files in all six processes for
each configuration. Openllet failed in `EmptySRIQStrategy.getDescendants` even
with the confirmed 8 MiB Java stack setting.

The [capacity workload](workloads/integer-matching-capacity.ofn) requires 12
pairwise distinct integer values from an 11-value interval, plus two other
values from a disjoint interval. It is inconsistent by the pigeonhole
principle. A fast standalone integer solver does not by itself guarantee a
fast OWL pipeline: this run reached the old finite-enumeration path before the
joint solver and returned incomplete reasoning. It is retained as the baseline
before the finite-domain adapter repair. SROIQ's recorded peak RSS was 927.94
MiB. The Java timeout RSS values are worker-only accounting and must not be
interpreted as Java peak memory. In general, `wait4` accounting is not simultaneous
aggregate process-tree memory.

The four [original JSON reports and raw evidence](../../../docs/design/sroiq-reasoner/evidence/competitive-acceptance/)
are stored at `docs/design/sroiq-reasoner/evidence/competitive-acceptance/` in the
repository root. Reports are unchanged, retaining exact binary/JAR/class/input
hashes, arguments, environment, every sample, verdict and original temporary
paths. `raw-results.zip` retains every canonical output and stderr under its
experiment label; `raw-index.json` maps original paths to members and SHA256.
Input snapshots are omitted from the archive; input identities remain in the
reports and the small sources are checked in. The measured benchmark executable
SHA256 was `e10f773af8c6a876571d3eab8ff19b4d06ddd896eba11728484baa355f75cd49`.
HEAD recorded at measurement time is explicitly not source/build provenance;
the worktree contained the reviewed, uncommitted implementation.

To reproduce with a fresh release build and installed Java reference drivers,
run from the repository root (replace the GALEN path with the pinned variant):

```sh
export JAVA_HOME=/path/to/jdk17
export PATH="$JAVA_HOME/bin:$PATH"
sroiq/target/release/benchmark --check --reasoners sroiq,hermit,openllet \
  --manifest sroiq/corpus/benchmarks/acceptance.tsv --repeats 2 --timeout 60 \
  --output /tmp/panel.md --json-output /tmp/panel.json
sroiq/target/release/benchmark --check --reasoners sroiq,hermit,openllet \
  --ontology galen=/path/to/galen.owl.xml --repeats 2 --timeout 60 \
  --output /tmp/galen.md --json-output /tmp/galen.json
JAVA_TOOL_OPTIONS=-Xss8m sroiq/target/release/benchmark --check \
  --reasoners sroiq,hermit,openllet --ontology galen=/path/to/galen.owl.xml \
  --repeats 2 --timeout 60 --output /tmp/galen-stack8m.md \
  --json-output /tmp/galen-stack8m.json
sroiq/target/release/benchmark --check --reasoners sroiq,hermit,openllet \
  --ontology large-capacity=sroiq/corpus/benchmarks/workloads/integer-matching-capacity.ofn \
  --repeats 1 --timeout 15 --output /tmp/large-capacity.md \
  --json-output /tmp/large-capacity.json
```

The next performance acceptance step needs successful larger workload families,
long-lived session measurements, sustained update/query workloads, and an
appropriate in-memory Datalog / OWL 2 RL throughput comparison. These four runs establish a reproducible baseline
and expose a concrete adapter bottleneck; they do not establish commercial parity.
