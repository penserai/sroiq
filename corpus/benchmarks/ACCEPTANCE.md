# Current workload acceptance

`benchmark` now checks the result of each timed process. Its protocol is
consistency, closed named-class taxonomy, and named individual types. It uses
the existing canonical extractors and reference drivers. Unknown, invalid
output, execution failure, deadline expiry, changing answers, missing inputs,
missing engines, and any selected-reference disagreement fail `--check`.
Results must agree with every selected external engine; the subject never
serves as an external reference. Types are closed through the named taxonomy
before comparison, so direct-type presentation does not change the verdict.

```sh
cargo +1.88 build --locked --release --manifest-path sroiq/Cargo.toml \
  -p sroiq-bench --bin benchmark
# With Java 17 on PATH and HermiT/Openllet installed by the existing scripts:
sroiq/target/release/benchmark --check --repeats 3 \
  --manifest sroiq/corpus/benchmarks/acceptance.tsv \
  --output /tmp/panel.md --json-output /tmp/panel.json
# Explicit real input; no fixed local installation path is assumed:
sroiq/target/release/benchmark --check --reasoners sroiq,hermit \
  --ontology galen=/path/to/galen.owl.xml --repeats 3 --timeout 60 \
  --output /tmp/galen.md --json-output /tmp/galen.json
```

The checked-in manifest is a **six-input regression panel**, including the
real Pizza ontology and tiny targeted ABoxes. It is not a diverse competitive
corpus. GALEN is available in Konclude's release test directory when installed;
provide its path explicitly. Neither a passing small panel nor a GALEN win
establishes general SROIQ competitiveness. Inputs must be self-contained;
flatten and pin import closures before using them as reproducible workloads.
The controller copies each input into the evidence directory, verifies its
SHA256 against the source and any manifest pin, and parses that snapshot
before starting any engine. Import declarations in either supported syntax
(OFN or OWL/XML) fail the entire workload before timing. ELK profile eligibility
is also checked here. These common preflight checks are outside the timed
protocol; each engine still parses its own input during every timed process.

Every sample starts a new process (and Java reference samples a new JVM).
The first run is reported separately because it can compile a stale Java
driver. Repeated runs may benefit from the OS page cache, but are **not warm
reasoner sessions**. Full result extraction is included for all engines.
Konclude is excluded from this protocol because its existing driver performs
classification only and assumes consistency; use of that legacy driver's
numbers cannot qualify this acceptance gate.

The JSON artifact records all selected workloads, input SHA256, actual
benchmark executable SHA256, reference JAR/class hashes, arguments, relevant
engine environment, host, raw samples, result/diagnostic paths and verdicts.
The input snapshot and executable hashes are checked before and after every
sample. Reference JARs and driver source must remain stable during each engine
cell; generated driver class identity is frozen after the first process and
checked for every repeated process. Identity changes or unreadable identity
assets fail qualification. Reference identity is recorded per cell, including
ELK's selected driver and its shared `.hermit` JAR directory. The original input
path remains provenance; all workers use the retained snapshot.
Hashing reads these files before timing and can warm OS caches even for the
first process; this protocol measures cold engine processes, not cold storage.
Git HEAD is explicitly labeled as HEAD at measurement time, not build
provenance. Preserve the release binary/build record alongside the report.
Optional `--max-wall-ms` and `--max-rss-mib` enforce subject budgets on every
sample, including the first. RSS uses OS `wait4` high-water accounting for the
worker and waited children; it is not simultaneous aggregate process-tree
memory, and a timed-out worker may lack final descendant accounting. Do not
compare this figure with a differently measured memory metric.

`--artifacts DIR` requires a new directory and preserves each run's canonical
facts and stderr. Without it, a unique temporary directory is created and
reported. JSON defaults to `report.json` there. Missing inputs remain in
coverage. Unverified or failed cells never have `qualified_performance=true`.
