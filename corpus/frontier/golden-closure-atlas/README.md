# Golden Closure Atlas

The Golden Closure Atlas is one consistent OWL 2 DL ontology plus a pinned set
of single-axiom challenges. It is synthetic so every interaction has a short
semantic proof, but its vocabulary is readable: agents observe signals,
signals support hypotheses, instruments carry exact data, and recursive cells
exercise blocking.

The base crosses all four semantic layers in one graph:

- Boolean class expressions, disjoint unions, cyclic GCIs and unsatisfiable
  named classes;
- subproperties, equivalent and inverse roles, two property chains,
  transitivity, symmetry, reflexivity, asymmetry, irreflexivity, domains,
  ranges and negative assertions;
- nominals, self restrictions, value restrictions, qualified cardinalities,
  object functionality, mixed keys, same/different individuals and recursive
  existential witnesses;
- data-property hierarchy/equivalence/disjointness, numeric aliases and distinct binary values, derived XSD strings, pattern capacity, finite integer capacity, and
  explicit research cases for language, temporal, real and IEEE semantics.

The current manifest has 68 scenarios: 65 required and three research-frontier
cases, with 24 closure denials and 17 satisfiable controls. Temporal interval
coverage includes offset identity capacity, strict mixed-timezone boundaries,
Boolean point exclusions, dense fractional witnesses, and qualified maxima.

## Why every task is a consistency task

For a consequence `K`, the challenge adds its denial to the base ontology. If
the base entails `K`, the augmented ontology is inconsistent. A negative
property assertion denies a role edge, a complement assertion denies a class
membership, and `DifferentIndividuals` denies equality. Capacity and built-in
property challenges add a direct constraint whose impossibility has an
independent finite-set proof.

This reduction gives tableau reasoners, taxonomy-oriented tools and engines
with limited query APIs the same task. It also avoids reference voting: the
expected Boolean verdict is part of the manifest and justified in
[ORACLE.md](ORACLE.md). Seventeen satisfiable controls expose over-reporting of inconsistency. Each
engine must confirm the unmodified base is consistent before its refuted
closure denials count as discoveries. The manifest requires exactly one
required consistent base scenario.

The manifest distinguishes five kinds of case:

- `closure`: the overlay denies a consequence that is absent from the base;
- `constraint`: a feature interaction directly makes the overlay impossible;
- `control`: an intentionally unentailed statement remains satisfiable;
- `frontier`: a proved expectation outside the required supported envelope;
- `base`: the unmodified ontology.

The `required` tier describes this project's capability target, not the
minimum implementation limits permitted by OWL/XSD. For example, the temporal
precision probe exceeds XSD's millisecond minimum. Engines may explicitly
report unsupported capacity; the harness separates that outcome from a Boolean
answer that silently identifies distinct values.

Calling a passed `closure` an invented closure has a precise meaning here: the
engine derived a consequence that was not asserted. It does not mean that the
engine may invent arbitrary predicates or facts. Fresh concepts can be useful
only as conservative names for proved expressions.

## Reproduce

From `sroiq/`:

```sh
cargo run --locked --release -p sroiq-bench --bin frontier-atlas -- \
  --check --artifacts /tmp/golden-atlas \
  --output /tmp/golden-atlas/report.md \
  --json-output /tmp/golden-atlas/report.json
```

Installed references can be selected without weakening missing-engine
handling:

```sh
cargo run --locked --release -p sroiq-bench --bin frontier-atlas -- \
  --check --engines sroiq,hermit,openllet,konclude \
  --reference-corpus /path/to/corpus-with-reference-assets \
  --timeout 30 --artifacts /tmp/golden-atlas-all \
  --output /tmp/golden-atlas-all/report.md \
  --json-output /tmp/golden-atlas-all/report.json
```

Each worker is a new process group. The deadline kills descendant JVMs and
native subprocesses. The report preserves expected and actual verdicts, wall
time, peak worker RSS, input hashes, executable identity and raw diagnostics.
Required cases fail on unknown, timeout, unavailable, error or wrong verdict.
Without `--check`, the command writes the report without enforcing its gate
through the exit status. Frontier incompleteness is visible and becomes a gate with
`--require-frontier`; a wrong frontier verdict always fails.

The consistency verdict is the shared task, but adapter wall times also
include process startup and, for the Java drivers, classification and
realization. The recorded macOS Konclude build runs through x86-64/Rosetta;
SROIQ and the JDK use ARM64. These timings are diagnostic and do not establish
relative production reasoning speed.

The full-DL Atlas is not an in-memory Datalog / OWL 2 RL throughput benchmark. High-volume RL throughput comparison needs
an RDF/Horn projection plus materialization, query, update and persistence
tasks. Treating an OWL DL consistency command as an RDF database comparison
would reward task mismatch rather than reasoning quality.
