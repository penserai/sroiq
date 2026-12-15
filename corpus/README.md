# SROIQ conformance corpus

Differential-testing fixtures: each entry is a small ontology paired with the
expected reasoner output, captured from HermiT (the reference implementation
of the hypertableau calculus that we follow).

The flow is:

```
corpus/<name>/ontology.ofn          ──HermiT──▶  corpus/<name>/expected.txt
sroiq-conformance::ontologies::name ──ours───▶  actual; compared to expected
```

The reference harness parses these `.ofn` files directly through `sroiq-io`.
Some older tests also use programmatic `build()` functions in
`sroiq-conformance/src/ontologies/<name>.rs`; keep those mirrors synchronized
when editing the corresponding fixtures. New fixtures can use OFN directly.

## Layout

```
corpus/
├── README.md                       (this file)
├── scripts/
│   ├── download-hermit.sh          fetch HermiT.jar to .hermit/
│   ├── regen-expected.sh           run HermitDriver across all entries
│   └── HermitDriver.java           OWLAPI-based reasoner harness
└── <entry-name>/
    ├── ontology.ofn                input — OWL functional syntax
    └── expected.txt                output — canonical reasoner facts

crates/sroiq-conformance/src/ontologies/
└── <entry_name>.rs                 mirror of ontology.ofn as Rust ctor
```

## Canonical fixture format

Plain text, four sections, each terminated by a blank line. Every list is
**sorted lexicographically by UTF-8 bytes** so diffs are stable across
runs and platforms.

```
[consistency]
consistent

[unsatisfiable]
http://example.org/#ClassA
http://example.org/#ClassB

[subsumptions]
http://example.org/#A http://example.org/#B
http://example.org/#B http://example.org/#C
http://example.org/#D http://example.org/#E

[realization]
http://example.org/#Person http://example.org/#alice
http://example.org/#Person http://example.org/#bob
```

Section meanings:

- `[consistency]` — `consistent` or `inconsistent`. Single line.
- `[unsatisfiable]` — class names whose extension is `⊥`. Excludes
  `owl:Nothing`. Empty if all classes are satisfiable.
- `[subsumptions]` — direct named-class subsumption pairs, expanded over
  equivalent members, plus both directions of named-class equivalence.
  Excludes reflexive pairs and trivial `owl:Thing` / `owl:Nothing` edges;
  unsatisfiable classes are represented in their own section.
- `[realization]` — *direct* class membership pairs `<class> <individual>`.

Names are full IRIs. Local fragments are never comparison keys. Class and
individual positions remain distinct in the typed sections, including when
OWL punning uses the same IRI for both. Java drivers use UTF-8 byte ordering
to match Rust even for supplementary Unicode characters. The
`identity-collisions` fixture exercises namespace collisions, equivalence,
punning, unsatisfiability, and Unicode full IRIs.

The five `finite-data-*` fixtures exercise exhaustive datatype choices,
numeric value aliases, functionality, disjointness, negative assertions, and
keys. See the [datatype milestone](../../docs/design/sroiq-reasoner/FINITE_DATATYPES_2026-09.md)
for their expected verdicts and the supported solver envelope.

The `integer-*` fixtures add arbitrary-size integer identity, symbolic
range subtraction and cardinality, unbounded witnesses, and integer/decimal
range intersections. See the [symbolic integer milestone](../../docs/design/sroiq-reasoner/SYMBOLIC_INTEGERS_2026-09.md)
for exact scope and expected verdicts.

The six `joint-integer-*` fixtures add joint unbounded value constraints:
functional siblings, disjoint minima, equality-component intersections, active
maximum-one restrictions, and negative numeric aliases. See the
[joint integer milestone](../../docs/design/sroiq-reasoner/JOINT_INTEGERS_2026-09.md)
for the solver boundary and independent model tests. The default strict
selection now contains 20 fixtures, requiring HermiT and Openllet on all 20;
ELK also participates on four eligible EL inputs.

Four [reference counterexamples](reference-diagnostics/README.md) preserve
diagnosed HermiT/Openllet disagreements and timeouts. They have separate,
documented expectation generators and remain mandatory conformance tests.
They are not counted as unanimous agreement; strict comparisons still fail
when those cases are selected.

## Adding an entry

1. Create `corpus/<name>/ontology.ofn`. Use the ontology IRI
   `http://sroiq-corpus/<name>` and short fragments for readability.
2. Run `scripts/regen-expected.sh <name>` to produce `expected.txt` from
   HermiT. Commit both the input and expectation.
3. Add a conformance test that parses the OFN and compares canonical facts.
4. For a mandatory external regression, add it to `reasoner-agreement` and
   the fresh fixture regeneration step in `sroiq-correctness.yml`.

## Regenerating fixtures

Prerequisites: a JDK and Gradle on `$PATH`; CI uses Java 17 and Gradle 9.5.1.
Running our reasoner against committed fixtures has no Java dependency.

```sh
$ cd sroiq/corpus
$ ./scripts/download-hermit.sh        # one-time
$ ./scripts/regen-expected.sh         # writes expected.txt across the corpus
```

Review the diff. Anything that changes in `expected.txt` must be either:

- an intentional ontology edit (you added/removed an axiom — diff makes
  sense), or
- a HermiT-version change (note the version bump in the commit message).

## CI invariants

- `expected.txt` files are committed. The dedicated SROIQ workflow regenerates
  the mandatory selection with locked HermiT dependencies and rejects drift.
- Ordinary conformance tests compare live SROIQ results with these fixtures.
- A fresh strict comparison requires HermiT and Openllet for every selected
  input; ELK also participates on eligible EL inputs. SROIQ never votes in
  reference agreement, and unresolved disagreements fail the gate.
- Full workspace/reference CI uses the private parser dependency credential.
  Core debug/release tests run independently without that credential.
