# Adjudicated reasoning reference counterexamples

These cases remain mandatory SROIQ conformance tests. They are **not** part
of the unanimous HermiT/Openllet agreement total. Selecting them with
`reasoner-agreement --check --fixture reference-diagnostics/<name>` preserves
the normal strict comparison rules: a timeout, missing reference, or disagreement
fails verification. There is no comparison-result whitelist.

The expected consistency of every case is **inconsistent**, established by
the direct semantic arguments below. Expected files come from the stated
external generator, never from SROIQ. CI regenerates them using
`scripts/regen-reference-diagnostics.sh`, rejects changed expectations, and
runs the conformance tests. Those tests also pin inconsistency independently
of the generated files.

Versions: HermiT **1.4.5.519**, Openllet **2.6.5**, OWLAPI **5.1.20**,
JDK **17**. These observations apply to those versions and exact inputs.
The [recorded strict report](../../../docs/design/sroiq-reasoner/reference-diagnostics-2026-09.md)
shows individual engine verdicts and a failing overall verification result.

| Fixture | HermiT | Openllet | Expectation generator |
| --- | --- | --- | --- |
| `integer-symbolic-cardinality` | Inconsistent | Timeout | HermiT |
| `integer-symbolic-cardinality-large` | Inconsistent | Timeout | HermiT |
| `integer-complement-exhaustion` | Inconsistent | Consistent | HermiT |
| `integer-singleton-exhaustion` | Consistent | Inconsistent | Openllet |
| `language-integer-qualified-clash` | Consistent | Inconsistent | Openllet |
| `bottom-data-alias` | Inconsistent | Consistent | HermiT |
| `complex-key-intersection` | Consistent | Consistent | HermiT on proved equivalent companion |
| `complex-key-existential` | Consistent | Consistent | HermiT on proved equivalent companion |

## Cardinality arguments

The first two cases require at least 301 distinct property values from
`[0,N]` minus `[300,N]`, where `N` is 1000 or `10^50`. In both cases the
range is exactly the 300 integers `{0,...,299}`. No interpretation can supply
301 distinct members. Symbolic counting and HermiT establish inconsistency.

Openllet did not finish the bounded case within the 60-second default
deadline. The original large case was manually terminated after more than
two minutes; a JVM stack sample showed datatype value iteration. The
reproduction report uses an explicit 10-second deadline for each case.
These are timeout observations, not incorrect completed verdicts or general
performance comparisons. The original large input is preserved intact.

## Singleton arguments and reference disagreements

Let `N = 10^50`. The range `[0,N]` minus `[0,N-1]` is exactly `{N}`.
`integer-complement-exhaustion` requires a property value in that range and
also forbids the value `N.0` typed as `xsd:decimal`. Integer `N` and decimal
`N.0` denote the same value, so the existential cannot be satisfied. SROIQ
and HermiT report inconsistency; Openllet reports consistency. Reducing `N`
to 1000 preserves the Openllet disagreement.

`integer-singleton-exhaustion` writes the same singleton directly as
`DataOneOf("N"^^xsd:integer)`, with the same negative decimal assertion.
The value-set argument is unchanged. SROIQ and Openllet report inconsistency;
HermiT reports consistency. Additional reduced probes found that HermiT
rejects the case when the negative assertion also uses `xsd:integer`, but
accepts the cross-type alias. Openllet rejects both explicit singleton forms.

These arguments adjudicate the expected semantics; they do not turn conflicting
reference outputs into agreement. Both disagreements remain visible and
reproducible. Fixes or version changes in either external engine require
reviewing this record and the recorded comparison selection.

The [OWL direct semantics](https://www.w3.org/TR/owl2-direct-semantics/#Data_Ranges)
defines range intersection, complement, existential restrictions, cardinality,
and negative data assertions. The [OWL numeric datatype map](https://www.w3.org/TR/owl2-syntax/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers)
places integer values inside the decimal value space. No numerical rounding
or approximate equality is needed for these arguments.

## Reproduction

```sh
bash sroiq/corpus/scripts/regen-reference-diagnostics.sh
cargo test --locked --manifest-path sroiq/Cargo.toml -p sroiq-conformance --test symbolic_datatypes
cargo run --locked --release --manifest-path sroiq/Cargo.toml \
  -p sroiq-bench --bin reasoner-agreement -- --check \
  --require-reference hermit --require-reference openllet --openllet-timeout 10 \
  --fixture reference-diagnostics/integer-symbolic-cardinality \
  --fixture reference-diagnostics/integer-symbolic-cardinality-large \
  --fixture reference-diagnostics/integer-complement-exhaustion \
  --fixture reference-diagnostics/integer-singleton-exhaustion \
  --output reference-diagnostics.md
```

The last command currently exits **1**, as required by strict verification.
The mandatory agreement selection is a separate run and does not
include these diagnosed limitations in its passing count.

## Qualified union cardinality

`language-integer-qualified-clash` requires at least two distinct integers on
one property and at most one value in the union of all integers and a language
singleton. Every required integer belongs to that union. Its cardinality is
therefore at least two, contradicting the upper bound one. No interpretation
satisfies both restrictions, irrespective of the singleton's value.

Pinned HermiT reports Consistent; Openllet and SROIQ report Inconsistent. The
expected file is generated by Openllet and independently pinned by the conformance
test's subset/cardinality argument. The
[new strict diagnostic report](../../../docs/design/sroiq-reasoner/LANGUAGE_INTEGER_REFERENCE_DIAGNOSTIC_2026-09.md)
retains the disagreement and failed verification. Reproduce it with the same
strict command above, selecting only
`--fixture reference-diagnostics/language-integer-qualified-clash`.
The mandatory agreement selection excludes this diagnosed disagreement.


## Empty data property and arbitrary key classes

`bottom-data-alias` declares `p ⊑ q ≡ owl:bottomDataProperty` and requires
an integer `p` value. Every `p` edge must belong to the empty relation; the
existential is impossible. HermiT reports Inconsistent and Openllet Consistent.

The two original `complex-key-*` diagnostic inputs give named individuals
`a` and `b` the same integer key value `0` and assert that they differ. In
`complex-key-intersection`, both individuals explicitly belong to `A` and `B`,
so both belong to the key's class `A ∩ B`. In `complex-key-existential`, both
have an `r` edge to a named `A` individual, so both belong to `∃r.A`.
[OWL 2 key semantics](https://www.w3.org/TR/owl2-direct-semantics/#Keys)
therefore implies `a = b`, contradicting their explicit inequality.

Both pinned references report Consistent on these exact originals. OWLAPI
inspection confirmed that the key, class/property assertions and inequality
were loaded; no input axiom was filtered out by the drivers. These cases
illustrate why unanimous reference answers alone cannot define the oracle.

Each `complex-key-*-named-equivalent` companion replaces the complex key class
with a fresh named `KeyClass`, defines `KeyClass ≡ CE`, and explicitly asserts
`KeyClass(a)` and `KeyClass(b)`. Those assertions are already entailed by the
original facts as shown above. Every original model extends to a companion
model by interpreting KeyClass as CE; every companion model restricted to the
original vocabulary satisfies the original ontology. The transformation thus
preserves satisfiability. Both references refute the companions; HermiT's
companion outputs generate the diagnostic expectations. The intermediate
companions without explicit membership assertions were refuted by HermiT but
accepted by Openllet. This observation is separate from the exact preserved
original counterexamples.

Each new diagnostic stores `hermit-observed.txt` and `openllet-observed.txt`
with the exact canonical stdout from the original input. The generator
refreshes those records separately from `expected.txt`. Original ontologies
remain unchanged, and strict comparison on them still fails. The five
compatible built-in/key fixtures are counted only in the unanimous selection;
these three diagnostics are counted separately. Versions remain those listed
above. See [semantic capability changes](../../../docs/design/sroiq-reasoner/SEMANTIC_CAPABILITIES_2026-09.md)
for implementation scope and verification.
