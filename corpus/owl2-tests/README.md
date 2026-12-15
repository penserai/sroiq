# OWL 2 Conformance Test Corpus

Each subdirectory holds one OWL 2-style conformance test:

- `premise.{ofn,owx,ttl,rdf,owl,xml}` — input ontology in any
  supported format. The runner picks the first matching extension
  in priority order: OFN > OWL/XML (`.owx`) > Turtle > RDF/XML.
- `type.txt` — one of `CONSISTENCY`, `INCONSISTENCY`,
  `POSITIVE_ENTAILMENT`, `NEGATIVE_ENTAILMENT`.
- `conclusion.{ofn,owx,ttl,…}` — required for entailment tests.

The harness lives in `sroiq-conformance::owl2`. Run via the
`run_owl2_test_suite_all_pass` test in that crate.

## Test types

| Type | Verdict |
|---|---|
| `CONSISTENCY` | premise must be consistent |
| `INCONSISTENCY` | premise must be inconsistent |
| `POSITIVE_ENTAILMENT` | premise entails conclusion (premise ∪ ¬conclusion is inconsistent) |
| `NEGATIVE_ENTAILMENT` | premise does NOT entail conclusion |

## Conclusion shape support

The runner negates conclusion axioms automatically. Supported
shapes:

- `ClassAssertion(C, a)` → `¬C(a)`.
- `ObjectPropertyAssertion(R, a, b)` →
  `NegativeObjectPropertyAssertion(R, a, b)`.
- `NegativeObjectPropertyAssertion(R, a, b)` →
  `ObjectPropertyAssertion(R, a, b)`.
- `DataPropertyAssertion(P, a, v)` →
  `NegativeDataPropertyAssertion(P, a, v)`.
- `SubClassOf(C, D)` → fresh probe `x` with `C(x)` and `¬D(x)`.
- `EquivalentClasses(C, D)` → probe with `C(x) ∧ ¬D(x)` (one
  direction; add a second EquivalentClasses axiom or split into
  pairwise SubClassOf for full bidirectional checks).
- `DisjointClasses(A, B)` → probe with both `A(x)` and `B(x)`.
- `ObjectPropertyDomain(R, C)` → probe with `R(x, _)` and `¬C(x)`.
- `ObjectPropertyRange(R, C)` → probe with `R(_, y)` and `¬C(y)`.
- `SameIndividual(a, b)` → `DifferentIndividuals(a, b)`.

Other shapes are rejected with `unsupported conclusion shape`.

## Coverage (2026-05-08)

178 fixtures spanning the major axiom-shape interactions:

- **Class axioms**: SubClassOf chains, EquivalentClasses cycles,
  DisjointClasses, DisjointUnion, equivalent-bottom (≡ ⊥).
- **Object-property characteristics**: Functional, InverseFunctional,
  Symmetric, Asymmetric, Transitive, Reflexive, Irreflexive — and
  every pairwise interaction (refl + asym, sym + asym, sym + functional,
  asym + transitive, irrefl + has-self, refl + ∀).
- **Object-property axioms**: SubObjectPropertyOf (direct + chain),
  EquivalentObjectProperties, DisjointObjectProperties,
  InverseObjectProperties (chained, with cardinality), property
  chains (length-2, with inverse, with disjointness).
- **Cardinality**: ObjectMin/Max/ExactCardinality, with ⊤/named
  target, role-hierarchy interaction, ≥k vs ≤k' direct conflict,
  ObjectExactCardinality(0) vs property assertion.
- **Nominals**: ObjectOneOf, ObjectHasValue, anonymous-individual
  self-equivalence, nominal merge, punning class+individual.
- **HasKey**: single key, multi-key, via inverse, via symmetric, on
  subclass, with DifferentIndividuals (clash), data-property keys.
- **Data axioms**: DataPropertyDomain, DataPropertyRange,
  EquivalentDataProperties, DisjointDataProperties (direct + via
  subprop), FunctionalDataProperty, SubDataPropertyOf.
- **Datatypes**: xsd:integer, xsd:decimal, xsd:string (length /
  pattern), xsd:dateTime (minInclusive), facets (totalDigits,
  fractionDigits, minExclusive), DataIntersectionOf / DataUnionOf /
  DataComplementOf / DataOneOf (mixed types), DatatypeDefinition
  (transitive resolution), DataMin/MaxCardinality.
- **NPA**: object NPA (direct + via property chain),
  NegativeDataPropertyAssertion (direct + via inverse role).
- **Cross-format**: OFN, RDF/XML, Turtle, OWL/XML loading; the
  cross-format determinism test verifies OFN ↔ OWL/XML round-trip
  classifies identically on alc-toy / existentials-toy / pizza-toy /
  pizza.
