# Independently Authored OWL 2 DL Semantic Fixtures

This directory contains domain-modeled OWL 2 DL ontologies authored to exercise
cross-feature interactions across RBox chains, inverse/functional/inverse-functional
roles, closed nominal enumerations, qualified cardinality pigeonhole bounds,
`ObjectHasSelf`, datatype facet restrictions, and disjunction/disjointness
elimination:

1. `clinical-triage-sroiq/` — Consistent SROIQ ontology combining inverse +
   functional object/data properties (`prescribedFor` / `hasOrders`),
   `ObjectPropertyChain`, `ObjectHasSelf` equivalence/subsumption, individual
   merging across `ord_alpha` and `ord_alpha_alias`, and disjunctive protocol
   routing resolved by disjointness.
2. `grid-topology-nominals/` — Consistent SROIQ ontology combining a 2-member
   closed `ObjectOneOf` zone, symmetric + irreflexive adjacency, universal
   propagation, and qualified minimum/maximum cardinality (where 2 neighbors is
   satisfiable and 3 neighbors is unsatisfiable by pigeonhole).
3. `supply-custody-datatypes/` — Consistent OWL 2 DL ontology combining
   `FunctionalDataProperty`, integer `DatatypeRestriction` subranges,
   `rdf:langString` minimum cardinality, and `NegativeDataPropertyAssertion`.
4. `inconsistent-key-disjoint-sroiq/` — Inconsistent SROIQ ontology where
   inverse role propagation (`managesAccount` -> `heldBy`) plus
   `InverseFunctionalObjectProperty(:heldBy)` merges two accounts across
   disjoint classes (`PersonalAccount` vs `InstitutionalAccount`).
5. `metrology-noninteger-bridges/` — Consistent OWL 2 DL calibration ontology
   verified across all four engines (`sroiq`, `HermiT`, `Openllet`, `Konclude`)
   exercising `xsd:decimal`, `owl:rational`, `xsd:NCName`/`xsd:token`/`rdf:PlainLiteral`,
   `rdf:langString`/`rdf:PlainLiteral`, and zoned `xsd:dateTimeStamp` ->
   `xsd:dateTime` range-inclusion bridges alongside a disjoint afternoon-window
   non-entailment control (`AfternoonOnly20260919Utc`).
6. `metrology-facets-and-tz-partial-order/` — HermiT-adjudicated OWL 2 DL
   ontology exercising `xsd:length`/`xsd:minLength`/`xsd:maxLength`/`xsd:pattern`,
   `rdf:PlainLiteral` `rdf:langRange` (`en-US ⊆ en`), and the XSD 1.1 `±14:00`
   timezone-absent partial-order non-entailment control (`LocalMidnight20260919`),
   where `sroiq` and `HermiT` agree 100% (Openllet throws
   `UnsupportedOperationException: TODO : support length facets` and Konclude
   omits string length/`langRange` facets and imputes UTC to timezone-absent
   `xsd:dateTime`).

Every fixture's `expected.txt` is cross-checked against HermiT, Openllet, and
Konclude via `reasoner-agreement --check` and pinned in
`crates/sroiq-conformance/tests/independent_owl2_semantics.rs`.
