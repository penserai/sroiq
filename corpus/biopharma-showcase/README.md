# BioPharma Cold-Chain & Fleet Telemetry `SROIQ(D)` Showcase

Native OWL 2 Functional-Style Syntax (`.ofn`) ontologies combining every
`SROIQ(D)` reasoning feature with large ABoxes and SPARQL-OWL 2 DL queries:

- `biopharma_showcase.ofn` — 60 batches (**239 named individuals**, 742 axioms) for full realization + SPARQL-OWL 2 DL end-to-end verification.
- `biopharma_large_abox.ofn` — 600 batches (**2,237 named individuals**, 6,646 axioms) for large-ABox consistency, classification, and instance-probe benchmarking.

## Features Exercised

- **S**: `TransitiveObjectProperty(:locatedIn)`, pairwise `DisjointClasses`, disjunction + disjointness elimination (`:ContaminatedBatch ⊑ :EmergencyDispatch`).
- **R**: 2-stage role chains (`:carriedBy ∘ :dockedAt ⊑ :batchAtDepot`, `:batchAtDepot ∘ :locatedIn ⊑ :batchInRegion`), symmetric & irreflexive `:adjacentBay`, `ObjectHasSelf(:selfMonitors)` (`:SelfMonitoredUnit ⊑ :AuditedUnit`).
- **O**: closed `ObjectOneOf(:hub_alpha :hub_beta :hub_gamma)` with `DifferentIndividuals`.
- **I**: `InverseObjectProperties(:assignedHub :managesBatch)` + `FunctionalObjectProperty(:assignedHub)` merging `:hub_alias_*` into `:hub_alpha`.
- **Q**: qualified `ObjectMinCardinality` (`:RedundantFacility`, `:DualSensorBatch`) and pigeonhole-unsatisfiable `:QuadBackupHub`.
- **(D)**: functional `xsd:integer` `:celsiusTemp` with facet-restricted ranges (`:FrozenBatch <= -15`, `:ExcursionBatch >= 8`, unsatisfiable `:ImpossibleBatch`), `NegativeDataPropertyAssertion`, and bilingual `rdf:PlainLiteral` notes with `DataMinCardinality(2)` (`:MultilingualBatch`).

## Regenerating at Arbitrary Scale

```bash
cargo +1.88.0 run --manifest-path sroiq/Cargo.toml --release -p sroiq-bench \
  --bin gen_sroiq_showcase -- --batches 1000 > biopharma_1000.ofn
```
