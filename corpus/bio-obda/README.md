# Bio-OBDA Benchmark Corpus (Reactome / Fly-Anatomy Style)

Native OWL 2 Functional Syntax (`.ofn`) biomedical OBDA ontology (`bio_obda.ofn`), parameterized scale generator (`gen_bio_obda`), and conformance/analytical query test (`sroiq-conformance/tests/bio_obda.rs`).

Exercises:
- Transitive biological partonomies (`partOfPathway+`, `partOfAnatomy+`)
- Composed SROIQ property chains (`encodes ∘ participatesIn ∘ partOfPathway* ⊑ geneInPathway`, `encodes ∘ expressedIn ∘ partOfAnatomy* ⊑ geneExpressedInOrgan`)
- `EquivalentClasses` existential definitions (`DrugTarget ≡ Protein ⊓ ∃targetedBy.ApprovedDrug`) + `InverseObjectProperties(targets, targetedBy)` + `SubObjectPropertyOf(inhibits, regulates)`
- Analytical SPARQL-OWL `GROUP BY` + `COUNT` + `AVG(expressionLevel)` + `FILTER(bindingAffinityNm < 50.0)`.

## Verified Results (Apple Silicon, release build)
- **`realize_agreement` vs. Konclude v0.7.0**: **`PASS pairs=560 sroiq=0.05s konclude=0.13s`** (**2.60× faster than Konclude**, 100% exact parity).
- **`sroiq-conformance --test bio_obda`**: **1/1 PASS (0.11s)**.
