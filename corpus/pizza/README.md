# Pizza fixture

Manchester-style Pizza ontology, transcribed by hand (datatype
properties omitted). Exercises the SROIQ tableau on a real-shape
ontology with `∀hasTopping.(A ⊔ B)` definitions, multi-arg
`EquivalentClasses` with intersection + multiple existentials,
disjoint topping families, and a role hierarchy.

The committed `expected.txt` matches the SROIQ reasoner's output
on the full ontology. After the CDBJ accumulator fix landed, the
prior `VegetarianPizza ⊑ CheesyPizza` over-derivation is gone; the
fixture now reports `VegetarianPizza ⊑ Pizza` (its only direct
named supertype) in agreement with HermiT.

## Regenerating

```bash
cd sroiq
./corpus/scripts/download-hermit.sh
./corpus/scripts/regen-expected.sh pizza
```
