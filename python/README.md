# `sroiq` — Python Bindings for the SROIQ OWL 2 DL Reasoner

Pure **Apache-2.0**, byte-deterministic, full OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) reasoning in Python — powered by native Rust (PyO3 ABI3 wheels, GIL released during reasoning, zero JVM, zero LGPL dependencies).

## Install

```bash
pip install sroiq
```

## Quick Start

```python
import sroiq

# Stream-load .ofn, .owx (OWL/XML), .owl/.rdf (RDF/XML), or .ttl (Turtle)
reasoner = sroiq.Reasoner.from_file("ontology.ofn")
assert reasoner.is_consistent()

# Classify & query taxonomy
hierarchy = reasoner.classify()
print(f"{len(hierarchy.classes)} classes, {len(hierarchy.unsatisfiable)} unsatisfiable")
print(hierarchy.is_subclass("http://ex/Dog", "http://ex/Animal"))

# Realize individuals & run SPARQL 1.1 under full OWL 2 DL entailment
print(reasoner.instances("http://ex/Animal"))
rows = reasoner.query("PREFIX : <http://ex/> SELECT ?x WHERE { ?x a :Animal }")

# Export zero-sorry Lean 4 proof certificates
lean_proof = reasoner.export_lean4_subsumption(
    "http://ex/Dog", "http://ex/Animal", theorem_name="dog_is_animal"
)
print(lean_proof)
```

## Building from Source

```bash
cd python
pip install maturin pytest
maturin develop --release
pytest
```
