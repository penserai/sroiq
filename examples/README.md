# SROIQ Examples

Self-contained, runnable examples demonstrating **SROIQ**'s full OWL 2 DL reasoning pipeline (consistency, classification, realization, SPARQL 1.1 entailment queries, minimal justifications, and zero-`sorry` Lean 4 proof export) across **Rust**, **Python**, and **JVM (JNI)**.

All three examples share the same sample ontology in [`ontologies/family.ofn`](./ontologies/family.ofn), which models an OWL 2 DL `PetOwner ≡ Person ⊓ ∃ownsPet.Animal` definition over a class hierarchy (`Dog ⊑ Mammal ⊑ Animal`, `DisjointClasses(Dog, Cat)`).

| Language | Directory | Installation | Run |
|---|---|---|---|
| **Rust** (`crates.io`) | [`rust/`](./rust/README.md) | `sroiq-io`, `sroiq-syntax`, `sroiq-tableau` `"0.1"` | `cd examples/rust && cargo run` |
| **Python** (`PyPI`) | [`python/`](./python/README.md) | `pip install sroiq` | `python examples/python/family_example.py` |
| **Java / JVM** (in-process JNI) | [`jvm/`](./jvm/README.md) | `sroiq-jni` (Rust cdylib + Java JAR) | See [`jvm/README.md`](./jvm/README.md) |
