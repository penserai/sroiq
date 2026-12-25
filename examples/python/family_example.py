"""End-to-end SROIQ OWL 2 DL example using the prebuilt `sroiq` PyPI package."""

from pathlib import Path
import sroiq

NS = "http://example.org/family#"
ONTOLOGY_PATH = Path(__file__).resolve().parent.parent / "ontologies" / "family.ofn"


def main() -> None:
    print(f"sroiq version: {sroiq.__version__}")

    # 1. Stream-load the ontology from disk
    reasoner = sroiq.Reasoner.from_file(str(ONTOLOGY_PATH))
    assert reasoner.is_consistent(), "expected ontology to be consistent"

    # 2. Classify named class hierarchy
    hierarchy = reasoner.classify()
    print("Direct subsumptions:")
    for sub, sup in hierarchy.direct_subsumptions:
        print(f"  {sub} ⊑ {sup}")
    assert hierarchy.is_subclass(f"{NS}Dog", f"{NS}Animal")

    # 3. Realize individuals (infers :alice a :PetOwner via existential restriction)
    owners = reasoner.instances(f"{NS}PetOwner")
    print(f"Inferred PetOwners: {owners}")
    assert f"{NS}alice" in owners

    # 4. SPARQL 1.1 entailment query
    rows = reasoner.query(
        "PREFIX : <http://example.org/family#> "
        "SELECT ?owner ?pet WHERE { ?owner a :PetOwner ; :ownsPet ?pet . ?pet a :Animal }"
    )
    print(f"SPARQL 1.1 matches ({len(rows)}): {rows}")
    assert len(rows) == 1 and rows[0]["owner"] == f"{NS}alice"

    # 5. Minimal justification
    justifications = reasoner.justify_subsumption(f"{NS}Dog", f"{NS}Animal")
    print("Minimal justification for Dog ⊑ Animal:")
    for axiom in justifications[0]:
        print(f"  {axiom}")

    # 6. Zero-sorry Lean 4 proof export
    proof = reasoner.export_lean4_subsumption(f"{NS}Dog", f"{NS}Animal", "dog_is_animal")
    assert proof is not None and "sorry" not in proof
    print(f"Exported Lean 4 proof ({len(proof)} bytes):\n{proof}")


if __name__ == "__main__":
    main()
