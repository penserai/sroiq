import tempfile
from pathlib import Path
import sroiq

SAMPLE_OFN = """Prefix(:=<http://ex/>)
Ontology(<http://ex/ont>
  Declaration(Class(:Animal))
  Declaration(Class(:Mammal))
  Declaration(Class(:Dog))
  Declaration(NamedIndividual(:fido))
  SubClassOf(:Dog :Mammal)
  SubClassOf(:Mammal :Animal)
  ClassAssertion(:Dog :fido)
)
"""

SAMPLE_DISJUNCTION_OFN = """Prefix(:=<http://ex/>)
Ontology(<http://ex/disj>
  Declaration(Class(:InICU))
  Declaration(Class(:InSurgery))
  Declaration(Class(:Hospitalized))
  Declaration(Class(:Critical))
  Declaration(NamedIndividual(:alice))
  SubClassOf(:InICU :Hospitalized)
  SubClassOf(:InSurgery :Hospitalized)
  SubClassOf(:Critical ObjectUnionOf(:InICU :InSurgery))
  ClassAssertion(:Critical :alice)
)
"""


def test_classify_realize_sparql_and_lean4_from_ofn():
    r = sroiq.Reasoner.from_ofn(SAMPLE_OFN)
    assert r.is_consistent() is True
    assert r.consistency() == "consistent"

    h = r.classify()
    assert h.consistent is True
    assert h.is_subclass("http://ex/Dog", "http://ex/Animal") is True
    assert h.is_subclass("http://ex/Animal", "http://ex/Dog") is False
    assert "http://ex/Animal" in h.superclasses("http://ex/Dog")
    assert "http://ex/Dog" in h.subclasses("http://ex/Animal")

    real = r.realize()
    assert real.consistent is True
    assert "http://ex/Dog" in real.types("http://ex/fido")
    assert "http://ex/fido" in r.instances("http://ex/Animal")

    rows = r.query("PREFIX : <http://ex/> SELECT ?x WHERE { ?x a :Animal }")
    assert rows == [{"x": "http://ex/fido"}]

    cert = r.export_lean4_subsumption("http://ex/Dog", "http://ex/Animal", "dog_animal")
    assert cert is not None
    assert "theorem dog_animal" in cert
    assert "sorry" not in cert


def test_disjunctive_kernel_lean4_and_file_helpers():
    with tempfile.NamedTemporaryFile("w", suffix=".ofn", delete=False) as f:
        f.write(SAMPLE_DISJUNCTION_OFN)
        path = Path(f.name)
    try:
        h = sroiq.classify(str(path))
        assert h.is_subclass("http://ex/Critical", "http://ex/Hospitalized") is True
        assert sroiq.is_consistent(str(path)) is True
        cert = sroiq.export_lean4_subsumption(
            str(path), "http://ex/Critical", "http://ex/Hospitalized", "crit_hosp"
        )
        assert cert is not None
        assert "crit_hosp" in cert
        assert "sorry" not in cert
    finally:
        path.unlink(missing_ok=True)
