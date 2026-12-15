This is the unchanged RDF/XML premise of approved W3C `WebOnt-Nothing-001`.
The anonymous individual belongs to `owl:Nothing`, so the ontology is
inconsistent. `source.json` records its original test IRI, expected result,
source archive, and SHA256 values.

The previous RDF loader discarded its blank-node class assertion and returned
an empty, consistent ontology. HermiT independently confirms inconsistency for
the original meaning, including the minimized one-triple form `[] a owl:Nothing`.
