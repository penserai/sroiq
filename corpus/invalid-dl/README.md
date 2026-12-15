# Inputs outside OWL 2 DL

These four fixtures were previously counted as OWL 2 entailment/consistency
successes. Their role hierarchies violate the OWL 2 DL simple-role restrictions:
chain or transitive superproperties occur in inverse functionality, asymmetry,
or property disjointness. The conformance rejection test requires an explicit
`ReasonerError::NonSimpleRoles` for each. They are retained as negative input
tests and are excluded from valid-ontology accuracy totals.


Built-in data-property rejection is tested separately by
`sroiq-tableau/tests/builtin_data_properties.rs` and
`sroiq-conformance/tests/builtin_data_and_complex_keys.rs`.
OWL 2 Structural Specification §11.2 permits `owl:topDataProperty` only as the
superproperty of `SubDataPropertyOf`; all other logical positions return
`ReasonerError::InvalidArgument` with source axiom IDs. These rejection cases
are not included in valid-ontology agreement totals. Declarations are legal.
