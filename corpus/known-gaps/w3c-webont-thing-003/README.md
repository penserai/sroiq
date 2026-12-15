Approved W3C `WebOnt-Thing-003`, unchanged RDF/XML: `owl:Thing` is equivalent
to `owl:Nothing`, so the required result is INCONSISTENT.

The RDF mapping now preserves both built-in operands. A remaining P0 kernel
bug returns Consistent when no ABox individuals seed a domain element. The
original case stays in the official 350-obligation audit and is explicitly
represented by the ignored `unseeded_w3c_thing_003_requires_a_nonempty_domain`
regression. It is outside the older automatically required local corpus;
this placement does not turn its official result into a pass.

An explicitly seeded anonymous Top witness verifies the corrected RDF
mapping independently. The witness is only a synthetic control; it is not
added to this original premise. The currently installed HermiT version also
throws an NPE on the original; the W3C expectation and empty-class semantics
remain the ground truth. See `source.json` for original identity and hashes.
