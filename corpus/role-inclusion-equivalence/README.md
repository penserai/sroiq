# Ordinary inclusion cycles imply equivalence

`original.rdf` is the exact premise of the approved W3C test
**WebOnt-equivalentProperty-003**, taken from
<https://www.w3.org/2009/11/owl-test/approved/all.rdf>.
The archive SHA256 is `6236dab71c2264903131042808e79e4aa41afab528f7cf6e633d2e3926b89b04`;
the exact premise SHA256 is `bf67f67dbdbbdf0f20bc41d10c6f4367842dc18aea1facf9a8c40e2ec2897a3a`.
`ontology.ofn` expresses the same two ordinary property inclusions and declarations.

The ontology is consistent and entails equality of the two property extensions:
each is a subset of the other. No chain or transitivity axiom appears. Treating
both inclusions as strict role-order constraints incorrectly rejects ordinary
role equivalence. The role-equivalence pass must quotient their strongly
connected component before checking strict constraints from complex chains.

Fresh HermiT 1.4.5.519 and Openllet 2.6.5 (OWLAPI 5.1.20, Java17) both report
consistent on the exact original; raw canonical outputs are preserved as
`hermit-original.txt` and `openllet-original.txt`. The standard `regen-expected.sh
role-inclusion-equivalence` command generates `expected.txt` from the OFN input.
The official manifest consistency/entailment cases remain separate obligations;
this fixture's canonical comparison does not claim to test property equivalence
as an output category.
