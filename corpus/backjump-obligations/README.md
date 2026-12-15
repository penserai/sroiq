# Independent obligations across a backjump

This ontology is inconsistent. Every individual must satisfy A or B; `middle`
is explicitly in neither class. The assertions on `first` and `last` exercise
independent branches that can be skipped during conflict-directed backjumping.

Before pending-work checkpoints, a failed first alternative could consume and
then discard the middle individual's disjunctive obligation, producing the
incorrect `Consistent` verdict. The universal rule and both middle denials give
an immediate independent semantic proof of inconsistency.

`expected.txt` was generated fresh with HermiT 1.4.5.519 on 2026-09-08 and was
byte-identical to a fresh Openllet 2.6.5 result using the existing Java drivers.
Both returned inconsistent. Raw local generation evidence is
`/tmp/sroiq-backjump-{hermit,openllet}.{stdout,stderr}`. The permanent reference
selection reruns the engines; the temporary paths are not required by tests.
