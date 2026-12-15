# Shared-Witness Lens

This small ontology tests whether a discovered expression preserves the identity
of an existential witness. It introduces the unnamed expression

`E = ∃obs.(Signal ⊓ ∃supports.Hyp)`.

Alpha and Beta instances have an observation which is both a Signal and connected
to a Hyp through supports. Their differently named intermediate classes X and Y
allow the miner to discover a common expression which does not occur in the
source. The role chain also entails `E ⊑ ∃investigates.Hyp`.

Split has the two required properties on possibly different observations. It
does **not** imply E. Adding `FunctionalObjectProperty(:obs)` makes those witnesses
coincide and turns both Split queries true. The base remains consistent.

`ontology.ofn` is the source. `workload.ofn` is a fixed, separate set of seven
queries, including two negative controls; its axioms must never be asserted into
the source. Every query context is distinct. The workload predates mining and
measures expression abbreviation, not the truth of every query or execution
speed. The source and workload hashes belong in generated discovery reports.

The expected truth values, support sets, and explicit finite countermodel are in
[ORACLE.md](ORACLE.md). Public integration tests also enumerate a tiny finite
witness theory independently of the reasoner's AST and search machinery.

This module supplements the Golden Closure Atlas. It does not alter the Atlas's
58 named-consequence oracle.
