# Independent oracle

Number source axioms from zero in file order. Declarations are deliberately
omitted so the source IDs agree with this table.

| Workload index | Query | Base entails | Required source IDs |
| --- | --- | --- | --- |
| 0 | Alpha ⊑ E | yes | 0, 2, 4 |
| 1 | Beta ⊑ E | yes | 1, 3, 5 |
| 2 | E(alpha) | yes | 0, 2, 4, 9 |
| 3 | E(beta) | yes | 1, 3, 5, 10 |
| 4 | Split ⊑ E | no | — |
| 5 | E(split) | no | — |
| 6 | E ⊑ ∃investigates.Hyp | yes | 6 |

For each positive row, the listed source support is sufficient and every listed
axiom is necessary. The counterexample query used to prove a row is recorded
separately and is never an original source premise. With a thirteenth source
axiom `FunctionalObjectProperty(:obs)`, row 4 has support {7,8,12} and row 5 has
support {7,8,11,12}. These additional source axioms are constructed by tests; they
are not present in the base fixture.

## Explicit four-element countermodel

Use domain `{0,1,2,3}` and interpret the names and predicates as follows. Named
individuals need not denote distinct objects.

```
alpha = beta = 2; split = 0
Alpha = Beta = {2}; Split = {0}
X = Y = {3}; Signal = {1,3}; Hyp = {3}
obs = {(0,1), (0,2), (2,3)}
supports = {(2,3), (3,3)}
investigates = {(0,3), (2,3)}
```

Every source axiom holds. Object 0 observes a Signal (1) and separately observes
an object with a supports-successor in Hyp (2). Neither observation has both
properties, so 0 is outside E. Object 2 observes 3, which has both properties,
so alpha and beta are inside E. The investigates relation contains every
required obs/supports composition pair. Functional obs excludes this model
because object 0 has two distinct obs successors.

For the independent bounded oracle, enumerate all interpretations of Signal,
Hyp, the root's obs-successor set, and the supports relation on three elements.
Among models where the root has both kinds of observation, some falsify E.
Among the same models with functional obs at the root, none falsify E. This
finite check verifies a concrete counterexample and the bounded oracle; the
general functional entailment follows because the two existential witnesses
must denote the same object, and is separately checked by proof and replay.

## Fixed compression measurement

Under the discovery plan's AST cost, E costs 7 and occurs once in each of seven
distinct workload contexts. A fresh definition `Lens ≡ E` has a score of
`7 × (7 − 1) − (7 + 2) = 33` saved AST units. Repeating one query seven times
does not create seven distinct contexts. Definitions are exported separately;
they abbreviate the old-signature expression and do not count as newly proved
facts about an unconstrained class name.
