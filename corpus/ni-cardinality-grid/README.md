# NI cardinality grid

Regression fixture derived from the W3C OWL 2 `WebOnt-description-logic-905`
consistency test. It has one nominal, two inverse-role predecessors, and six
second-layer predecessors partitioned three per first-layer node. The sparse
finite model is small, but generative-first GCI branching previously exhausted
the one-million-iteration guard and allocated gigabytes of tableau state.
