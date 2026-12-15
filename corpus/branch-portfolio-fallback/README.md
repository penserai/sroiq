# Branch portfolio fallback

Regression fixture derived from the W3C OWL 2
`WebOnt-description-logic-623` inconsistency test. Sparse-model branching is
excellent for unconstrained witness forests but explores this contradiction in
an unfavorable order. The bounded portfolio must restart in source order,
recover the inconsistency, and avoid reporting the exploratory cutoff as a
resource failure.
