# PicoSAT 965, untrusted finite-candidate backend

`picosat.h` and the base of `picosat.c` come from
[conda/pycosat](https://github.com/conda/pycosat/tree/1122bf4fe7238d3a46a3fafefe7f904a471719cb),
commit `1122bf4fe7238d3a46a3fafefe7f904a471719cb`. Upstream identifies these as
PicoSAT 965, also bundled with the research prototype's pycosat 0.6.6.

Upstream Git blob IDs (before the local polling patch):

- `picosat.c`: `de0d93ea5fc31c6f1c3f46998416384dd8438841`
- `picosat.h`: `db785153284764ef06b9a0d27491439102365fdc`

The MIT license and copyright notice are included at the top of both files.
The local `sroiq-interrupt.patch` adds budget polling inside binary/long-clause
propagation, failed-literal preprocessing and conflict search. Upstream's
callback runs only every 1,024 decisions; conflict-heavy or deterministic
propagation must also respond to a deadline. The propagation limit is checked
inside BCP. Local early exits use the C arena's setjmp boundary and free every
allocated block, including blocks from partially initialized solver states.
The patch also avoids null-pointer arithmetic when first allocating the
decision-level array and growing an empty array; UBSan found the former during
allocation-failure testing. Solver deductions and branching are unchanged.
No Python runtime, external process, downloads, trace checking, or SAT proof
trust is required. `src/finite_model/sat_bridge.c` supplies a memory-bounded
allocation arena and cooperative cancellation/deadline callback. Bounded UNSAT
is a candidate miss. Only the independent source-model evaluator can accept SAT.
