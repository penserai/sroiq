# Scaled reversible-agenda branch family

This deterministic family qualifies reversible agenda behavior at exactly 512,
1,024, and 2,048 original named individuals. Each four-name gadget asserts
`a ∈ {b,c}`, `r(a,target)`, and `¬r(b,target)`. Trying `a=b` clashes, so complete
search must restore the pending agenda and retry `a=c`.

The SAT sources traverse every gadget. In each late-UNSAT source, only the final
gadget also asserts `¬r(c,target)`. Its last choice is therefore exhausted after
all earlier branch points were opened; conflict-directed backjumping must skip
those irrelevant ancestors. The exported four-axiom support is independently
replayable.

Sources are emitted by `gen_agenda_branch_family` and checked byte-for-byte
against the generator. Regenerate a source on stdout with:

```text
cargo run --release --manifest-path sroiq/crates/sroiq-bench/Cargo.toml \
  --bin gen_agenda_branch_family -- 2048 late-unsat
```

`manifest.json` pins every byte stream and expected complete-search identity.
These are synthetic representation controls, not a substitute for the retained
Wine/inverse workloads or independent commercial-reasoner evidence.
