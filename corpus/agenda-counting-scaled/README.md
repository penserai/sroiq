# Scaled reversible-agenda counting/NI family

This deterministic SAT family qualifies the reversible agenda across object
number restriction completion and nominal introduction at exactly 512, 1,024,
and 2,048 original named individuals.

Each active gadget creates a recursive `s`-chain whose members point through a
separate `r` role at a named nominal constrained by `≤2 r⁻.owl:Thing`. Complete
search must convert blockable predecessors into two persistent NI nominals and
publish the associated counting choices and merges. Active gadget counts scale
as 8, 16, and 32. The other declared individuals are source-level padding—not
aliases or generated tableau nodes—so finite-candidate admission cannot hide the
tableau path. A final nominal choice deliberately fails its first alternative
and succeeds after restoring the pending agenda.

The earlier all-active 512-name candidate was rejected because 254 simultaneous
recursive gadgets exceeded the established one-million-iteration request limit;
it returned `Unknown` after four portfolio halts. The accepted family does not
raise that limit or relabel the miss.

Sources are emitted by `gen_agenda_counting_family` and checked byte-for-byte
against the generator. Regenerate a source on stdout with:

```text
cargo run --release --manifest-path sroiq/Cargo.toml \
  --bin gen_agenda_counting_family -- 2048
```

`manifest.json` pins every byte stream, expected complete-search identity, and
the telemetry proving that counting and NI machinery ran. These are synthetic
representation controls, not a commercial-performance claim.
