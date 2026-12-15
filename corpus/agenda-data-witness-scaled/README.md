# Scaled reversible-agenda data-witness family

This deterministic SAT family qualifies retained symbolic datatype witnesses at
exactly 512, 1,024, and 2,048 original named individuals.

Each active gadget gives one `Left` individual an unbounded non-negative integer
key and gives one `Right` peer all eight concrete keys 0 through 7. `HasKey` makes
each initial candidate merge the witness subject with that peer; disjoint
`Left`/`Right` types then close that alternative. Complete search must retain a
certified object-side rejection for every failed integer, roll the merge back,
extend the symbolic witness network after the initial shortlist is exhausted,
and select 8. Active gadget counts scale as 8, 16, and 32. Remaining named
individuals are declaration-only source padding. The gadgets deliberately share
their four object-side classes while keeping key properties independent, so the
scale measures witness continuations rather than multiplying isomorphic query
vocabulary. Each gadget also carries a
blocking-terminating recursive object obligation, so the enclosing nominal
choice snapshots 8, 16, or 32 live agenda entries instead of testing witness
backtracking only after the queue has drained.

Sources are emitted by `gen_agenda_data_witness_family` and checked
byte-for-byte against the generator. Regenerate one source on stdout with:

```text
cargo run --release --manifest-path sroiq/Cargo.toml \
  --bin gen_agenda_data_witness_family -- 2048
```

`manifest.json` pins every source and the complete-search telemetry. The policy
panel additionally requires exact semantic and search identity between the
reversible journal and snapshot-reference implementation in fresh processes.
Independent HermiT and Konclude checks remain required before this family is
accepted as commercial-reference evidence.
