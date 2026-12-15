# SROIQ-vs-Openllet (Pellet lineage) classification comparison

Generated: 2026-06-12 (Linux x64, 4 cores, OpenJDK 21)
Openllet 2.6.5 (`download-openllet.sh` + `OpenlletDriver.java`) — the
maintained open fork of Pellet 2.x, same tableau algorithm lineage as
the classic Pellet tableau engine, ported to OWLAPI 5.
HermiT 1.4.5.519 included as the mature-Java-tableau reference
(`download-hermit.sh` + `HermitDriver.java`). All timings are
end-to-end process wall (JVM start + parse + classify + taxonomy
extraction for the Java reasoners; parse + classify for ours and
Konclude) — the same protocol `konclude-comparison.md` uses.

## GALEN (2748 classes, Horn-SHIF — the hard classification fixture)

| Reasoner            | End-to-end | Direct subsumptions  |
|---------------------|------------|----------------------|
| ours (shipping)     |   ~2.0 s   | 3291                 |
| Konclude (native)   |   ~4.1 s   | 28007 closed parity  |
| HermiT 1.4.5        |    8.3 s   | 3291 — EXACT match   |
| Openllet 2.6.5      |   FAILS    | —                    |

Openllet cannot classify GALEN: `StackOverflowError` in
`EmptySRIQStrategy.getDescendants` (an unbounded recursion over the
completion graph), reproduced with default stack AND `-Xss1g` (~29 s
of work before the crash). GALEN's standing as the Pellet-killer
predates this measurement; it still holds for the lineage's maintained
fork. HermiT's 3291 direct edges agree EXACTLY with our taxonomy — a
third independent reasoner (after Konclude) confirming it.

## SNOMED-shape 50K (EL: 4-ary tree + ∃hasPart + hasPart-chain)

`gen-snomed-ofn --size 50000`.

| Reasoner        | End-to-end | classify phase | Direct |
|-----------------|------------|----------------|--------|
| ours (shipping) |    0.36 s  |     0.27 s     | 49999  |
| Openllet 2.6.5  |   16.0 s   |    11.0 s      | 49999  |
| HermiT 1.4.5    |   49.9 s   |       —        | 49999  |

Openllet's and HermiT's `[subsumptions]` sections are byte-identical
to each other and count-identical to ours.

## Reading

Openllet is the previous tableau generation (classic tableau with
semantic branching); our hypertableau (HermiT-family calculus) plus
the pay-as-you-go profile dispatch is one-to-two orders of magnitude
ahead on the EL shape and strictly more capable on the hard Horn-SHIF
shape (which the Pellet lineage cannot complete at all). The fair
caveats: Openllet carries services we do not (conjunctive query
answering / SPARQL-DL, SWRL), and these are single-box measurements on
two fixture shapes.
