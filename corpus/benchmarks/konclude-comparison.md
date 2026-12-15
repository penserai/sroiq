# SROIQ vs Konclude — first head-to-head (milestone: Konclude gate)

Konclude (Steigmiller/Liebig/Glimm, Univ. Ulm) is the ORE OWL 2 DL champion and
the SOTA target. This is the **first** time sroiq has ever been compared against
it. Generated via `bench-vs-konclude` (timing) and `reasoner-agreement`
(correctness, majority-vote oracle).

- Konclude: **v0.7.0-1138, OSX-x64 (Clang static, Qt 5.12.10)**, installed at
  `corpus/.konclude/Konclude` via `download-konclude.sh`.
- HermiT 1.4.5.x + ELK 0.6.0 via `corpus/.hermit/` (OpenJDK 17).
- Host: Apple-silicon (M-series) macOS. sroiq: release build.

> ## ⚠️ Read the caveats before quoting any speed number
>
> 1. ~~Rosetta 2 emulation~~ **RESOLVED**: the headline numbers below are now
>    from a **native x86_64** GitHub Actions runner (`.github/workflows/konclude-benchmark.yml`),
>    no Rosetta/QEMU. The local arm64 numbers (kept further down) were inflated
>    ~2× by emulation, exactly as predicted (50K: 9.7× local → 4.8× native).
> 2. **Synthetic SNOMED-*shape*, not real SNOMED CT** — a 4-ary subclass tree
>    with one role + one role chain. Real SNOMED (role groups, multi-parent DAG)
>    is materially harder and would narrow the gap.
> 3. **EL profile** routes through sroiq's EL fast path; Konclude is a general DL
>    reasoner, so EL is not where it shines (ELK would beat Konclude on EL too).
>    This is **not** the hard SROIQ-DL regime where Konclude is strongest.
> 4. **Classify-only vs parse+classify**: our number excludes parse/compile,
>    Konclude's includes parse — conservative against us, but the parse delta
>    matters more at small N (10K) than large.
>
> Bottom line: on **native x86_64, synthetic-EL classification**, sroiq is
> **~4–7× faster than Konclude AND in full correctness agreement** — a credible
> result for *that* workload. But on **hard DL** the picture **inverts** (see the
> GALEN reality-check below): sroiq cannot yet classify real GALEN at all, while
> Konclude does it in ~1 s. So: **faster on EL, far behind on hard DL.**

## Hard-DL reality check — real GALEN (the classification ceiling)

Real GALEN (`galen.owl.xml`, bundled in the Konclude release; ALEHIF+, the case
ORE reasoners famously time out on): **2748 classes, 4735 axioms, 413 roles,
699 EquivalentClasses, ~6.9K ∃-restrictions.**

| Step | sroiq | Konclude |
|---|---|---|
| parse (OWL/XML) | **816 ms ✅** | — |
| compile | 4.4 s | — |
| **classify** | **did NOT finish in 180 s ❌** | **1.06 s** (Rosetta; ~0.5 s native) |

This is the **O(n²) pairwise-satisfiability wall** the mega-review named as the
#1 ceiling: full-SROIQ `classify()` runs ~`2748²/2 ≈ 3.7M` tableau sat probes on
a hard-DL TBox and does not complete. The synthetic-EL win does **not**
generalise — it's the EL fast path; GALEN routes to the full tableau. **The
gating lever is the classification algorithm** (saturation-coupled /
enhanced-traversal / consequence-based, per the review). GALEN is now the
concrete proof target: sroiq must finish it (correctly, within a small factor of
Konclude) before any "beats Konclude on DL" claim. The *loader*, notably, is
**not** the blocker — real GALEN OWL/XML parses fine in 816 ms.

## Speed — NATIVE x86_64 (the credible numbers)

GitHub Actions `ubuntu-latest` (native x86_64, no emulation), native Linux
Konclude binary, both sides parallel (Konclude `-w AUTO`, our `classify()` global
pool), 3-run median. Run 26698669713.

| Fixture (synthetic SNOMED-shape, EL) | sroiq (release) | Konclude | speedup |
|---|---|---|---|
| snomed-10k | 23.9 ms | 159 ms | **6.6×** |
| snomed-50k | 198 ms | 953 ms | **4.8×** |
| snomed-100k | 503 ms | 2.12 s | **4.2×** |

The ratio shrinks with scale (Konclude's fixed start-up amortises) and stays in
the 4–7× band. This is the first emulation-free, defensible "faster than the
SOTA" number — scoped to synthetic EL. Correctness on the same native run: the
4-voter oracle agrees across all fixtures (pizza 71/71).

## Correctness — majority-vote oracle (the meaningful result)

4 voters: sroiq (in-process) + HermiT + ELK + Konclude. An edge is *accepted*
when a majority derive it; a reasoner is dinged for *missing* (incompleteness)
or *spurious* (unsoundness) edges vs the majority.

| Fixture | accepted | sroiq | hermit | konclude | elk |
|---|---|---|---|---|---|
| alc-toy | 4 | 1.00/1.00 ✓ | ✓ | ✓ | ✓ |
| existentials-toy | 1 | 1.00/1.00 ✓ | ✓ | ✓ | ✓ |
| pizza-toy | 19 | 1.00/1.00 ✓ | ✓ | ✓ | ✓ |
| **pizza** (full SROIQ) | **71** | **1.00/1.00 ✓** | ✓ | **✓** | 0.76 recall (17 missing) |

(recall/precision; ✓ = agrees with the majority exactly.)

**sroiq matches Konclude (and HermiT) byte-for-byte on the inferred class
hierarchy across every fixture, including full-SROIQ pizza.** This is the first
external confirmation that sroiq is sound *and complete* relative to the SOTA on
these ontologies — and it confirms the `Margherita/Fiorentina ⊑ VegetarianPizza`
completeness fix against Konclude, not just HermiT. ELK's missing edges on pizza
are its expected EL-profile partiality on non-EL axioms (sound, incomplete).

## Speed — first numbers (heavily caveated; see box above)

### Toy fixtures — NOT meaningful (Konclude startup-dominated)

Konclude shows a flat ~46–48 ms on every toy regardless of content — that is its
native process startup + parse, not reasoning. The 240×–2000× ratios are the
startup artifact (the native analogue of JVM cold-start), not a reasoning claim.

| Fixture | sroiq | Konclude | ratio | meaningful? |
|---|---|---|---|---|
| alc-toy | 73 µs | 47 ms | 641× | no (startup) |
| pizza-toy | 201 µs | 48 ms | 240× | no (startup) |
| pizza | a few ms | 51 ms | — | no (still startup-dominated) |

### Local arm64 (Rosetta) — SUPERSEDED by the native CI numbers above

Kept only to show the emulation penalty. snomed-50k local: sroiq 100 ms vs
Konclude **972 ms (9.7×)** under Rosetta — vs **953 ms (4.8×)** native on CI. So
Rosetta inflated the ratio ~2×, as predicted. Do not cite the local numbers.

## Docker route — portability, NOT a fix on arm64

`konclude-docker.sh` presents the `konclude/konclude` image as the native
Konclude CLI (mounts the `-i`/`-o` host dirs, rewrites paths), so the harness
drives it unchanged via `KONCLUDE_BIN`.

- **Correctness via Docker: verified.** The 4-voter oracle with Docker-Konclude
  reproduces the native result exactly (pizza 71/71, sroiq agrees) — the Docker
  integration is sound and reproducible.
- **Timing via Docker on arm64: WORSE, as expected.** snomed-50k → Konclude
  **1.18 s** (Docker) vs **972 ms** (Rosetta binary). On Apple silicon the amd64
  image is emulated (QEMU / Docker Rosetta) **plus** per‑invocation container
  start‑up, so the "12×" here is *even more* inflated than the Rosetta "9.7×".
  **Docker does not remove the confound on arm64.**

The point of the Docker route is **portability**: the identical wrapper runs
Konclude **natively** on an **x86_64** Docker host (a GitHub Actions
`ubuntu-latest` runner, or any x86 Linux box). That is the *only* place — short
of a native x86 install — where a fair, Rosetta/QEMU-free timing comparison can
be taken. Set `KONCLUDE_BIN=sroiq/corpus/scripts/konclude-docker.sh` there.

## What a credible "we beat Konclude" claim requires (next steps)

1. ✅ **Native x86_64** run (no Rosetta) — done via the CI workflow; numbers above.
2. ⬜ **Real corpora**: SNOMED CT, full/cyclic GALEN, NCI Thesaurus, FMA, plus the
   ORE 2015 DL/EL tracks — needs the OWL/XML `abbreviatedIRI` + streaming-RDF
   loader work so they parse. (The current EL win is on a *synthetic* shape.)
3. ⬜ **Hard SROIQ-DL** (GALEN/NCI cardinality+inverses) where Konclude is
   strongest — not just EL fast-path fixtures.
4. ⬜ ORE protocol: solved-within-budget + per-ontology time, correctness by the
   majority-vote oracle (now 4-way with Konclude wired in).

## Reproduce

```sh
# Konclude — native binary (resolves the platform asset from the GitHub release):
sroiq/corpus/scripts/download-konclude.sh
#   ...OR via Docker (no local binary; runs native on an x86_64 host):
docker pull konclude/konclude
export KONCLUDE_BIN="$PWD/sroiq/corpus/scripts/konclude-docker.sh"
# Java reasoners (HermiT + ELK):
sroiq/corpus/scripts/download-hermit.sh

# Correctness (4-voter oracle):
cargo run --release -p sroiq-bench --bin reasoner-agreement -- --workers 1

# Speed at scale:
cargo run --release -p sroiq-bench --bin gen-snomed-ofn -- --size 50000 --output /tmp/snomed-50k.ofn
cargo run --release -p sroiq-bench --bin bench-vs-konclude -- \
  --workers AUTO --repeats 3 --label snomed-50k --ontology /tmp/snomed-50k.ofn
```
