# SROIQ-vs-HermiT classification timings

Generated: 2026-05-08T05:53Z (host: Renzos-MacBook-Pro.local-macos-aarch64)
Repeats: 5 (median reported; +1 discarded warmup)

| Fixture           | Our reasoner | HermiT       | Speedup (us/them) |
|-------------------|--------------|--------------|-------------------|
| alc-toy           |      14.8 us |       206 ms | 13921x            |
| existentials-toy  |      8.46 us |       224 ms | 26425x            |
| pizza-toy         |      28.5 us |       227 ms | 7975x             |
| pizza             |       992 us |       243 ms | 245x              |

(HermiT timings exclude the first JVM iteration to amortize cold-start.
OS file cache, OWLAPI class loading, and JIT compilation are warm by run 2.)
