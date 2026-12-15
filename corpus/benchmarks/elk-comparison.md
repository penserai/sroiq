# SROIQ-vs-ELK classification timings

Generated: 2026-05-08T05:53Z (host: Renzos-MacBook-Pro.local-macos-aarch64)
Repeats: 5 (median reported; +1 discarded warmup)

| Fixture           | Our reasoner | ELK       | Speedup (us/them) |
|-------------------|--------------|--------------|-------------------|
| alc-toy           |      14.5 us |       266 ms | 18372x            |
| existentials-toy  |      8.62 us |       274 ms | 31810x            |
| pizza-toy         |      25.6 us |       285 ms | 11125x            |
| pizza             |      1.02 ms |       280 ms | 276x              |

(ELK timings exclude the first JVM iteration to amortize cold-start.
OS file cache, OWLAPI class loading, and JIT are warm by run 2.)
