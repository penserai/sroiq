//! `shif-time` — minimal harness: classify GALEN with `shif::classify`, emit
//! time. Used for profiling the functional-merge cost with macOS `sample(1)`.
//! Loops a few times so a sampler has a steady-state window.

use std::time::Instant;

use sroiq_conformance::corpus_path;

fn main() {
    sroiq_bench::logging::init();

    let path = std::env::args()
        .nth(1)
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            corpus_path(
                ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
            )
        });
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");
    let iters: usize = std::env::var("ITERS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    for i in 0..iters {
        let t = Instant::now();
        let h = sroiq_tableau::shif::classify(&o).expect("valid Horn-SHIF input");
        tracing::info!(
            iter = i,
            elapsed_s = t.elapsed().as_secs_f64(),
            edges = h.direct_subsumptions.len(),
            "shif::classify(GALEN)"
        );
    }
}
