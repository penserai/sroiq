//! `galen-dispatch-check` — verify the default classify dispatch routes GALEN
//! (a 100%-Horn-SHIF, non-EL ontology) through the shif consequence fast path.
//! Expect ~1s (shif) for both the standalone `classify` and the session path;
//! `SROIQ_NO_SHIF=1 galen-dispatch-check` should be ~18s (tableau escape hatch).

use std::time::Instant;

use sroiq_conformance::corpus_path;
use sroiq_tableau::ReasonerSession;

fn main() {
    sroiq_bench::logging::init();

    let path = corpus_path(
        ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");
    let no_shif = std::env::var("SROIQ_NO_SHIF").is_ok();
    tracing::info!(no_shif, "SROIQ_NO_SHIF set");

    let t = Instant::now();
    let h = sroiq_tableau::classify(&o).expect("classify");
    tracing::info!(
        elapsed_s = t.elapsed().as_secs_f64(),
        edges = h.direct_subsumptions.len(),
        "standalone classify()"
    );

    let session = ReasonerSession::from_ontology(o.clone()).expect("session");
    let t = Instant::now();
    let h2 = session.classify().expect("session classify");
    tracing::info!(
        elapsed_s = t.elapsed().as_secs_f64(),
        edges = h2.direct_subsumptions.len(),
        "session.classify()"
    );
}
