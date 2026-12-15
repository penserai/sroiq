//! `galen-unsound-repro` — isolate the sroiq-tableau soundness bug
//! (InterCondylarFemoralNotch ⊑ {MirrorImaged,ExactlyPaired}BodyStructure,
//! false per Konclude+HermiT) into a small locality module, and confirm the
//! TABLEAU over-derives it while the (correct) shif consequence path does not.

use std::collections::{BTreeMap, BTreeSet};

use sroiq_conformance::corpus_path;
use sroiq_syntax::ConceptName;
use sroiq_tableau::{ClassHierarchy, ClassifyAlgo, Signature, extract_module, ontology_for_module};

fn resolve(o: &sroiq_syntax::Ontology, short: &str) -> ConceptName {
    let it = o.interner();
    for i in 0..it.concept_count() {
        let c = ConceptName::from_raw(i as u32);
        if it
            .resolve_concept(c)
            .and_then(|s| s.rsplit(['#', '/']).next())
            == Some(short)
        {
            return c;
        }
    }
    panic!("concept {short} not found");
}

fn entails(h: &ClassHierarchy, sub: ConceptName, sup: ConceptName) -> bool {
    let mut supers: BTreeMap<ConceptName, Vec<ConceptName>> = BTreeMap::new();
    for &(a, b) in &h.direct_subsumptions {
        supers.entry(a).or_default().push(b);
    }
    for class in &h.equivalence_classes {
        for &a in class {
            for &b in class {
                if a != b {
                    supers.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut seen: BTreeSet<ConceptName> = BTreeSet::new();
    let mut st = vec![sub];
    while let Some(n) = st.pop() {
        if n == sup {
            return true;
        }
        if seen.insert(n)
            && let Some(ss) = supers.get(&n)
        {
            st.extend(ss.iter().copied());
        }
    }
    false
}

fn main() {
    sroiq_bench::logging::init();

    let path = corpus_path(
        ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    let o = sroiq_io::xml::parse_owlxml(&text).expect("parse galen");

    let ic = resolve(&o, "InterCondylarFemoralNotch");
    let mi = resolve(&o, "MirrorImagedBodyStructure");
    let ep = resolve(&o, "ExactlyPairedBodyStructure");

    let mut sig = Signature::new();
    sig.add_concept(ic);
    sig.add_concept(mi);
    sig.add_concept(ep);
    let module = extract_module(&o, sig);
    let sub = ontology_for_module(&o, &module);
    tracing::info!(
        module_axioms = sub.axioms().count(),
        galen_axioms = o.axioms().count(),
        "locality module"
    );

    // Tableau (the suspected-buggy path) — force it via the explicit algo.
    // Use Enhanced Traversal (the fast tableau, ~18s; also unsound on this edge)
    // rather than the naive Matrix prober (~20min on a large locality module).
    tracing::info!("classifying module with ET (tableau)");
    let matrix =
        sroiq_tableau::classify_with_algo(&sub, ClassifyAlgo::EnhancedTraversal).expect("ET");
    // shif consequence path (correct on this EL-shape pattern).
    let shif = sroiq_tableau::shif::classify(&sub).expect("valid Horn-SHIF input");

    // Re-resolve names in the module's (re-interned) ontology.
    let m_ic = resolve(&sub, "InterCondylarFemoralNotch");
    let m_mi = resolve(&sub, "MirrorImagedBodyStructure");
    let m_ep = resolve(&sub, "ExactlyPairedBodyStructure");

    tracing::info!(
        tableau = entails(&matrix, m_ic, m_mi),
        shif = entails(&shif, m_ic, m_mi),
        "InterCondylar ⊑ MirrorImaged"
    );
    tracing::info!(
        tableau = entails(&matrix, m_ic, m_ep),
        shif = entails(&shif, m_ic, m_ep),
        "InterCondylar ⊑ ExactlyPaired"
    );

    // Dump the module's axioms for inspection if it's small enough.
    let n = sub.axioms().count();
    if n <= 400 {
        use std::fmt::Write as _;
        let mut buf = String::new();
        for (_, ax) in sub.axioms() {
            let _ = writeln!(buf, "{ax:?}");
        }
        std::fs::write("/tmp/ic_module.txt", buf).expect("write module dump");
        tracing::info!(
            path = "/tmp/ic_module.txt",
            axioms = n,
            "module axioms dumped"
        );
    }
}
