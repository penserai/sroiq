//! Diagnostic + regression: completion-reuse in ET top-search changes the
//! GALEN result. The `galen-oracle` A/B (live Konclude) showed reuse-on cuts
//! closed-disputed 17 → 5 (konclude-only 9 → 2, sroiq-only 70 → 66). This test
//! diffs the CLOSED subsumption relations (not the transitive-reduction direct
//! edges, which shift representation when new edges appear) of reuse-off vs
//! reuse-on, printing the named symmetric difference, and pins the genuine
//! completeness recoveries.
//!
//! `#[ignore]` — needs the downloaded GALEN bundle. Run:
//!   cargo test -p sroiq-conformance --test galen_reuse_differential -- --ignored --nocapture

use std::collections::{BTreeMap, BTreeSet};

use sroiq_syntax::{ConceptName, Ontology};
use sroiq_tableau::{ClassHierarchy, ClassifyAlgo, ForallMode, classify_with_options};

fn galen() -> Ontology {
    let path = format!(
        "{}/../../corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("read galen");
    sroiq_io::xml::parse_owlxml(&text).expect("parse galen")
}

fn find(o: &Ontology, frag: &str) -> ConceptName {
    let interner = o.interner();
    (0..interner.concept_count())
        .map(|i| ConceptName::from_raw(i as u32))
        .find(|&c| {
            interner
                .resolve_concept(c)
                .map(|s| s.rsplit(['#', '/']).next().unwrap_or(s))
                == Some(frag)
        })
        .unwrap_or_else(|| panic!("concept #{frag} not found in GALEN"))
}

fn name(o: &Ontology, c: ConceptName) -> String {
    o.interner()
        .resolve_concept(c)
        .map(|s| s.rsplit(['#', '/']).next().unwrap_or(s).to_string())
        .unwrap_or_else(|| format!("{c:?}"))
}

/// Per-concept equivalence-class representative (min member).
fn reps(h: &ClassHierarchy) -> BTreeMap<ConceptName, ConceptName> {
    let mut rep = BTreeMap::new();
    for class in &h.equivalence_classes {
        if let Some(&leader) = class.iter().min() {
            for &c in class {
                rep.insert(c, leader);
            }
        }
    }
    rep
}

/// The full CLOSED subsumption relation over equivalence-class representatives:
/// `(a, b)` for every strict `a ⊏ b` reachable through `direct_subsumptions`.
fn closure(h: &ClassHierarchy) -> BTreeSet<(ConceptName, ConceptName)> {
    let rep = reps(h);
    let canon = |c: ConceptName| *rep.get(&c).unwrap_or(&c);
    let mut up: BTreeMap<ConceptName, Vec<ConceptName>> = BTreeMap::new();
    let mut nodes: BTreeSet<ConceptName> = BTreeSet::new();
    for &(a, b) in &h.direct_subsumptions {
        let (a, b) = (canon(a), canon(b));
        up.entry(a).or_default().push(b);
        nodes.insert(a);
        nodes.insert(b);
    }
    let mut out = BTreeSet::new();
    for &start in &nodes {
        let mut stack = vec![start];
        let mut seen = BTreeSet::new();
        while let Some(c) = stack.pop() {
            if let Some(parents) = up.get(&c) {
                for &p in parents {
                    if p != start && seen.insert(p) {
                        out.insert((start, p));
                        stack.push(p);
                    }
                }
            }
        }
    }
    out
}

fn holds(
    cl: &BTreeSet<(ConceptName, ConceptName)>,
    rep: &BTreeMap<ConceptName, ConceptName>,
    sub: ConceptName,
    sup: ConceptName,
) -> bool {
    let canon = |c: ConceptName| *rep.get(&c).unwrap_or(&c);
    let (sub, sup) = (canon(sub), canon(sup));
    sub == sup || cl.contains(&(sub, sup))
}

#[test]
#[ignore = "needs the downloaded GALEN bundle; manual"]
fn galen_completion_reuse_closure_diff() {
    let o = galen();
    let off = classify_with_options(
        &o,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
        false,
        0,
    )
    .expect("classify off");
    let on = classify_with_options(
        &o,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
        true,
        0,
    )
    .expect("classify on");
    let (cl_off, cl_on) = (closure(&off), closure(&on));
    let rep_on = reps(&on);

    let added: Vec<_> = cl_on.difference(&cl_off).collect();
    let removed: Vec<_> = cl_off.difference(&cl_on).collect();
    eprintln!(
        "CLOSURE: off={} on={} | reuse adds {} subsumptions, removes {}",
        cl_off.len(),
        cl_on.len(),
        added.len(),
        removed.len()
    );
    for (a, b) in &added {
        eprintln!("  + {} ⊑ {}", name(&o, *a), name(&o, *b));
    }
    for (a, b) in &removed {
        eprintln!("  - {} ⊑ {}", name(&o, *a), name(&o, *b));
    }

    // MONOTONICITY (the core soundness-preservation property): completion-reuse
    // must NEVER drop a subsumption the from-seed path entailed. On GALEN it is
    // purely additive — adds 12 (the seven recovered konclude-only direct edges
    // + their closure ancestors via ExactlyPaired/MirrorImaged), removes 0. A
    // regression that made reuse lose an edge would flip this and demand review.
    assert!(
        removed.is_empty(),
        "completion-reuse must not drop subsumptions the from-seed path had; lost {} (see '-' lines above)",
        removed.len()
    );
    assert!(
        added.len() >= 7,
        "expected reuse to recover the GALEN MirrorImaged/Conduction subsumptions; only added {}",
        added.len()
    );

    // The seven Konclude-correct subsumptions reuse RECOVERS must hold in the
    // reuse-on closure (and the diagnostic above shows they were absent
    // from-seed, i.e. genuine recoveries).
    let recovered: [(&str, &str); 7] = [
        ("CapsuleOfKnee", "MirrorImagedBodyStructure"),
        ("HilumOfKidney", "MirrorImagedBodyStructure"),
        ("KneeJointCavity", "MirrorImagedBodyStructure"),
        ("MeniscusOfKneeJoint", "MirrorImagedBodyStructure"),
        ("RenalPapilla", "MirrorImagedBodyStructure"),
        ("LeftBundleBranchBlock", "DisorderedMyocardialConduction"),
        ("RightBundleBranchBlock", "DisorderedMyocardialConduction"),
    ];
    for (sub, sup) in recovered {
        let (s, p) = (find(&o, sub), find(&o, sup));
        assert!(
            holds(&cl_on, &rep_on, s, p),
            "completion-reuse regression: {sub} ⊑ {sup} (Konclude-correct) must hold under reuse-on"
        );
    }
}
