//! `galen-unsound-minimize` — delta-debug the InterCondylar⊑MirrorImaged tableau
//! unsoundness down to a minimal axiom set, printed name-resolved. Predicate:
//! the tableau (`is_named_subsumed_by`, the SROIQ subsumption path) still derives
//! InterCondylar ⊑ MirrorImaged. Greedy one-at-a-time removal until 1-minimal.

use sroiq_conformance::corpus_path;
use sroiq_syntax::{Axiom, Concept, ConceptName, Interner, Ontology, Role, SubRoleExpression};
use sroiq_tableau::{ReasonerSession, Signature, extract_module, ontology_for_module};

fn resolve_c(o: &Ontology, short: &str) -> ConceptName {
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

fn short_c(it: &Interner, c: ConceptName) -> String {
    it.resolve_concept(c)
        .and_then(|s| s.rsplit(['#', '/']).next())
        .unwrap_or("?")
        .to_string()
}
fn short_r(it: &Interner, r: Role) -> String {
    match r {
        Role::Atomic(n) => it
            .resolve_role(n)
            .and_then(|s| s.rsplit(['#', '/']).next())
            .unwrap_or("?")
            .to_string(),
        Role::Inverse(n) => format!(
            "{}⁻",
            it.resolve_role(n)
                .and_then(|s| s.rsplit(['#', '/']).next())
                .unwrap_or("?")
        ),
        other => format!("{other:?}"),
    }
}
fn fmt_concept(it: &Interner, c: &Concept) -> String {
    match c {
        Concept::Top => "⊤".into(),
        Concept::Bottom => "⊥".into(),
        Concept::Named(n) => short_c(it, *n),
        Concept::And(ps) => format!(
            "({})",
            ps.iter()
                .map(|p| fmt_concept(it, p))
                .collect::<Vec<_>>()
                .join(" ⊓ ")
        ),
        Concept::Or(ps) => format!(
            "({})",
            ps.iter()
                .map(|p| fmt_concept(it, p))
                .collect::<Vec<_>>()
                .join(" ⊔ ")
        ),
        Concept::Exists(r, inner) => format!("∃{}.{}", short_r(it, *r), fmt_concept(it, inner)),
        Concept::Forall(r, inner) => format!("∀{}.{}", short_r(it, *r), fmt_concept(it, inner)),
        Concept::Not(inner) => format!("¬{}", fmt_concept(it, inner)),
        other => format!("{other:?}"),
    }
}
fn fmt_axiom(it: &Interner, a: &Axiom) -> String {
    match a {
        Axiom::SubClassOf(l, r) => format!("{} ⊑ {}", fmt_concept(it, l), fmt_concept(it, r)),
        Axiom::EquivalentClasses(ps) => ps
            .iter()
            .map(|p| fmt_concept(it, p))
            .collect::<Vec<_>>()
            .join(" ≡ "),
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            let l = match lhs {
                SubRoleExpression::Role(r) => short_r(it, *r),
                SubRoleExpression::Chain(rs) => rs
                    .iter()
                    .map(|r| short_r(it, *r))
                    .collect::<Vec<_>>()
                    .join(" ∘ "),
            };
            format!("{} ⊑ {}", l, short_r(it, *rhs))
        }
        Axiom::InverseObjectProperties(a, b) => {
            format!("{} ≡ {}⁻", short_r(it, *a), short_r(it, *b))
        }
        Axiom::FunctionalObjectProperty(r) => format!("func({})", short_r(it, *r)),
        Axiom::InverseFunctionalObjectProperty(r) => format!("invfunc({})", short_r(it, *r)),
        Axiom::TransitiveObjectProperty(r) => format!("trans({})", short_r(it, *r)),
        Axiom::ObjectPropertyRange(r, c) => {
            format!("range({}) ⊑ {}", short_r(it, *r), fmt_concept(it, c))
        }
        Axiom::ObjectPropertyDomain(r, c) => {
            format!("domain({}) ⊑ {}", short_r(it, *r), fmt_concept(it, c))
        }
        other => format!("{other:?}"),
    }
}

fn main() {
    sroiq_bench::logging::init();
    let path = corpus_path(
        ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
    );
    let o =
        sroiq_io::xml::parse_owlxml(&std::fs::read_to_string(&path).expect("read")).expect("parse");
    let ic0 = resolve_c(&o, "InterCondylarFemoralNotch");
    let mi0 = resolve_c(&o, "MirrorImagedBodyStructure");
    let mut sig = Signature::new();
    sig.add_concept(ic0);
    sig.add_concept(mi0);
    sig.add_concept(resolve_c(&o, "ExactlyPairedBodyStructure"));
    let sub = ontology_for_module(&o, &extract_module(&o, sig));
    let interner = sub.interner().clone();
    let ic = resolve_c(&sub, "InterCondylarFemoralNotch");
    let mi = resolve_c(&sub, "MirrorImagedBodyStructure");
    let all: Vec<Axiom> = sub.axioms_slice().to_vec();
    tracing::info!(axioms = all.len(), "module extracted");

    let derives = |axioms: &[Axiom]| -> bool {
        let ont = Ontology::from_parts(interner.clone(), axioms.to_vec());
        match ReasonerSession::from_ontology(ont) {
            Ok(s) => s
                .is_named_subsumed_by(ic, mi)
                .map(|r| r.holds())
                .unwrap_or(false),
            Err(_) => false,
        }
    };
    assert!(
        derives(&all),
        "tableau must derive IC⊑MI on the full module (else not reflecting the bug)"
    );

    let mut kept = all;
    let mut pass = 0;
    loop {
        pass += 1;
        let mut removed = 0;
        let mut i = 0;
        while i < kept.len() {
            let mut trial = kept.clone();
            trial.remove(i);
            if derives(&trial) {
                kept = trial;
                removed += 1;
            } else {
                i += 1;
            }
        }
        tracing::info!(pass, removed, remaining = kept.len(), "minimization pass");
        if removed == 0 {
            break;
        }
    }

    tracing::info!(
        minimal = kept.len(),
        "minimal axiom set — tableau still derives IC⊑MI"
    );
    for ax in &kept {
        tracing::info!(axiom = %fmt_axiom(&interner, ax), "minimal axiom");
    }
}
