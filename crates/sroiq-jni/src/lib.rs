//! Pure-Apache-2.0 in-process JNI native bridge for the **SROIQ** OWL 2 DL reasoner.
//!
//! Exposes a zero-subprocess, thread-safe opaque handle (`jlong`) backing
//! `org.penserai.sroiq.SroiqReasoner` (`implements AutoCloseable`) on the JVM.
//! Every JNI entrypoint is wrapped in [`std::panic::catch_unwind`] so Rust panics
//! never unwind across FFI boundaries; errors are surfaced cleanly as Java exceptions.

use jni::JNIEnv;
use jni::objects::{JClass, JString};
use jni::sys::{JNI_FALSE, JNI_TRUE, jboolean, jlong, jstring};
use serde::Serialize;
use sroiq_syntax::{Concept, ConceptName, Ontology};
use sroiq_tableau::certificates::export_constructive_subsumption_lean4;
use sroiq_tableau::justification::{
    EntailmentQuery, find_all_minimal_justifications, find_one_minimal_justification,
    render_justification,
};
use sroiq_tableau::kernel_cert::{
    export_verified_class_assertion_lean4, export_verified_inconsistency_lean4,
    export_verified_subsumption_lean4,
};
use sroiq_tableau::reasoner::Consistency;
use sroiq_tableau::services::{QueryValue, ReasonerSession, SparqlResult};
use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::ptr;

const JAVA_ILLEGAL_ARGUMENT: &str = "java/lang/IllegalArgumentException";
const JAVA_RUNTIME_EXCEPTION: &str = "java/lang/RuntimeException";

/// Native handle owned by a Java `org.penserai.sroiq.SroiqReasoner` instance.
struct NativeReasoner {
    session: ReasonerSession,
}

impl NativeReasoner {
    fn from_ontology(ontology: Ontology) -> Result<Self, String> {
        let session = ReasonerSession::from_ontology(ontology).map_err(|e| format!("{e:?}"))?;
        Ok(Self { session })
    }

    fn source_ontology(&self) -> &Ontology {
        &self.session.compiled().source_ontology
    }
}

#[derive(Debug, Serialize)]
struct ClassificationJson {
    consistent: bool,
    consistency: &'static str,
    classes: Vec<String>,
    direct_subsumptions: Vec<(String, String)>,
    equivalence_classes: Vec<Vec<String>>,
    unsatisfiable: Vec<String>,
}

#[derive(Debug, Serialize)]
struct RealizationJson {
    consistent: bool,
    assertions: Vec<(String, String)>,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum SparqlJson {
    Boolean { value: bool },
    Solutions { rows: Vec<BTreeMap<String, String>> },
}

fn consistency_str(c: Consistency) -> &'static str {
    match c {
        Consistency::Consistent => "consistent",
        Consistency::Inconsistent => "inconsistent",
        Consistency::Unknown => "unknown",
    }
}

fn parse_ontology_str(content: &str, format: &str) -> Result<Ontology, String> {
    match format.to_ascii_lowercase().as_str() {
        "ofn" | "functional" => sroiq_io::ofn::parse(content).map_err(|errs| {
            errs.into_iter()
                .map(|e| e.to_string())
                .collect::<Vec<_>>()
                .join("; ")
        }),
        "owx" | "owlxml" => sroiq_io::parse_owlxml(content).map_err(|e| e.to_string()),
        "ttl" | "turtle" => {
            sroiq_io::rdf::parse_turtle(content.as_bytes()).map_err(|e| format!("{e:?}"))
        }
        "rdf" | "owl" | "rdfxml" => {
            sroiq_io::rdf::parse_rdfxml(content.as_bytes()).map_err(|e| format!("{e:?}"))
        }
        other => Err(format!(
            "unsupported ontology format '{other}'; expected one of: ofn, owx, ttl, rdfxml"
        )),
    }
}

fn build_classification_json(session: &ReasonerSession) -> Result<String, String> {
    let cons = session.check_consistency();
    let hierarchy = session.classify().map_err(|e| format!("{e:?}"))?;
    let interner = session.compiled().source_ontology.interner();

    let mut classes: Vec<String> = (0..interner.concept_count())
        .map(|i| ConceptName::from_raw(i as u32))
        .filter(|&c| interner.is_public_concept(c))
        .filter_map(|c| interner.resolve_concept(c).map(str::to_owned))
        .collect();
    classes.sort();

    let mut direct_subsumptions: Vec<(String, String)> = hierarchy
        .direct_subsumptions
        .iter()
        .filter_map(|(sub, sup)| {
            Some((
                interner.resolve_concept(*sub)?.to_owned(),
                interner.resolve_concept(*sup)?.to_owned(),
            ))
        })
        .collect();
    direct_subsumptions.sort();

    let mut equivalence_classes: Vec<Vec<String>> = Vec::new();
    for cls in &hierarchy.equivalence_classes {
        let mut iris: Vec<String> = cls
            .iter()
            .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
            .collect();
        iris.sort();
        iris.dedup();
        if iris.len() > 1 {
            equivalence_classes.push(iris);
        }
    }
    equivalence_classes.sort();

    let mut unsatisfiable: Vec<String> = hierarchy
        .unsatisfiable
        .iter()
        .filter_map(|c| interner.resolve_concept(*c).map(str::to_owned))
        .collect();
    unsatisfiable.sort();

    let payload = ClassificationJson {
        consistent: cons == Consistency::Consistent,
        consistency: consistency_str(cons),
        classes,
        direct_subsumptions,
        equivalence_classes,
        unsatisfiable,
    };
    serde_json::to_string(&payload).map_err(|e| e.to_string())
}

fn build_realization_json(session: &ReasonerSession) -> Result<String, String> {
    let cons = session.check_consistency();
    let realization = session.realize().map_err(|e| format!("{e:?}"))?;
    let interner = session.compiled().source_ontology.interner();

    let mut assertions: Vec<(String, String)> = realization
        .assertions
        .iter()
        .filter_map(|(c, i)| {
            Some((
                interner.resolve_individual(*i)?.to_owned(),
                interner.resolve_concept(*c)?.to_owned(),
            ))
        })
        .collect();
    assertions.sort();

    let payload = RealizationJson {
        consistent: cons == Consistency::Consistent,
        assertions,
    };
    serde_json::to_string(&payload).map_err(|e| e.to_string())
}

fn build_instances_json(
    session: &ReasonerSession,
    class_iri: &str,
    direct: bool,
) -> Result<String, String> {
    let interner = session.compiled().source_ontology.interner();
    let cls = interner
        .get_concept(class_iri)
        .ok_or_else(|| format!("unknown class IRI: {class_iri}"))?;
    let mut set = BTreeSet::new();
    if direct {
        let real = session.realize().map_err(|e| format!("{e:?}"))?;
        for (c, ind) in &real.assertions {
            if *c == cls
                && let Some(iri) = interner.resolve_individual(*ind)
            {
                set.insert(iri.to_owned());
            }
        }
    } else {
        for ind in session
            .instances_of(&Concept::Named(cls))
            .map_err(|e| format!("{e:?}"))?
        {
            if let Some(iri) = interner.resolve_individual(ind) {
                set.insert(iri.to_owned());
            }
        }
    }
    let out: Vec<String> = set.into_iter().collect();
    serde_json::to_string(&out).map_err(|e| e.to_string())
}

fn build_sparql_json(session: &ReasonerSession, sparql: &str) -> Result<String, String> {
    let raw = session.query_sparql(sparql).map_err(|e| format!("{e:?}"))?;
    let interner = session.compiled().source_ontology.interner();
    let payload = match raw {
        SparqlResult::Boolean(value) => SparqlJson::Boolean { value },
        SparqlResult::Solutions { vars, rows } => {
            let mut out_rows = Vec::with_capacity(rows.len());
            for row in rows {
                let mut map = BTreeMap::new();
                for (qv, name) in &vars {
                    if let Some(val) = row.get(qv) {
                        let s = match val {
                            QueryValue::Individual(ind) => interner
                                .resolve_individual(*ind)
                                .unwrap_or("")
                                .to_owned(),
                            QueryValue::Literal(lit) => lit.lexical.clone(),
                        };
                        map.insert(name.clone(), s);
                    }
                }
                out_rows.push(map);
            }
            SparqlJson::Solutions { rows: out_rows }
        }
    };
    serde_json::to_string(&payload).map_err(|e| e.to_string())
}

fn build_justify_subsumption_json(
    ont: &Ontology,
    sub_iri: &str,
    sup_iri: &str,
    find_all: bool,
) -> Result<String, String> {
    let sub = ont
        .interner()
        .get_concept(sub_iri)
        .ok_or_else(|| format!("unknown class IRI: {sub_iri}"))?;
    let sup = ont
        .interner()
        .get_concept(sup_iri)
        .ok_or_else(|| format!("unknown class IRI: {sup_iri}"))?;
    let query = EntailmentQuery::NamedSubsumption { sub, sup };
    let sets = if find_all {
        find_all_minimal_justifications(ont, &query, 16).map_err(|e| format!("{e:?}"))?
    } else {
        find_one_minimal_justification(ont, &query)
            .map_err(|e| format!("{e:?}"))?
            .into_iter()
            .collect()
    };
    let rendered: Vec<Vec<String>> = sets
        .iter()
        .map(|j| {
            render_justification(ont, j)
                .lines()
                .map(str::to_owned)
                .filter(|l| !l.trim().is_empty())
                .collect()
        })
        .collect();
    serde_json::to_string(&rendered).map_err(|e| e.to_string())
}

fn export_lean4_subsumption(
    ont: &Ontology,
    sub_iri: &str,
    sup_iri: &str,
    theorem_name: &str,
) -> Option<String> {
    let sub = ont.interner().get_concept(sub_iri)?;
    let sup = ont.interner().get_concept(sup_iri)?;
    export_constructive_subsumption_lean4(ont, sub, sup, theorem_name).or_else(|| {
        export_verified_subsumption_lean4(
            ont,
            &Concept::Named(sub),
            &Concept::Named(sup),
            None,
            theorem_name,
        )
    })
}

fn export_lean4_class_assertion(
    ont: &Ontology,
    ind_iri: &str,
    cls_iri: &str,
    theorem_name: &str,
) -> Option<String> {
    let ind = ont.interner().get_individual(ind_iri)?;
    let cls = ont.interner().get_concept(cls_iri)?;
    export_verified_class_assertion_lean4(ont, ind, &Concept::Named(cls), None, theorem_name)
}

#[allow(unsafe_code)]
fn box_handle(reasoner: NativeReasoner) -> jlong {
    Box::into_raw(Box::new(reasoner)) as jlong
}

#[allow(unsafe_code)]
fn borrow_handle<'a>(handle: jlong) -> Result<&'a NativeReasoner, String> {
    if handle == 0 {
        return Err("SroiqReasoner has been closed".to_owned());
    }
    // SAFETY: `handle` was created by `box_handle` and stays alive until `drop_handle`
    // is called once by `SroiqReasoner.close()` under Java's `AtomicBoolean` guard.
    Ok(unsafe { &*(handle as *const NativeReasoner) })
}

#[allow(unsafe_code)]
fn drop_handle(handle: jlong) {
    if handle != 0 {
        // SAFETY: `handle` was allocated by `box_handle` and is freed at most once.
        unsafe {
            drop(Box::from_raw(handle as *mut NativeReasoner));
        }
    }
}

fn read_jstring(env: &mut JNIEnv<'_>, s: &JString<'_>) -> Result<String, String> {
    env.get_string(s)
        .map(Into::into)
        .map_err(|e| format!("failed to read JNI string: {e}"))
}

fn make_jstring(env: &mut JNIEnv<'_>, value: &str) -> jstring {
    match env.new_string(value) {
        Ok(s) => s.into_raw(),
        Err(e) => {
            let _ = env.throw_new(JAVA_RUNTIME_EXCEPTION, format!("JNI string alloc error: {e}"));
            ptr::null_mut()
        }
    }
}

fn throw_java(env: &mut JNIEnv<'_>, class: &str, message: &str) {
    let _ = env.throw_new(class, message);
}

fn guard_jni<T, F>(env: &mut JNIEnv<'_>, default: T, f: F) -> T
where
    F: FnOnce(&mut JNIEnv<'_>) -> Result<T, (&'static str, String)>,
{
    match catch_unwind(AssertUnwindSafe(|| f(env))) {
        Ok(Ok(val)) => val,
        Ok(Err((exc_class, msg))) => {
            throw_java(env, exc_class, &msg);
            default
        }
        Err(_) => {
            throw_java(
                env,
                JAVA_RUNTIME_EXCEPTION,
                "unexpected panic inside sroiq-jni native library",
            );
            default
        }
    }
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeVersion<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
) -> jstring {
    make_jstring(&mut env, env!("CARGO_PKG_VERSION"))
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeCreateFromFile<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    path: JString<'local>,
) -> jlong {
    guard_jni(&mut env, 0, |env| {
        let p = read_jstring(env, &path).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let ont = sroiq_io::load_path_streaming(Path::new(&p))
            .map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let reasoner =
            NativeReasoner::from_ontology(ont).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        Ok(box_handle(reasoner))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeCreateFromString<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    content: JString<'local>,
    format: JString<'local>,
) -> jlong {
    guard_jni(&mut env, 0, |env| {
        let text = read_jstring(env, &content).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let fmt = read_jstring(env, &format).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let ont = parse_ontology_str(&text, &fmt).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let reasoner =
            NativeReasoner::from_ontology(ont).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        Ok(box_handle(reasoner))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeDestroy<'local>(
    _env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
) {
    let _ = catch_unwind(|| drop_handle(handle));
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeIsConsistent<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
) -> jboolean {
    guard_jni(&mut env, JNI_FALSE, |_env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        match r.session.check_consistency() {
            Consistency::Consistent => Ok(JNI_TRUE),
            Consistency::Inconsistent => Ok(JNI_FALSE),
            Consistency::Unknown => Err((
                JAVA_RUNTIME_EXCEPTION,
                "reasoner returned Unknown consistency verdict".to_owned(),
            )),
        }
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeClassifyJson<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let json =
            build_classification_json(&r.session).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        Ok(make_jstring(env, &json))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeRealizeJson<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let json = build_realization_json(&r.session).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        Ok(make_jstring(env, &json))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeIsSubclass<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    sub_iri: JString<'local>,
    sup_iri: JString<'local>,
) -> jboolean {
    guard_jni(&mut env, JNI_FALSE, |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let sub_s = read_jstring(env, &sub_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let sup_s = read_jstring(env, &sup_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let interner = r.source_ontology().interner();
        let sub = interner
            .get_concept(&sub_s)
            .ok_or_else(|| (JAVA_ILLEGAL_ARGUMENT, format!("unknown class IRI: {sub_s}")))?;
        let sup = interner
            .get_concept(&sup_s)
            .ok_or_else(|| (JAVA_ILLEGAL_ARGUMENT, format!("unknown class IRI: {sup_s}")))?;
        let holds = r
            .session
            .is_named_subsumed_by(sub, sup)
            .map_err(|e| (JAVA_RUNTIME_EXCEPTION, format!("{e:?}")))?
            .try_holds()
            .map_err(|e| (JAVA_RUNTIME_EXCEPTION, format!("{e:?}")))?;
        Ok(if holds { JNI_TRUE } else { JNI_FALSE })
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeInstancesJson<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    class_iri: JString<'local>,
    direct: jboolean,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let cls_s = read_jstring(env, &class_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let json = build_instances_json(&r.session, &cls_s, direct != JNI_FALSE)
            .map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        Ok(make_jstring(env, &json))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeQueryJson<'local>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    sparql: JString<'local>,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let q = read_jstring(env, &sparql).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let json = build_sparql_json(&r.session, &q).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        Ok(make_jstring(env, &json))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeJustifySubsumptionJson<
    'local,
>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    sub_iri: JString<'local>,
    sup_iri: JString<'local>,
    find_all: jboolean,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let sub_s = read_jstring(env, &sub_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let sup_s = read_jstring(env, &sup_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let json = build_justify_subsumption_json(
            r.source_ontology(),
            &sub_s,
            &sup_s,
            find_all != JNI_FALSE,
        )
        .map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        Ok(make_jstring(env, &json))
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeExportLean4Subsumption<
    'local,
>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    sub_iri: JString<'local>,
    sup_iri: JString<'local>,
    theorem_name: JString<'local>,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let sub_s = read_jstring(env, &sub_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let sup_s = read_jstring(env, &sup_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let thm = read_jstring(env, &theorem_name).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        match export_lean4_subsumption(r.source_ontology(), &sub_s, &sup_s, &thm) {
            Some(lean) => Ok(make_jstring(env, &lean)),
            None => Ok(ptr::null_mut()),
        }
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeExportLean4ClassAssertion<
    'local,
>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    individual_iri: JString<'local>,
    class_iri: JString<'local>,
    theorem_name: JString<'local>,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let ind_s = read_jstring(env, &individual_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let cls_s = read_jstring(env, &class_iri).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        let thm = read_jstring(env, &theorem_name).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        match export_lean4_class_assertion(r.source_ontology(), &ind_s, &cls_s, &thm) {
            Some(lean) => Ok(make_jstring(env, &lean)),
            None => Ok(ptr::null_mut()),
        }
    })
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_penserai_sroiq_SroiqReasoner_nativeExportLean4Inconsistency<
    'local,
>(
    mut env: JNIEnv<'local>,
    _class: JClass<'local>,
    handle: jlong,
    theorem_name: JString<'local>,
) -> jstring {
    guard_jni(&mut env, ptr::null_mut(), |env| {
        let r = borrow_handle(handle).map_err(|e| (JAVA_RUNTIME_EXCEPTION, e))?;
        let thm = read_jstring(env, &theorem_name).map_err(|e| (JAVA_ILLEGAL_ARGUMENT, e))?;
        match export_verified_inconsistency_lean4(r.source_ontology(), None, &thm) {
            Some(lean) => Ok(make_jstring(env, &lean)),
            None => Ok(ptr::null_mut()),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_OFN: &str = r#"
Prefix(:=<http://example.org/family#>)
Ontology(<http://example.org/family>
  Declaration(Class(:Animal))
  Declaration(Class(:Mammal))
  Declaration(Class(:Dog))
  Declaration(Class(:Cat))
  Declaration(NamedIndividual(:fido))
  SubClassOf(:Mammal :Animal)
  SubClassOf(:Dog :Mammal)
  DisjointClasses(:Dog :Cat)
  ClassAssertion(:Dog :fido)
)
"#;

    #[test]
    fn jni_core_bridge_end_to_end() {
        let ont = parse_ontology_str(SAMPLE_OFN, "ofn").expect("parse OFN");
        let reasoner = NativeReasoner::from_ontology(ont).expect("compile session");

        let cls_json = build_classification_json(&reasoner.session).expect("classify");
        assert!(cls_json.contains("\"consistent\":true"));
        assert!(cls_json.contains("http://example.org/family#Dog"));

        let real_json = build_realization_json(&reasoner.session).expect("realize");
        assert!(real_json.contains("http://example.org/family#fido"));

        let inst_json =
            build_instances_json(&reasoner.session, "http://example.org/family#Animal", false)
                .expect("instances");
        assert!(inst_json.contains("http://example.org/family#fido"));

        let sparql_json = build_sparql_json(
            &reasoner.session,
            "PREFIX : <http://example.org/family#> SELECT ?x WHERE { ?x a :Animal }",
        )
        .expect("sparql");
        assert!(sparql_json.contains("\"kind\":\"solutions\""));
        assert!(sparql_json.contains("fido"));

        let just_json = build_justify_subsumption_json(
            reasoner.source_ontology(),
            "http://example.org/family#Dog",
            "http://example.org/family#Animal",
            false,
        )
        .expect("justify");
        assert!(just_json.contains("Mammal") && just_json.contains("Animal"));

        let proof = export_lean4_subsumption(
            reasoner.source_ontology(),
            "http://example.org/family#Dog",
            "http://example.org/family#Animal",
            "dog_is_animal",
        )
        .expect("lean4 proof");
        assert!(proof.contains("theorem dog_is_animal") && !proof.contains("sorry"));
    }

    #[test]
    fn handle_lifecycle_roundtrip() {
        let ont = parse_ontology_str(SAMPLE_OFN, "ofn").expect("parse OFN");
        let h = box_handle(NativeReasoner::from_ontology(ont).expect("compile"));
        assert_ne!(h, 0);
        let borrowed = borrow_handle(h).expect("borrow");
        assert_eq!(borrowed.session.check_consistency(), Consistency::Consistent);
        drop_handle(h);
        assert!(borrow_handle(0).is_err());
    }
}
