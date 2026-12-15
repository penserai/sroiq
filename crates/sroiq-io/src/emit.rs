//! OWL 2 Functional Syntax (OFN) emitter.
//!
//! Inverse of [`crate::ofn::parse`]. Walks an [`Ontology`] and emits a
//! self-contained OFN document such that `parse(emit(o))` yields an
//! ontology equivalent to `o` modulo axiom-list pre-image. Used by:
//!
//! - Round-trip tests (`emit → parse → emit` is a fixed point).
//! - Diagnostic dumps (logging the ontology snapshot a session
//!   compiled).
//! - Phase 12 augmentation testing (re-emit a `ReasonerSession`'s
//!   compiled snapshot).
//!
//! # Output style
//!
//! IRIs are emitted as full-form `<NAME>` literals using the
//! interner's stored string. No prefix declarations are written; the
//! parser accepts full-form IRIs unconditionally, so round-trip is
//! oblivious to prefix sugar.
//! Anonymous individuals use `AnonymousIndividual(_:nodeId)` and are omitted
//! from named-entity declarations; labels are document-local and remain
//! shared when the same ID occurs more than once.
//!
//! Internal empty/singleton intersections and unions are emitted using legal,
//! equivalent expressions. Empty datatype enumerations use the complement of
//! rdfs:Literal. This does not validate arbitrary programmatic axiom shapes.

use sroiq_syntax::{
    Axiom, Concept, DataPropertyName, IndividualName, Interner, Ontology, Role, SubRoleExpression,
};
use std::fmt::Write as _;

/// Emit `ontology` as an OFN document. The result is parseable by
/// [`crate::ofn::parse`].
///
/// The emitter writes `owl:Thing` / `owl:Nothing` for Top / Bottom
/// and string-form datatype literals like `"30"^^xsd:integer`, so a
/// `Prefix(owl:=...)` and `Prefix(xsd:=...)` declaration are emitted
/// up front to make the output round-trip-clean. Other prefixes are
/// not preserved; emitted IRIs are full `<...>` forms.
pub fn emit(ontology: &Ontology) -> String {
    let mut out = String::new();
    out.push_str("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n");
    out.push_str("Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n");
    out.push_str("Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n");
    out.push_str("Ontology(\n");
    emit_declarations(ontology, &mut out);
    for (_, axiom) in ontology.axioms() {
        let line = emit_axiom(axiom, ontology.interner());
        if !line.is_empty() {
            out.push_str(&line);
            out.push('\n');
        }
    }
    out.push_str(")\n");
    out
}

/// Emit a `Declaration(...)` line for every interned class, object
/// property, and individual. Required by some downstream tools and
/// keeps emit / parse output stable across Interner permutations.
fn emit_declarations(ontology: &Ontology, out: &mut String) {
    let interner = ontology.interner();
    for i in 0..interner.concept_count() {
        let name = sroiq_syntax::ConceptName::from_raw(i as u32);
        if let Some(s) = interner.resolve_concept(name) {
            let _ = writeln!(out, "Declaration(Class(<{s}>))");
        }
    }
    for i in 0..interner.role_count() {
        let name = sroiq_syntax::RoleName::from_raw(i as u32);
        if let Some(s) = interner.resolve_role(name) {
            let _ = writeln!(out, "Declaration(ObjectProperty(<{s}>))");
        }
    }
    for i in 0..interner.individual_count() {
        let name = sroiq_syntax::IndividualName::from_raw(i as u32);
        if !interner.is_anonymous_individual(name)
            && let Some(s) = interner.resolve_individual(name)
        {
            let _ = writeln!(out, "Declaration(NamedIndividual(<{s}>))");
        }
    }
}

/// Emit a single axiom as one OFN line. Returns the empty string for
/// axioms the emitter doesn't (yet) handle.
pub fn emit_axiom(axiom: &Axiom, interner: &Interner) -> String {
    let mut out = String::new();
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => {
            let _ = write!(
                out,
                "SubClassOf({} {})",
                emit_concept(lhs, interner),
                emit_concept(rhs, interner)
            );
        }
        Axiom::EquivalentClasses(parts) => {
            out.push_str("EquivalentClasses(");
            join_concepts(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::DisjointClasses(parts) => {
            out.push_str("DisjointClasses(");
            join_concepts(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::SubObjectPropertyOf(sub, sup) => {
            let sub_str = match sub {
                SubRoleExpression::Role(r) => emit_role(*r, interner),
                SubRoleExpression::Chain(rs) => {
                    let mut s = String::from("ObjectPropertyChain(");
                    let mut first = true;
                    for r in rs {
                        if !first {
                            s.push(' ');
                        }
                        s.push_str(&emit_role(*r, interner));
                        first = false;
                    }
                    s.push(')');
                    s
                }
            };
            let _ = write!(
                out,
                "SubObjectPropertyOf({} {})",
                sub_str,
                emit_role(*sup, interner)
            );
        }
        Axiom::EquivalentObjectProperties(parts) => {
            out.push_str("EquivalentObjectProperties(");
            join_roles(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::DisjointObjectProperties(parts) => {
            out.push_str("DisjointObjectProperties(");
            join_roles(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::InverseObjectProperties(r, s) => {
            let _ = write!(
                out,
                "InverseObjectProperties({} {})",
                emit_role(*r, interner),
                emit_role(*s, interner)
            );
        }
        Axiom::ObjectPropertyDomain(r, c) => {
            let _ = write!(
                out,
                "ObjectPropertyDomain({} {})",
                emit_role(*r, interner),
                emit_concept(c, interner)
            );
        }
        Axiom::ObjectPropertyRange(r, c) => {
            let _ = write!(
                out,
                "ObjectPropertyRange({} {})",
                emit_role(*r, interner),
                emit_concept(c, interner)
            );
        }
        Axiom::FunctionalObjectProperty(r) => {
            let _ = write!(out, "FunctionalObjectProperty({})", emit_role(*r, interner));
        }
        Axiom::InverseFunctionalObjectProperty(r) => {
            let _ = write!(
                out,
                "InverseFunctionalObjectProperty({})",
                emit_role(*r, interner)
            );
        }
        Axiom::ReflexiveObjectProperty(r) => {
            let _ = write!(out, "ReflexiveObjectProperty({})", emit_role(*r, interner));
        }
        Axiom::IrreflexiveObjectProperty(r) => {
            let _ = write!(
                out,
                "IrreflexiveObjectProperty({})",
                emit_role(*r, interner)
            );
        }
        Axiom::SymmetricObjectProperty(r) => {
            let _ = write!(out, "SymmetricObjectProperty({})", emit_role(*r, interner));
        }
        Axiom::AsymmetricObjectProperty(r) => {
            let _ = write!(out, "AsymmetricObjectProperty({})", emit_role(*r, interner));
        }
        Axiom::TransitiveObjectProperty(r) => {
            let _ = write!(out, "TransitiveObjectProperty({})", emit_role(*r, interner));
        }
        Axiom::ClassAssertion(c, ind) => {
            let _ = write!(
                out,
                "ClassAssertion({} {})",
                emit_concept(c, interner),
                emit_individual(*ind, interner)
            );
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => {
            let _ = write!(
                out,
                "ObjectPropertyAssertion({} {} {})",
                emit_role(*r, interner),
                emit_individual(*a, interner),
                emit_individual(*b, interner)
            );
        }
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
            let _ = write!(
                out,
                "NegativeObjectPropertyAssertion({} {} {})",
                emit_role(*r, interner),
                emit_individual(*a, interner),
                emit_individual(*b, interner)
            );
        }
        Axiom::SameIndividual(parts) => {
            out.push_str("SameIndividual(");
            join_individuals(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::DifferentIndividuals(parts) => {
            out.push_str("DifferentIndividuals(");
            join_individuals(parts, interner, &mut out);
            out.push(')');
        }
        // Phase 9 follow-up — structural data-property axioms now
        // emit (parser supports them as of the same chunk). Literal-
        // bearing variants still skip until literal lexing lands.
        Axiom::FunctionalDataProperty(p) => {
            let _ = write!(
                out,
                "FunctionalDataProperty({})",
                emit_data_property(*p, interner)
            );
        }
        Axiom::SubDataPropertyOf(sub, sup) => {
            let _ = write!(
                out,
                "SubDataPropertyOf({} {})",
                emit_data_property(*sub, interner),
                emit_data_property(*sup, interner)
            );
        }
        Axiom::EquivalentDataProperties(parts) => {
            out.push_str("EquivalentDataProperties(");
            join_data_properties(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::DisjointDataProperties(parts) => {
            out.push_str("DisjointDataProperties(");
            join_data_properties(parts, interner, &mut out);
            out.push(')');
        }
        Axiom::DataPropertyDomain(p, c) => {
            let _ = write!(
                out,
                "DataPropertyDomain({} {})",
                emit_data_property(*p, interner),
                emit_concept(c, interner)
            );
        }
        // Phase 9 chunk 2 — typed-literal data-property axioms.
        Axiom::DataPropertyAssertion(p, ind, lit) => {
            let _ = write!(
                out,
                "DataPropertyAssertion({} {} {})",
                emit_data_property(*p, interner),
                emit_individual(*ind, interner),
                emit_literal(lit)
            );
        }
        Axiom::NegativeDataPropertyAssertion(p, ind, lit) => {
            let _ = write!(
                out,
                "NegativeDataPropertyAssertion({} {} {})",
                emit_data_property(*p, interner),
                emit_individual(*ind, interner),
                emit_literal(lit)
            );
        }
        Axiom::DataPropertyRange(p, dr) => {
            let _ = write!(
                out,
                "DataPropertyRange({} {})",
                emit_data_property(*p, interner),
                emit_data_range(dr)
            );
        }
        Axiom::DatatypeDefinition(dt, dr) => {
            let _ = write!(
                out,
                "DatatypeDefinition(<{}> {})",
                dt.iri(),
                emit_data_range(dr)
            );
        }
        Axiom::HasKey(class, roles, data_props) => {
            // OFN: HasKey(C ( OPE* ) ( DPE* )) — the parser groups
            // OPEs and DPEs into separate parenthesised lists.
            let mut s = String::from("HasKey(");
            s.push_str(&emit_concept(class, interner));
            s.push_str(" (");
            for r in roles {
                s.push(' ');
                s.push_str(&emit_role(*r, interner));
            }
            s.push_str(") (");
            for p in data_props {
                s.push(' ');
                s.push_str(&emit_data_property(*p, interner));
            }
            s.push(')');
            s.push(')');
            out.push_str(&s);
        }
        Axiom::DlSafeRule(rule) => {
            out.push_str("DLSafeRule(Body(");
            for atom in &rule.body {
                out.push_str(&emit_rule_atom(atom, interner));
                out.push(' ');
            }
            if !rule.body.is_empty() {
                out.pop();
            }
            out.push_str(")Head(");
            for atom in &rule.head {
                out.push_str(&emit_rule_atom(atom, interner));
                out.push(' ');
            }
            if !rule.head.is_empty() {
                out.pop();
            }
            out.push_str("))");
        }
    }
    out
}

fn emit_rule_atom(atom: &sroiq_syntax::Atom, interner: &Interner) -> String {
    use sroiq_syntax::{Atom, Term};
    let term = |term: Term| match term {
        Term::Var(var) => format!("Variable(<urn:sroiq:rule-variable:{var}>)"),
        Term::Ind(individual) => interner
            .resolve_individual(individual)
            .map(|iri| format!("<{iri}>"))
            .unwrap_or_else(|| "<urn:sroiq:missing-individual>".to_owned()),
        Term::Literal(_) => "<urn:sroiq:unsupported-rule-literal>".to_owned(),
    };
    match atom {
        Atom::Concept {
            c,
            polarity: sroiq_syntax::Polarity::Pos,
            x,
        } => format!(
            "ClassAtom(<{}> {})",
            interner
                .resolve_concept(*c)
                .unwrap_or("urn:sroiq:missing-class"),
            term(*x)
        ),
        Atom::Role { r, x, y } => format!(
            "ObjectPropertyAtom({} {} {})",
            emit_role(*r, interner),
            term(*x),
            term(*y)
        ),
        _ => "UnsupportedRuleAtom()".to_owned(),
    }
}

fn emit_data_range(dr: &sroiq_syntax::datatype::DataRange) -> String {
    use sroiq_syntax::datatype::DataRange;
    match dr {
        DataRange::Datatype(dt) => format!("<{}>", dt.iri()),
        DataRange::Restriction { base, facets } if facets.is_empty() => {
            format!("<{}>", base.iri())
        }
        DataRange::Intersection(parts) if parts.is_empty() => {
            "<http://www.w3.org/2000/01/rdf-schema#Literal>".into()
        }
        DataRange::Union(parts) if parts.is_empty() => {
            "DataComplementOf(<http://www.w3.org/2000/01/rdf-schema#Literal>)".into()
        }
        DataRange::OneOf(lits) if lits.is_empty() => {
            "DataComplementOf(<http://www.w3.org/2000/01/rdf-schema#Literal>)".into()
        }
        DataRange::Intersection(parts) | DataRange::Union(parts) if parts.len() == 1 => {
            emit_data_range(&parts[0])
        }
        DataRange::Restriction { base, facets } => {
            let mut s = format!("DatatypeRestriction(<{}>", base.iri());
            for (facet, value) in facets {
                s.push(' ');
                s.push_str(&format!("<{}>", facet.iri()));
                s.push(' ');
                s.push_str(&emit_literal(value));
            }
            s.push(')');
            s
        }
        DataRange::Intersection(parts) => {
            let mut s = String::from("DataIntersectionOf(");
            let mut first = true;
            for p in parts {
                if !first {
                    s.push(' ');
                }
                s.push_str(&emit_data_range(p));
                first = false;
            }
            s.push(')');
            s
        }
        DataRange::Union(parts) => {
            let mut s = String::from("DataUnionOf(");
            let mut first = true;
            for p in parts {
                if !first {
                    s.push(' ');
                }
                s.push_str(&emit_data_range(p));
                first = false;
            }
            s.push(')');
            s
        }
        DataRange::Complement(inner) => format!("DataComplementOf({})", emit_data_range(inner)),
        DataRange::OneOf(lits) => {
            let mut s = String::from("DataOneOf(");
            let mut first = true;
            for lit in lits {
                if !first {
                    s.push(' ');
                }
                s.push_str(&emit_literal(lit));
                first = false;
            }
            s.push(')');
            s
        }
    }
}

/// Emit a literal in OFN form, retaining an available language tag.
/// xsd:string-typed plain literals can omit the `^^<...>` suffix per
/// the OFN spec, but we always emit it to make the round-trip
/// deterministic regardless of parser-side defaults. Tagged literals use `@tag`.
fn emit_literal(lit: &sroiq_syntax::datatype::Literal) -> String {
    let escaped: String = lit
        .lexical
        .chars()
        .flat_map(|c| match c {
            '"' => "\\\"".chars().collect::<Vec<_>>(),
            '\\' => "\\\\".chars().collect(),
            other => vec![other],
        })
        .collect();
    if let Some(lang) = &lit.lang {
        format!("\"{escaped}\"@{lang}")
    } else {
        format!("\"{escaped}\"^^<{}>", lit.datatype.iri())
    }
}

fn join_data_properties(parts: &[DataPropertyName], interner: &Interner, out: &mut String) {
    let mut first = true;
    for p in parts {
        if !first {
            out.push(' ');
        }
        out.push_str(&emit_data_property(*p, interner));
        first = false;
    }
}

fn emit_data_property(p: DataPropertyName, interner: &Interner) -> String {
    // The interner exposes `concept_count` / `role_count` /
    // `individual_count` directly but not a public resolver for
    // data-property names (only the count). For round-trip we look
    // up via the interner's data-property resolver if available.
    // Fall back to a synthesised IRI if the resolver is absent.
    if let Some(s) = resolve_data_property_name(p, interner) {
        format!("<{s}>")
    } else {
        format!("<__sroiq:dp:{}>", p.as_u32())
    }
}

fn resolve_data_property_name(p: DataPropertyName, interner: &Interner) -> Option<&str> {
    interner.resolve_data_property(p)
}

fn join_concepts(parts: &[Concept], interner: &Interner, out: &mut String) {
    let mut first = true;
    for p in parts {
        if !first {
            out.push(' ');
        }
        out.push_str(&emit_concept(p, interner));
        first = false;
    }
}

fn join_roles(parts: &[Role], interner: &Interner, out: &mut String) {
    let mut first = true;
    for r in parts {
        if !first {
            out.push(' ');
        }
        out.push_str(&emit_role(*r, interner));
        first = false;
    }
}

fn join_individuals(parts: &[IndividualName], interner: &Interner, out: &mut String) {
    let mut first = true;
    for ind in parts {
        if !first {
            out.push(' ');
        }
        out.push_str(&emit_individual(*ind, interner));
        first = false;
    }
}

/// Emit a class expression. Recursive; produces OFN syntax matching
/// what [`crate::ofn::parse`] expects.
pub fn emit_concept(c: &Concept, interner: &Interner) -> String {
    let mut out = String::new();
    match c {
        Concept::Top => out.push_str("owl:Thing"),
        Concept::Bottom => out.push_str("owl:Nothing"),
        Concept::Named(n) => {
            let _ = write!(
                out,
                "<{}>",
                interner.resolve_concept(*n).unwrap_or("<unknown>")
            );
        }
        Concept::Nominal(o) => {
            let _ = write!(out, "ObjectOneOf({})", emit_individual(*o, interner));
        }
        Concept::Not(inner) => {
            let _ = write!(out, "ObjectComplementOf({})", emit_concept(inner, interner));
        }
        Concept::And(parts) if parts.is_empty() => out.push_str("owl:Thing"),
        Concept::Or(parts) if parts.is_empty() => out.push_str("owl:Nothing"),
        Concept::And(parts) | Concept::Or(parts) if parts.len() == 1 => {
            out.push_str(&emit_concept(&parts[0], interner));
        }
        Concept::And(parts) => {
            out.push_str("ObjectIntersectionOf(");
            join_concepts(parts, interner, &mut out);
            out.push(')');
        }
        Concept::Or(parts) => {
            out.push_str("ObjectUnionOf(");
            join_concepts(parts, interner, &mut out);
            out.push(')');
        }
        Concept::Exists(r, inner) => {
            let _ = write!(
                out,
                "ObjectSomeValuesFrom({} {})",
                emit_role(*r, interner),
                emit_concept(inner, interner)
            );
        }
        Concept::Forall(r, inner) => {
            let _ = write!(
                out,
                "ObjectAllValuesFrom({} {})",
                emit_role(*r, interner),
                emit_concept(inner, interner)
            );
        }
        Concept::AtLeast(n, r, inner) => {
            let _ = write!(
                out,
                "ObjectMinCardinality({n} {} {})",
                emit_role(*r, interner),
                emit_concept(inner, interner)
            );
        }
        Concept::AtMost(n, r, inner) => {
            let _ = write!(
                out,
                "ObjectMaxCardinality({n} {} {})",
                emit_role(*r, interner),
                emit_concept(inner, interner)
            );
        }
        Concept::HasSelf(r) => {
            let _ = write!(out, "ObjectHasSelf({})", emit_role(*r, interner));
        }
        // Datatype-bearing concepts. The OFN parser handles all of
        // these (Phase 10 chunks 1+). Emit faithfully so round-trip
        // through OFN preserves the axiom.
        Concept::DataSomeValuesFrom(p, dr) => {
            let _ = write!(
                out,
                "DataSomeValuesFrom({} {})",
                emit_data_property(*p, interner),
                emit_data_range(dr)
            );
        }
        Concept::DataAllValuesFrom(p, dr) => {
            let _ = write!(
                out,
                "DataAllValuesFrom({} {})",
                emit_data_property(*p, interner),
                emit_data_range(dr)
            );
        }
        Concept::DataHasValue(p, lit) => {
            let _ = write!(
                out,
                "DataHasValue({} {})",
                emit_data_property(*p, interner),
                emit_literal(lit)
            );
        }
        Concept::DataMinCardinality(n, p, dr) => {
            let _ = write!(
                out,
                "DataMinCardinality({n} {} {})",
                emit_data_property(*p, interner),
                emit_data_range(dr)
            );
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            let _ = write!(
                out,
                "DataMaxCardinality({n} {} {})",
                emit_data_property(*p, interner),
                emit_data_range(dr)
            );
        }
    }
    out
}

fn emit_role(r: Role, interner: &Interner) -> String {
    match r {
        Role::Atomic(rn) => format!("<{}>", interner.resolve_role(rn).unwrap_or("<unknown>")),
        Role::Inverse(rn) => format!(
            "ObjectInverseOf(<{}>)",
            interner.resolve_role(rn).unwrap_or("<unknown>")
        ),
        Role::Top => String::from("owl:topObjectProperty"),
    }
}

fn emit_individual(ind: IndividualName, interner: &Interner) -> String {
    if interner.is_anonymous_individual(ind) {
        return format!(
            "AnonymousIndividual(_:{})",
            anonymous_node_id(ind, interner)
        );
    }
    format!(
        "<{}>",
        interner.resolve_individual(ind).unwrap_or("<unknown>")
    )
}

/// Return a legal, deterministic blank-node label for OFN output. Source
/// labels are retained when they fit the compact identifier grammar; labels
/// minted internally (which may contain `:`) fall back to the stable interner
/// index. Blank-node labels are document-local, so this preserves semantics
/// without leaking an invalid identifier to downstream OWL tools.
fn anonymous_node_id(ind: IndividualName, interner: &Interner) -> String {
    let raw = interner.resolve_individual(ind).unwrap_or("");
    let label = raw.strip_prefix("_:").unwrap_or(raw);
    let mut chars = label.chars();
    let valid = chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'));
    if valid {
        label.to_owned()
    } else {
        format!("b{}", ind.as_u32())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{ConceptName, RoleName};

    fn intern_concept(o: &mut Ontology, s: &str) -> ConceptName {
        o.interner_mut().intern_concept(s)
    }
    fn intern_role(o: &mut Ontology, s: &str) -> RoleName {
        o.interner_mut().intern_role(s)
    }
    fn intern_ind(o: &mut Ontology, s: &str) -> IndividualName {
        o.interner_mut().intern_individual(s)
    }

    #[test]
    fn roundtrip_subclassof_named() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emitted output must reparse");
        let a2 = parsed.interner().get_concept("A").unwrap();
        let b2 = parsed.interner().get_concept("B").unwrap();
        let parsed_axioms: Vec<_> = parsed.axioms().map(|(_, a)| a.clone()).collect();
        assert!(parsed_axioms.contains(&Axiom::SubClassOf(Concept::named(a2), Concept::named(b2))));
    }

    #[test]
    fn anonymous_individuals_emit_without_declarations_and_roundtrip_identity() {
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "http://x.org/Person");
        let knows = intern_role(&mut o, "http://x.org/knows");
        let blank = o
            .interner_mut()
            .intern_anonymous_individual_with_label("b0");
        // A named IRI may have the same spelling as a blank label without
        // becoming the same semantic individual.
        let named = intern_ind(&mut o, "b0");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), blank));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(knows),
            blank,
            named,
        ));

        let text = emit(&o);
        assert!(text.contains("AnonymousIndividual(_:b0)"));
        assert!(!text.contains("Declaration(NamedIndividual(_:b0))"));
        let parsed = crate::ofn::parse(&text).expect("anonymous OFN must reparse");
        let parsed_axioms: Vec<_> = parsed.axioms().map(|(_, axiom)| axiom).collect();
        let parsed_blank = match parsed_axioms[0] {
            Axiom::ClassAssertion(_, individual) => *individual,
            other => panic!("unexpected first axiom: {other:?}"),
        };
        let (subject, object) = match parsed_axioms[1] {
            Axiom::ObjectPropertyAssertion(_, subject, object) => (*subject, *object),
            other => panic!("unexpected second axiom: {other:?}"),
        };
        assert_eq!(parsed_blank, subject, "repeated blank label must be shared");
        assert!(parsed.interner().is_anonymous_individual(parsed_blank));
        assert!(!parsed.interner().is_anonymous_individual(object));
        assert_eq!(parsed.interner().resolve_individual(object), Some("b0"));
    }

    #[test]
    fn roundtrip_class_assertion() {
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let alice = intern_ind(&mut o, "alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emitted output must reparse");
        let person2 = parsed
            .interner()
            .get_concept("Person")
            .expect("Person must round-trip");
        let alice2 = parsed
            .interner()
            .get_individual("alice")
            .expect("alice must round-trip");
        let parsed_axioms: Vec<_> = parsed.axioms().map(|(_, a)| a.clone()).collect();
        assert!(parsed_axioms.contains(&Axiom::ClassAssertion(Concept::named(person2), alice2)));
    }

    #[test]
    fn roundtrip_disjoint_classes() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
            Concept::named(c),
        ]));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emitted output must reparse");
        let kinds: Vec<_> = parsed.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"DisjointClasses"));
    }

    #[test]
    fn roundtrip_existentials_and_intersections() {
        // SubClassOf(NamedPizza ObjectIntersectionOf(Pizza ObjectSomeValuesFrom(hasTopping CheeseTopping)))
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let named_pizza = intern_concept(&mut o, "NamedPizza");
        let cheese = intern_concept(&mut o, "CheeseTopping");
        let has_topping = intern_role(&mut o, "hasTopping");
        let body = Concept::named(named_pizza);
        let head = Concept::and([
            Concept::named(pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
        ]);
        o.add_axiom(Axiom::SubClassOf(body, head));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emitted output must reparse");
        let kinds: Vec<_> = parsed.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"SubClassOf"));
    }

    #[test]
    fn roundtrip_data_property_range_with_facet_restriction() {
        use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
        let mut o = Ontology::new();
        let age = o.interner_mut().intern_data_property("age");
        o.add_axiom(Axiom::DataPropertyRange(
            age,
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![
                    (Facet::MinInclusive, Literal::int_literal("0")),
                    (Facet::MaxInclusive, Literal::int_literal("150")),
                ],
            },
        ));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emit must reparse");
        let (_, axiom) = parsed.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyRange(_, DataRange::Restriction { base, facets }) => {
                assert!(matches!(base, Datatype::Integer));
                assert_eq!(facets.len(), 2);
            }
            other => panic!("expected DataPropertyRange/Restriction, got {other:?}"),
        }
    }

    #[test]
    fn roundtrip_datatype_definition() {
        use sroiq_syntax::datatype::{DataRange, Datatype};
        let mut o = Ontology::new();
        o.add_axiom(Axiom::DatatypeDefinition(
            Datatype::Custom("http://x.org/AgeRange".to_string()),
            DataRange::Datatype(Datatype::Integer),
        ));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emit must reparse");
        let kinds: Vec<_> = parsed.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"DatatypeDefinition"));
    }

    #[test]
    fn roundtrip_data_property_assertion_with_typed_literal() {
        let mut o = Ontology::new();
        let age = o.interner_mut().intern_data_property("age");
        let alice = intern_ind(&mut o, "alice");
        o.add_axiom(Axiom::DataPropertyAssertion(
            age,
            alice,
            sroiq_syntax::datatype::Literal::int_literal("42"),
        ));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emit must reparse");
        let (_, axiom) = parsed.axioms().next().unwrap();
        match axiom {
            Axiom::DataPropertyAssertion(_, _, lit) => {
                assert_eq!(lit.lexical, "42");
                assert!(matches!(
                    lit.datatype,
                    sroiq_syntax::datatype::Datatype::Integer
                ));
            }
            other => panic!("expected DataPropertyAssertion, got {other:?}"),
        }
    }

    #[test]
    fn roundtrip_negative_data_property_assertion() {
        let mut o = Ontology::new();
        let age = o.interner_mut().intern_data_property("age");
        let alice = intern_ind(&mut o, "alice");
        o.add_axiom(Axiom::NegativeDataPropertyAssertion(
            age,
            alice,
            sroiq_syntax::datatype::Literal::int_literal("99"),
        ));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emit must reparse");
        let kinds: Vec<_> = parsed.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"NegativeDataPropertyAssertion"));
    }

    #[test]
    fn roundtrip_structural_data_property_axioms() {
        // Phase 9 follow-up: FunctionalDataProperty,
        // SubDataPropertyOf, Equivalent/DisjointDataProperties,
        // DataPropertyDomain — no literal value parsing required.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let age = o.interner_mut().intern_data_property("age");
        let years = o.interner_mut().intern_data_property("years");
        let height = o.interner_mut().intern_data_property("height");
        o.add_axiom(Axiom::FunctionalDataProperty(age));
        o.add_axiom(Axiom::SubDataPropertyOf(age, years));
        o.add_axiom(Axiom::EquivalentDataProperties(vec![age, years]));
        o.add_axiom(Axiom::DisjointDataProperties(vec![age, height]));
        o.add_axiom(Axiom::DataPropertyDomain(age, Concept::named(person)));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emitted output must reparse");
        let kinds: Vec<_> = parsed.axioms().map(|(_, a)| a.kind()).collect();
        for expected in &[
            "FunctionalDataProperty",
            "SubDataPropertyOf",
            "EquivalentDataProperties",
            "DisjointDataProperties",
            "DataPropertyDomain",
        ] {
            assert!(
                kinds.contains(expected),
                "{expected} must round-trip; got {kinds:?}"
            );
        }
    }

    #[test]
    fn roundtrip_role_characteristics() {
        let mut o = Ontology::new();
        let r = intern_role(&mut o, "R");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        let text = emit(&o);
        let parsed = crate::ofn::parse(&text).expect("emitted output must reparse");
        let kinds: Vec<_> = parsed.axioms().map(|(_, a)| a.kind()).collect();
        for expected in &[
            "FunctionalObjectProperty",
            "InverseFunctionalObjectProperty",
            "ReflexiveObjectProperty",
            "IrreflexiveObjectProperty",
            "SymmetricObjectProperty",
            "AsymmetricObjectProperty",
            "TransitiveObjectProperty",
        ] {
            assert!(
                kinds.contains(expected),
                "{expected} must round-trip; got {kinds:?}"
            );
        }
    }

    #[test]
    fn dl_safe_rule_round_trips_through_ofn() {
        let source = r#"Ontology(
            DLSafeRule(
                Body(
                    ClassAtom(<urn:ex:A> Variable(<urn:ex:x>))
                    ObjectPropertyAtom(<urn:ex:r> Variable(<urn:ex:x>) <urn:ex:alice>)
                )
                Head(
                    ClassAtom(<urn:ex:B> Variable(<urn:ex:x>))
                    ObjectPropertyAtom(<urn:ex:s> Variable(<urn:ex:x>) <urn:ex:alice>)
                )
            )
        )"#;
        let original = crate::ofn::parse(source).expect("rule OFN must parse");
        let emitted = emit(&original);
        assert!(emitted.contains("DLSafeRule(Body("), "{emitted}");
        let reparsed = crate::ofn::parse(&emitted).expect("emitted rule OFN must reparse");
        let rule = reparsed
            .axioms()
            .find_map(|(_, axiom)| match axiom {
                Axiom::DlSafeRule(rule) => Some(rule),
                _ => None,
            })
            .expect("rule must survive the round trip");
        assert_eq!(rule.num_vars, 1);
        assert_eq!(rule.body.len(), 2);
        assert_eq!(rule.head.len(), 2);
    }

    #[test]
    fn emit_pizza_toy_corpus_roundtrips() {
        // Larger fixture: read an existing corpus file, parse, emit,
        // re-parse, verify axiom-count parity.
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/pizza-toy/ontology.ofn");
        let text = std::fs::read_to_string(&path).expect("pizza-toy fixture must be readable");
        let original = crate::ofn::parse(&text).expect("pizza-toy must parse");
        let emitted = emit(&original);
        let reparsed = crate::ofn::parse(&emitted).expect("emitted output must reparse");
        assert_eq!(
            original.len(),
            reparsed.len(),
            "axiom count must round-trip"
        );
    }

    #[test]
    fn emit_pizza_corpus_roundtrips() {
        // Full Pizza fixture: 94 axioms with disjointness, exists,
        // intersection, equivalence — exercises every emit path the
        // pizza-toy fixture skips.
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/pizza/ontology.ofn");
        let text = std::fs::read_to_string(&path).expect("pizza fixture must be readable");
        let original = crate::ofn::parse(&text).expect("pizza must parse");
        let emitted = emit(&original);
        let reparsed = crate::ofn::parse(&emitted).expect("emitted pizza output must reparse");
        assert_eq!(
            original.len(),
            reparsed.len(),
            "pizza axiom count must round-trip"
        );
    }

    #[test]
    fn emit_alc_toy_corpus_roundtrips() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/alc-toy/ontology.ofn");
        let text = std::fs::read_to_string(&path).expect("alc-toy fixture must be readable");
        let original = crate::ofn::parse(&text).expect("alc-toy must parse");
        let emitted = emit(&original);
        let reparsed = crate::ofn::parse(&emitted).expect("emitted alc-toy output must reparse");
        assert_eq!(
            original.len(),
            reparsed.len(),
            "alc-toy axiom count must round-trip"
        );
    }

    #[test]
    fn has_key_round_trips_through_ofn() {
        let text = "Prefix(:=<http://x.org/>)
Ontology(
Declaration(DataProperty(:ssn))
HasKey(:Person ( :hasPassport :hasNationalId ) ( :ssn ))
)";
        let o = crate::ofn::parse(text).expect("HasKey OFN must parse");
        let emitted = emit(&o);
        assert!(emitted.contains("HasKey("), "emitted: {emitted}");
        let reparsed = crate::ofn::parse(&emitted).expect("emitted HasKey OFN must reparse");
        let key_count = |o: &Ontology| {
            o.axioms()
                .filter(|(_, a)| matches!(a, Axiom::HasKey(..)))
                .count()
        };
        assert_eq!(key_count(&o), 1);
        assert_eq!(key_count(&reparsed), 1);
    }

    #[test]
    fn emit_existentials_toy_corpus_roundtrips() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/existentials-toy/ontology.ofn");
        let text =
            std::fs::read_to_string(&path).expect("existentials-toy fixture must be readable");
        let original = crate::ofn::parse(&text).expect("existentials-toy must parse");
        let emitted = emit(&original);
        let reparsed =
            crate::ofn::parse(&emitted).expect("emitted existentials-toy output must reparse");
        assert_eq!(
            original.len(),
            reparsed.len(),
            "existentials-toy axiom count must round-trip"
        );
    }
}
