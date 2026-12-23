//! OWL/XML serialiser (Phase 9 close-out).
//!
//! Emits the OWL 2 XML serialisation specified at
//! <https://www.w3.org/TR/owl2-xml-serialization/>. The output is
//! consumable by HermiT, Pellet, and the OWL API.
//!
//! Coverage mirrors [`crate::emit`] (the OFN emitter): every axiom
//! shape and class expression that round-trips through OFN is
//! supported here. Datatype-bearing axioms / class expressions are
//! emitted; annotation axioms are skipped (matches the OFN parser's
//! treatment).
//!
//! # Output style
//!
//! - One XML element per axiom; one element per class /
//!   property / individual reference.
//! - IRIs are written as `IRI="..."` attributes on the leaf elements
//!   (`<Class>`, `<ObjectProperty>`, `<NamedIndividual>`, etc.).
//! - No prefix compaction — full IRIs throughout. The W3C
//!   serialisation accepts this; readers can expand prefixes
//!   themselves.
//! - Pretty-printed with two-space indentation for readability.
//! - Anonymous individuals use `<AnonymousIndividual nodeID="..."/>` and
//!   are never emitted as named declarations.
//!
//! # Example
//!
//! ```no_run
//! use sroiq_io::xml::emit_owlxml;
//! let ontology = sroiq_syntax::Ontology::new();
//! let xml = emit_owlxml(&ontology);
//! assert!(xml.contains("<Ontology"));
//! ```

use sroiq_syntax::{
    Axiom, Concept, DataPropertyName, IndividualName, Interner, Ontology, Role, SubRoleExpression,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Emit `ontology` as an OWL/XML document.
pub fn emit_owlxml(ontology: &Ontology) -> String {
    let mut out = String::new();
    out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    out.push_str("<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\">\n");

    emit_declarations(ontology, &mut out);

    for (_, axiom) in ontology.axioms() {
        emit_axiom(axiom, ontology.interner(), &mut out);
    }

    out.push_str("</Ontology>\n");
    out
}

fn emit_declarations(ontology: &Ontology, out: &mut String) {
    let interner = ontology.interner();
    for i in 0..interner.concept_count() {
        let name = sroiq_syntax::ConceptName::from_raw(i as u32);
        if let Some(s) = interner.resolve_concept(name) {
            let _ = writeln!(
                out,
                "  <Declaration><Class IRI=\"{}\"/></Declaration>",
                escape(s)
            );
        }
    }
    for i in 0..interner.role_count() {
        let name = sroiq_syntax::RoleName::from_raw(i as u32);
        if let Some(s) = interner.resolve_role(name) {
            let _ = writeln!(
                out,
                "  <Declaration><ObjectProperty IRI=\"{}\"/></Declaration>",
                escape(s)
            );
        }
    }
    for i in 0..interner.individual_count() {
        let name = sroiq_syntax::IndividualName::from_raw(i as u32);
        if !interner.is_anonymous_individual(name)
            && let Some(s) = interner.resolve_individual(name)
        {
            let _ = writeln!(
                out,
                "  <Declaration><NamedIndividual IRI=\"{}\"/></Declaration>",
                escape(s)
            );
        }
    }
    for i in 0..interner.data_property_count() {
        let name = DataPropertyName::from_raw(i as u32);
        if let Some(s) = interner.resolve_data_property(name) {
            let _ = writeln!(
                out,
                "  <Declaration><DataProperty IRI=\"{}\"/></Declaration>",
                escape(s)
            );
        }
    }
}

fn emit_axiom(axiom: &Axiom, interner: &Interner, out: &mut String) {
    match axiom {
        Axiom::SubClassOf(sub, sup) => {
            out.push_str("  <SubClassOf>\n");
            emit_concept(sub, interner, 4, out);
            emit_concept(sup, interner, 4, out);
            out.push_str("  </SubClassOf>\n");
        }
        Axiom::EquivalentClasses(parts) => {
            out.push_str("  <EquivalentClasses>\n");
            for c in parts {
                emit_concept(c, interner, 4, out);
            }
            out.push_str("  </EquivalentClasses>\n");
        }
        Axiom::DisjointClasses(parts) => {
            out.push_str("  <DisjointClasses>\n");
            for c in parts {
                emit_concept(c, interner, 4, out);
            }
            out.push_str("  </DisjointClasses>\n");
        }
        Axiom::SubObjectPropertyOf(sub, sup) => {
            out.push_str("  <SubObjectPropertyOf>\n");
            emit_sub_role(sub, interner, 4, out);
            emit_role(*sup, interner, 4, out);
            out.push_str("  </SubObjectPropertyOf>\n");
        }
        Axiom::EquivalentObjectProperties(rs) => {
            out.push_str("  <EquivalentObjectProperties>\n");
            for r in rs {
                emit_role(*r, interner, 4, out);
            }
            out.push_str("  </EquivalentObjectProperties>\n");
        }
        Axiom::DisjointObjectProperties(rs) => {
            out.push_str("  <DisjointObjectProperties>\n");
            for r in rs {
                emit_role(*r, interner, 4, out);
            }
            out.push_str("  </DisjointObjectProperties>\n");
        }
        Axiom::InverseObjectProperties(a, b) => {
            out.push_str("  <InverseObjectProperties>\n");
            emit_role(*a, interner, 4, out);
            emit_role(*b, interner, 4, out);
            out.push_str("  </InverseObjectProperties>\n");
        }
        Axiom::ObjectPropertyDomain(r, c) => {
            out.push_str("  <ObjectPropertyDomain>\n");
            emit_role(*r, interner, 4, out);
            emit_concept(c, interner, 4, out);
            out.push_str("  </ObjectPropertyDomain>\n");
        }
        Axiom::ObjectPropertyRange(r, c) => {
            out.push_str("  <ObjectPropertyRange>\n");
            emit_role(*r, interner, 4, out);
            emit_concept(c, interner, 4, out);
            out.push_str("  </ObjectPropertyRange>\n");
        }
        Axiom::FunctionalObjectProperty(r) => {
            out.push_str("  <FunctionalObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </FunctionalObjectProperty>\n");
        }
        Axiom::InverseFunctionalObjectProperty(r) => {
            out.push_str("  <InverseFunctionalObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </InverseFunctionalObjectProperty>\n");
        }
        Axiom::ReflexiveObjectProperty(r) => {
            out.push_str("  <ReflexiveObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </ReflexiveObjectProperty>\n");
        }
        Axiom::IrreflexiveObjectProperty(r) => {
            out.push_str("  <IrreflexiveObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </IrreflexiveObjectProperty>\n");
        }
        Axiom::SymmetricObjectProperty(r) => {
            out.push_str("  <SymmetricObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </SymmetricObjectProperty>\n");
        }
        Axiom::AsymmetricObjectProperty(r) => {
            out.push_str("  <AsymmetricObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </AsymmetricObjectProperty>\n");
        }
        Axiom::TransitiveObjectProperty(r) => {
            out.push_str("  <TransitiveObjectProperty>\n");
            emit_role(*r, interner, 4, out);
            out.push_str("  </TransitiveObjectProperty>\n");
        }
        Axiom::ClassAssertion(c, ind) => {
            out.push_str("  <ClassAssertion>\n");
            emit_concept(c, interner, 4, out);
            emit_individual(*ind, interner, 4, out);
            out.push_str("  </ClassAssertion>\n");
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => {
            out.push_str("  <ObjectPropertyAssertion>\n");
            emit_role(*r, interner, 4, out);
            emit_individual(*a, interner, 4, out);
            emit_individual(*b, interner, 4, out);
            out.push_str("  </ObjectPropertyAssertion>\n");
        }
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
            out.push_str("  <NegativeObjectPropertyAssertion>\n");
            emit_role(*r, interner, 4, out);
            emit_individual(*a, interner, 4, out);
            emit_individual(*b, interner, 4, out);
            out.push_str("  </NegativeObjectPropertyAssertion>\n");
        }
        Axiom::SameIndividual(inds) => {
            out.push_str("  <SameIndividual>\n");
            for ind in inds {
                emit_individual(*ind, interner, 4, out);
            }
            out.push_str("  </SameIndividual>\n");
        }
        Axiom::DifferentIndividuals(inds) => {
            out.push_str("  <DifferentIndividuals>\n");
            for ind in inds {
                emit_individual(*ind, interner, 4, out);
            }
            out.push_str("  </DifferentIndividuals>\n");
        }
        Axiom::DataPropertyAssertion(p, a, v) => {
            out.push_str("  <DataPropertyAssertion>\n");
            emit_data_property(*p, interner, 4, out);
            emit_individual(*a, interner, 4, out);
            emit_literal(v, 4, out);
            out.push_str("  </DataPropertyAssertion>\n");
        }
        Axiom::NegativeDataPropertyAssertion(p, a, v) => {
            out.push_str("  <NegativeDataPropertyAssertion>\n");
            emit_data_property(*p, interner, 4, out);
            emit_individual(*a, interner, 4, out);
            emit_literal(v, 4, out);
            out.push_str("  </NegativeDataPropertyAssertion>\n");
        }
        Axiom::DataPropertyDomain(p, c) => {
            out.push_str("  <DataPropertyDomain>\n");
            emit_data_property(*p, interner, 4, out);
            emit_concept(c, interner, 4, out);
            out.push_str("  </DataPropertyDomain>\n");
        }
        Axiom::DataPropertyRange(p, dr) => {
            out.push_str("  <DataPropertyRange>\n");
            emit_data_property(*p, interner, 4, out);
            emit_data_range(dr, 4, out);
            out.push_str("  </DataPropertyRange>\n");
        }
        Axiom::FunctionalDataProperty(p) => {
            out.push_str("  <FunctionalDataProperty>\n");
            emit_data_property(*p, interner, 4, out);
            out.push_str("  </FunctionalDataProperty>\n");
        }
        Axiom::SubDataPropertyOf(sub, sup) => {
            out.push_str("  <SubDataPropertyOf>\n");
            emit_data_property(*sub, interner, 4, out);
            emit_data_property(*sup, interner, 4, out);
            out.push_str("  </SubDataPropertyOf>\n");
        }
        Axiom::EquivalentDataProperties(ps) => {
            out.push_str("  <EquivalentDataProperties>\n");
            for p in ps {
                emit_data_property(*p, interner, 4, out);
            }
            out.push_str("  </EquivalentDataProperties>\n");
        }
        Axiom::DisjointDataProperties(ps) => {
            out.push_str("  <DisjointDataProperties>\n");
            for p in ps {
                emit_data_property(*p, interner, 4, out);
            }
            out.push_str("  </DisjointDataProperties>\n");
        }
        Axiom::DatatypeDefinition(dt, dr) => {
            out.push_str("  <DatatypeDefinition>\n");
            let _ = writeln!(out, "    <Datatype IRI=\"{}\"/>", escape(dt.iri()));
            emit_data_range(dr, 4, out);
            out.push_str("  </DatatypeDefinition>\n");
        }
        Axiom::HasKey(class, roles, dprops) => {
            out.push_str("  <HasKey>\n");
            emit_concept(class, interner, 4, out);
            for r in roles {
                emit_role(*r, interner, 4, out);
            }
            for p in dprops {
                emit_data_property(*p, interner, 4, out);
            }
            out.push_str("  </HasKey>\n");
        }
        Axiom::DlSafeRule(rule) => {
            out.push_str("  <DLSafeRule>\n    <Body>\n");
            for atom in &rule.body {
                emit_rule_atom(atom, interner, 6, out);
            }
            out.push_str("    </Body>\n    <Head>\n");
            for atom in &rule.head {
                emit_rule_atom(atom, interner, 6, out);
            }
            out.push_str("    </Head>\n  </DLSafeRule>\n");
        }
    }
}

fn emit_rule_atom(atom: &sroiq_syntax::Atom, interner: &Interner, indent: usize, out: &mut String) {
    use sroiq_syntax::{Atom, Term};
    let pad = " ".repeat(indent);
    let emit_term = |term: Term, out: &mut String| match term {
        Term::Var(var) => {
            let _ = writeln!(
                out,
                "{pad}  <Variable IRI=\"urn:sroiq:rule-variable:{var}\"/>"
            );
        }
        Term::Ind(individual) => {
            let iri = interner
                .resolve_individual(individual)
                .unwrap_or("urn:sroiq:missing-individual");
            let _ = writeln!(out, "{pad}  <NamedIndividual IRI=\"{}\"/>", escape(iri));
        }
        Term::Literal(_) => unreachable!("literals are outside the supported DL-safe fragment"),
    };
    match atom {
        Atom::Concept {
            c,
            polarity: sroiq_syntax::Polarity::Pos,
            x,
        } => {
            out.push_str(&format!("{pad}<ClassAtom>\n"));
            let iri = interner
                .resolve_concept(*c)
                .unwrap_or("urn:sroiq:missing-class");
            let _ = writeln!(out, "{pad}  <Class IRI=\"{}\"/>", escape(iri));
            emit_term(*x, out);
            out.push_str(&format!("{pad}</ClassAtom>\n"));
        }
        Atom::Role { r, x, y } => {
            out.push_str(&format!("{pad}<ObjectPropertyAtom>\n"));
            emit_role(*r, interner, indent + 2, out);
            emit_term(*x, out);
            emit_term(*y, out);
            out.push_str(&format!("{pad}</ObjectPropertyAtom>\n"));
        }
        _ => unreachable!("atom is outside the supported DL-safe fragment"),
    }
}

fn emit_concept(c: &Concept, interner: &Interner, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match c {
        Concept::Top => {
            let _ = writeln!(
                out,
                "{pad}<Class IRI=\"http://www.w3.org/2002/07/owl#Thing\"/>"
            );
        }
        Concept::Bottom => {
            let _ = writeln!(
                out,
                "{pad}<Class IRI=\"http://www.w3.org/2002/07/owl#Nothing\"/>"
            );
        }
        Concept::Named(name) => {
            let s = interner.resolve_concept(*name).unwrap_or("?");
            let _ = writeln!(out, "{pad}<Class IRI=\"{}\"/>", escape(s));
        }
        Concept::Nominal(ind) => {
            let _ = writeln!(out, "{pad}<ObjectOneOf>");
            emit_individual(*ind, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectOneOf>");
        }
        Concept::Not(inner) => {
            let _ = writeln!(out, "{pad}<ObjectComplementOf>");
            emit_concept(inner, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectComplementOf>");
        }
        Concept::And(parts) => {
            let _ = writeln!(out, "{pad}<ObjectIntersectionOf>");
            for p in parts {
                emit_concept(p, interner, indent + 2, out);
            }
            let _ = writeln!(out, "{pad}</ObjectIntersectionOf>");
        }
        Concept::Or(parts) => {
            // Distinguish OneOf (only Nominal members) from UnionOf.
            let all_nominals =
                !parts.is_empty() && parts.iter().all(|p| matches!(p, Concept::Nominal(_)));
            if all_nominals {
                let _ = writeln!(out, "{pad}<ObjectOneOf>");
                for p in parts {
                    if let Concept::Nominal(ind) = p {
                        emit_individual(*ind, interner, indent + 2, out);
                    }
                }
                let _ = writeln!(out, "{pad}</ObjectOneOf>");
            } else {
                let _ = writeln!(out, "{pad}<ObjectUnionOf>");
                for p in parts {
                    emit_concept(p, interner, indent + 2, out);
                }
                let _ = writeln!(out, "{pad}</ObjectUnionOf>");
            }
        }
        Concept::Exists(r, inner) => {
            let _ = writeln!(out, "{pad}<ObjectSomeValuesFrom>");
            emit_role(*r, interner, indent + 2, out);
            emit_concept(inner, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectSomeValuesFrom>");
        }
        Concept::Forall(r, inner) => {
            let _ = writeln!(out, "{pad}<ObjectAllValuesFrom>");
            emit_role(*r, interner, indent + 2, out);
            emit_concept(inner, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectAllValuesFrom>");
        }
        Concept::AtLeast(n, r, inner) => {
            let _ = writeln!(out, "{pad}<ObjectMinCardinality cardinality=\"{n}\">");
            emit_role(*r, interner, indent + 2, out);
            emit_concept(inner, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectMinCardinality>");
        }
        Concept::AtMost(n, r, inner) => {
            let _ = writeln!(out, "{pad}<ObjectMaxCardinality cardinality=\"{n}\">");
            emit_role(*r, interner, indent + 2, out);
            emit_concept(inner, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectMaxCardinality>");
        }
        Concept::HasSelf(r) => {
            let _ = writeln!(out, "{pad}<ObjectHasSelf>");
            emit_role(*r, interner, indent + 2, out);
            let _ = writeln!(out, "{pad}</ObjectHasSelf>");
        }
        Concept::DataSomeValuesFrom(p, dr) => {
            let _ = writeln!(out, "{pad}<DataSomeValuesFrom>");
            emit_data_property(*p, interner, indent + 2, out);
            emit_data_range(dr, indent + 2, out);
            let _ = writeln!(out, "{pad}</DataSomeValuesFrom>");
        }
        Concept::DataAllValuesFrom(p, dr) => {
            let _ = writeln!(out, "{pad}<DataAllValuesFrom>");
            emit_data_property(*p, interner, indent + 2, out);
            emit_data_range(dr, indent + 2, out);
            let _ = writeln!(out, "{pad}</DataAllValuesFrom>");
        }
        Concept::DataHasValue(p, lit) => {
            let _ = writeln!(out, "{pad}<DataHasValue>");
            emit_data_property(*p, interner, indent + 2, out);
            emit_literal(lit, indent + 2, out);
            let _ = writeln!(out, "{pad}</DataHasValue>");
        }
        Concept::DataMinCardinality(n, p, dr) => {
            let _ = writeln!(out, "{pad}<DataMinCardinality cardinality=\"{n}\">");
            emit_data_property(*p, interner, indent + 2, out);
            emit_data_range(dr, indent + 2, out);
            let _ = writeln!(out, "{pad}</DataMinCardinality>");
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            let _ = writeln!(out, "{pad}<DataMaxCardinality cardinality=\"{n}\">");
            emit_data_property(*p, interner, indent + 2, out);
            emit_data_range(dr, indent + 2, out);
            let _ = writeln!(out, "{pad}</DataMaxCardinality>");
        }
    }
}

fn emit_role(r: Role, interner: &Interner, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match r {
        Role::Atomic(rn) => {
            let s = interner.resolve_role(rn).unwrap_or("?");
            let _ = writeln!(out, "{pad}<ObjectProperty IRI=\"{}\"/>", escape(s));
        }
        Role::Inverse(rn) => {
            let s = interner.resolve_role(rn).unwrap_or("?");
            let _ = writeln!(out, "{pad}<ObjectInverseOf>");
            let _ = writeln!(out, "{}  <ObjectProperty IRI=\"{}\"/>", pad, escape(s));
            let _ = writeln!(out, "{pad}</ObjectInverseOf>");
        }
        Role::Top => {
            let _ = writeln!(
                out,
                "{pad}<ObjectProperty IRI=\"http://www.w3.org/2002/07/owl#topObjectProperty\"/>"
            );
        }
    }
}

fn emit_sub_role(sub: &SubRoleExpression, interner: &Interner, indent: usize, out: &mut String) {
    match sub {
        SubRoleExpression::Role(r) => emit_role(*r, interner, indent, out),
        SubRoleExpression::Chain(roles) => {
            let pad = " ".repeat(indent);
            let _ = writeln!(out, "{pad}<ObjectPropertyChain>");
            for r in roles {
                emit_role(*r, interner, indent + 2, out);
            }
            let _ = writeln!(out, "{pad}</ObjectPropertyChain>");
        }
    }
}

fn emit_individual(ind: IndividualName, interner: &Interner, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    if interner.is_anonymous_individual(ind) {
        let _ = writeln!(
            out,
            "{pad}<AnonymousIndividual nodeID=\"{}\"/>",
            escape(&anonymous_node_id(ind, interner))
        );
        return;
    }
    let s = interner.resolve_individual(ind).unwrap_or("?");
    let _ = writeln!(out, "{pad}<NamedIndividual IRI=\"{}\"/>", escape(s));
}

/// Return a legal, deterministic XML `nodeID`.  OWL/XML node IDs are
/// document-local and must be XML names; internally minted labels contain
/// punctuation such as `:`, so those fall back to the stable interner index.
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

fn emit_data_property(p: DataPropertyName, interner: &Interner, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    let s = interner.resolve_data_property(p).unwrap_or("?");
    let _ = writeln!(out, "{pad}<DataProperty IRI=\"{}\"/>", escape(s));
}

fn emit_literal(lit: &sroiq_syntax::datatype::Literal, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    let dt_iri = lit.datatype.iri();
    if let Some(lang) = &lit.lang {
        let _ = writeln!(
            out,
            "{pad}<Literal xml:lang=\"{}\" datatypeIRI=\"{}\">{}</Literal>",
            escape(lang),
            escape(dt_iri),
            escape(&lit.lexical),
        );
    } else {
        let _ = writeln!(
            out,
            "{pad}<Literal datatypeIRI=\"{}\">{}</Literal>",
            escape(dt_iri),
            escape(&lit.lexical),
        );
    }
}

fn emit_data_range(dr: &sroiq_syntax::datatype::DataRange, indent: usize, out: &mut String) {
    use sroiq_syntax::datatype::DataRange;
    let pad = " ".repeat(indent);
    match dr {
        DataRange::Datatype(dt) => {
            let _ = writeln!(out, "{pad}<Datatype IRI=\"{}\"/>", escape(dt.iri()));
        }
        DataRange::Restriction { base, facets } => {
            let _ = writeln!(out, "{pad}<DatatypeRestriction>");
            let _ = writeln!(out, "{}  <Datatype IRI=\"{}\"/>", pad, escape(base.iri()));
            for (facet, value) in facets {
                let _ = writeln!(
                    out,
                    "{}  <FacetRestriction facet=\"{}\">",
                    pad,
                    escape(facet.iri())
                );
                emit_literal(value, indent + 4, out);
                let _ = writeln!(out, "{pad}  </FacetRestriction>");
            }
            let _ = writeln!(out, "{pad}</DatatypeRestriction>");
        }
        DataRange::Intersection(parts) => {
            let _ = writeln!(out, "{pad}<DataIntersectionOf>");
            for p in parts {
                emit_data_range(p, indent + 2, out);
            }
            let _ = writeln!(out, "{pad}</DataIntersectionOf>");
        }
        DataRange::Union(parts) => {
            let _ = writeln!(out, "{pad}<DataUnionOf>");
            for p in parts {
                emit_data_range(p, indent + 2, out);
            }
            let _ = writeln!(out, "{pad}</DataUnionOf>");
        }
        DataRange::Complement(inner) => {
            let _ = writeln!(out, "{pad}<DataComplementOf>");
            emit_data_range(inner, indent + 2, out);
            let _ = writeln!(out, "{pad}</DataComplementOf>");
        }
        DataRange::OneOf(literals) => {
            let _ = writeln!(out, "{pad}<DataOneOf>");
            for lit in literals {
                emit_literal(lit, indent + 2, out);
            }
            let _ = writeln!(out, "{pad}</DataOneOf>");
        }
    }
}

/// Escape XML special characters in attribute values and element
/// content. The five XML predefined entities are sufficient since
/// IRIs and literal lexical forms are the only places we emit raw
/// text.
fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            other => out.push(other),
        }
    }
    out
}

// ----------------------------------------------------------------- parser

/// Error returned by [`parse_owlxml`] when the input is malformed
/// or contains shapes the parser doesn't recognise.
#[derive(Debug)]
pub enum XmlParseError {
    /// XML lexing failure (mismatched tags, unterminated string, etc).
    Lex(String),
    /// Element shape we can't decode (unknown axiom name, missing
    /// children, wrong attribute, etc).
    Structure(String),
}

impl std::fmt::Display for XmlParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Lex(s) => write!(f, "OWL/XML lex error: {s}"),
            Self::Structure(s) => write!(f, "OWL/XML structure error: {s}"),
        }
    }
}

impl std::error::Error for XmlParseError {}

/// Parse an OWL/XML document from any [`std::io::BufRead`] stream without
/// reading the entire document into memory.
///
/// Peak raw-XML buffer usage stays bounded at $O(\text{single axiom} + 256\text{ KiB})$
/// even on multi-hundred-MiB / multi-GiB files, and top-level annotation blocks
/// (`<AnnotationAssertion>`, `<Annotation>`, etc.) are skipped directly from
/// the rolling byte stream with zero DOM allocation.
pub fn parse_owlxml_reader<R: std::io::BufRead>(reader: R) -> Result<Ontology, XmlParseError> {
    let mut stream = RollingXmlStream::new(reader);
    stream.skip_bom()?;

    // 1. Locate and parse the root `<Ontology ...>` open tag.
    let mut tag_buf = Vec::with_capacity(4096);
    let root_tag_bytes = loop {
        stream.skip_ws_and_misc()?;
        let Some(b) = stream.peek_byte()? else {
            return Err(XmlParseError::Lex("unexpected EOF".into()));
        };
        if b != b'<' {
            // Skip stray text outside the root element (matches parse_owlxml on whitespace).
            let mut txt = Vec::new();
            stream.read_text_until_lt(&mut txt)?;
            let s = std::str::from_utf8(&txt)
                .map_err(|e| XmlParseError::Lex(format!("invalid UTF-8: {e}")))?;
            if !s.trim().is_empty() {
                return Err(XmlParseError::Lex(format!(
                    "expected element start, got Text({s:?})"
                )));
            }
            continue;
        }
        tag_buf.clear();
        stream.capture_tag(&mut tag_buf)?;
        break std::str::from_utf8(&tag_buf)
            .map_err(|e| XmlParseError::Lex(format!("invalid UTF-8: {e}")))?;
    };

    let mut root_lexer = XmlLexer::new(root_tag_bytes);
    let (base, root_self_closing) = match root_lexer.next_token()? {
        Some(XmlToken::ElementOpen {
            name,
            attrs,
            self_closing,
        }) => {
            if name != "Ontology" {
                return Err(XmlParseError::Structure(format!(
                    "expected <Ontology>, got <{name}>"
                )));
            }
            let base = attrs
                .iter()
                .find_map(|(k, v)| (*k == "xml:base").then(|| v.to_string()));
            (base, self_closing)
        }
        other => {
            return Err(XmlParseError::Lex(format!(
                "expected element start, got {other:?}"
            )));
        }
    };
    if root_self_closing {
        return Ok(Ontology::new());
    }

    let mut prefixes: BTreeMap<String, String> = BTreeMap::new();
    let mut ontology = Ontology::new();
    let mut elem_buf: Vec<u8> = Vec::with_capacity(8192);

    // 2. Stream top-level children of `<Ontology>` one element at a time.
    loop {
        stream.skip_ws_and_misc()?;
        let Some(b) = stream.peek_byte()? else {
            return Err(XmlParseError::Lex("unclosed element <Ontology>".into()));
        };
        if b != b'<' {
            stream.skip_text_until_lt()?;
            continue;
        }
        elem_buf.clear();
        let (is_close, self_closing) = stream.capture_tag(&mut elem_buf)?;
        let tag_str = std::str::from_utf8(&elem_buf)
            .map_err(|e| XmlParseError::Lex(format!("invalid UTF-8: {e}")))?;

        if is_close {
            let mut close_lexer = XmlLexer::new(tag_str);
            match close_lexer.next_token()? {
                Some(XmlToken::ElementClose("Ontology")) => return Ok(ontology),
                Some(XmlToken::ElementClose(other)) => {
                    return Err(XmlParseError::Lex(format!(
                        "mismatched close tag </{other}> in <Ontology>"
                    )));
                }
                other => {
                    return Err(XmlParseError::Lex(format!(
                        "unexpected close token {other:?} in <Ontology>"
                    )));
                }
            }
        }

        let local_name = extract_tag_local_name(tag_str)
            .ok_or_else(|| XmlParseError::Lex("malformed opening tag".into()))?
            .to_owned();

        match local_name.as_str() {
            "AnnotationAssertion"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
            | "SubAnnotationPropertyOf"
            | "Annotation" => {
                if !self_closing {
                    stream.skip_balanced_element(&local_name)?;
                }
            }
            "Prefix" => {
                let mut pfx_lexer = XmlLexer::new(tag_str);
                if let Some(XmlToken::ElementOpen { attrs, .. }) = pfx_lexer.next_token()? {
                    let mut pfx_name = None;
                    let mut pfx_iri = None;
                    for (k, v) in attrs {
                        if k == "name" {
                            pfx_name = Some(v);
                        } else if k == "IRI" {
                            pfx_iri = Some(v);
                        }
                    }
                    if let (Some(pname), Some(piri)) = (pfx_name, pfx_iri) {
                        prefixes.insert(pname.trim_end_matches(':').to_string(), piri.into_owned());
                    }
                }
                if !self_closing {
                    stream.skip_balanced_element("Prefix")?;
                }
            }
            _ => {
                if !self_closing {
                    stream.capture_balanced_body(&local_name, &mut elem_buf)?;
                }
                let elem_str = std::str::from_utf8(&elem_buf)
                    .map_err(|e| XmlParseError::Lex(format!("invalid UTF-8: {e}")))?;
                let mut lexer = XmlLexer::new(elem_str);
                match lexer.next_token()? {
                    Some(XmlToken::ElementOpen {
                        name,
                        attrs,
                        self_closing: sc,
                    }) => {
                        let mut elem = parse_element_streaming(&mut lexer, name, attrs, sc)?;
                        expand_iris(&mut elem, &prefixes, base.as_deref())?;
                        parse_top_level(&mut ontology, &elem)?;
                    }
                    other => {
                        return Err(XmlParseError::Lex(format!(
                            "unexpected element token {other:?}"
                        )));
                    }
                }
            }
        }
    }
}

/// Extract the namespace-stripped local name from `<ns:Tag ...>` or `<Tag/>`.
fn extract_tag_local_name(tag: &str) -> Option<&str> {
    let rest = tag.strip_prefix('<')?;
    let end = rest
        .find(|c: char| c.is_ascii_whitespace() || c == '/' || c == '>')
        .unwrap_or(rest.len());
    let raw = &rest[..end];
    if raw.is_empty() {
        return None;
    }
    Some(raw.rsplit_once(':').map_or(raw, |(_, local)| local))
}

/// Rolling byte buffer over `R: BufRead` for bounded-memory streaming XML.
struct RollingXmlStream<R> {
    reader: R,
    buf: Vec<u8>,
    pos: usize,
    eof: bool,
}

impl<R: std::io::BufRead> RollingXmlStream<R> {
    const REFILL_TARGET: usize = 256 * 1024;
    const COMPACT_THRESHOLD: usize = 128 * 1024;

    fn new(reader: R) -> Self {
        Self {
            reader,
            buf: Vec::with_capacity(Self::REFILL_TARGET),
            pos: 0,
            eof: false,
        }
    }

    fn compact_if_needed(&mut self) {
        if self.pos >= Self::COMPACT_THRESHOLD {
            self.buf.drain(..self.pos);
            self.pos = 0;
        }
    }

    fn ensure(&mut self, needed: usize) -> Result<bool, XmlParseError> {
        self.compact_if_needed();
        while self.buf.len() - self.pos < needed && !self.eof {
            let chunk = self
                .reader
                .fill_buf()
                .map_err(|e| XmlParseError::Lex(format!("I/O read error: {e}")))?;
            if chunk.is_empty() {
                self.eof = true;
                break;
            }
            let take = chunk.len();
            self.buf.extend_from_slice(chunk);
            self.reader.consume(take);
        }
        Ok(self.buf.len() - self.pos >= needed)
    }

    fn peek_byte(&mut self) -> Result<Option<u8>, XmlParseError> {
        if !self.ensure(1)? {
            return Ok(None);
        }
        Ok(Some(self.buf[self.pos]))
    }

    fn starts_with(&mut self, prefix: &[u8]) -> Result<bool, XmlParseError> {
        if !self.ensure(prefix.len())? {
            return Ok(false);
        }
        Ok(&self.buf[self.pos..self.pos + prefix.len()] == prefix)
    }

    fn skip_bom(&mut self) -> Result<(), XmlParseError> {
        if self.starts_with(&[0xEF, 0xBB, 0xBF])? {
            self.pos += 3;
        }
        Ok(())
    }

    fn skip_until_bytes(&mut self, needle: &[u8], err_msg: &str) -> Result<(), XmlParseError> {
        loop {
            if self.starts_with(needle)? {
                self.pos += needle.len();
                return Ok(());
            }
            if !self.ensure(1)? {
                return Err(XmlParseError::Lex(err_msg.into()));
            }
            self.pos += 1;
            self.compact_if_needed();
        }
    }

    fn skip_doctype(&mut self) -> Result<(), XmlParseError> {
        // Consume `<!DOCTYPE` then scan to matching `>`, respecting `[...]` subset and quotes.
        self.pos += 9;
        let mut bracket_depth: usize = 0;
        let mut quote: Option<u8> = None;
        loop {
            let Some(b) = self.peek_byte()? else {
                return Err(XmlParseError::Lex("unterminated DOCTYPE".into()));
            };
            self.pos += 1;
            if let Some(q) = quote {
                if b == q {
                    quote = None;
                }
            } else {
                match b {
                    b'"' | b'\'' => quote = Some(b),
                    b'[' => bracket_depth += 1,
                    b']' => bracket_depth = bracket_depth.saturating_sub(1),
                    b'>' if bracket_depth == 0 => return Ok(()),
                    _ => {}
                }
            }
            self.compact_if_needed();
        }
    }

    fn skip_ws_and_misc(&mut self) -> Result<(), XmlParseError> {
        loop {
            while let Some(b) = self.peek_byte()? {
                if b.is_ascii_whitespace() {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            if self.starts_with(b"<!--")? {
                self.pos += 4;
                self.skip_until_bytes(b"-->", "unterminated XML comment")?;
            } else if self.starts_with(b"<?")? {
                self.pos += 2;
                self.skip_until_bytes(b"?>", "unterminated processing instruction")?;
            } else if self.starts_with(b"<!DOCTYPE")? {
                self.skip_doctype()?;
            } else {
                return Ok(());
            }
        }
    }

    fn read_text_until_lt(&mut self, out: &mut Vec<u8>) -> Result<(), XmlParseError> {
        while let Some(b) = self.peek_byte()? {
            if b == b'<' {
                break;
            }
            out.push(b);
            self.pos += 1;
            self.compact_if_needed();
        }
        Ok(())
    }

    fn skip_text_until_lt(&mut self) -> Result<(), XmlParseError> {
        while let Some(b) = self.peek_byte()? {
            if b == b'<' {
                break;
            }
            self.pos += 1;
            self.compact_if_needed();
        }
        Ok(())
    }

    /// Capture a single `<...>` tag into `out` (which must start at `<`).
    /// Returns `(is_close_tag, is_self_closing)`.
    fn capture_tag(&mut self, out: &mut Vec<u8>) -> Result<(bool, bool), XmlParseError> {
        let is_close = self.starts_with(b"</")?;
        let mut quote: Option<u8> = None;
        let mut prev: u8 = 0;
        loop {
            let Some(b) = self.peek_byte()? else {
                return Err(XmlParseError::Lex("unterminated element tag".into()));
            };
            self.pos += 1;
            out.push(b);
            if let Some(q) = quote {
                if b == q {
                    quote = None;
                }
            } else {
                match b {
                    b'"' | b'\'' => quote = Some(b),
                    b'>' => {
                        let self_closing = !is_close && prev == b'/';
                        return Ok((is_close, self_closing));
                    }
                    _ => {}
                }
            }
            prev = b;
            self.compact_if_needed();
        }
    }

    /// Skip an entire balanced element body straight from the rolling buffer
    /// (zero full-element buffering).
    fn skip_balanced_element(&mut self, expected_root: &str) -> Result<(), XmlParseError> {
        let mut depth: usize = 1;
        let mut close_tag = Vec::with_capacity(64);
        while depth > 0 {
            let Some(b) = self.peek_byte()? else {
                return Err(XmlParseError::Lex(format!(
                    "unclosed element <{expected_root}>"
                )));
            };
            if b != b'<' {
                self.skip_text_until_lt()?;
                continue;
            }
            if self.starts_with(b"<!--")? {
                self.pos += 4;
                self.skip_until_bytes(b"-->", "unterminated XML comment")?;
            } else if self.starts_with(b"<![CDATA[")? {
                self.pos += 9;
                self.skip_until_bytes(b"]]>", "unterminated CDATA section")?;
            } else if self.starts_with(b"<?")? {
                self.pos += 2;
                self.skip_until_bytes(b"?>", "unterminated processing instruction")?;
            } else if self.starts_with(b"</")? {
                close_tag.clear();
                self.capture_tag(&mut close_tag)?;
                depth -= 1;
                if depth == 0 {
                    let s = std::str::from_utf8(&close_tag)
                        .map_err(|e| XmlParseError::Lex(format!("invalid UTF-8: {e}")))?;
                    let mut close_lexer = XmlLexer::new(s);
                    match close_lexer.next_token()? {
                        Some(XmlToken::ElementClose(name)) if name == expected_root => {}
                        Some(XmlToken::ElementClose(other)) => {
                            return Err(XmlParseError::Lex(format!(
                                "mismatched close tag </{other}> in <{expected_root}>"
                            )));
                        }
                        _ => {
                            return Err(XmlParseError::Lex(format!(
                                "malformed close tag in <{expected_root}>"
                            )));
                        }
                    }
                }
            } else {
                // Skip open tag without allocating.
                let mut quote: Option<u8> = None;
                let mut prev: u8 = 0;
                loop {
                    let Some(tb) = self.peek_byte()? else {
                        return Err(XmlParseError::Lex("unterminated element tag".into()));
                    };
                    self.pos += 1;
                    if let Some(q) = quote {
                        if tb == q {
                            quote = None;
                        }
                    } else {
                        match tb {
                            b'"' | b'\'' => quote = Some(tb),
                            b'>' => {
                                if prev != b'/' {
                                    depth += 1;
                                }
                                break;
                            }
                            _ => {}
                        }
                    }
                    prev = tb;
                    self.compact_if_needed();
                }
            }
        }
        Ok(())
    }

    /// Append the balanced body + closing tag of one top-level element into `out`.
    fn capture_balanced_body(
        &mut self,
        expected_root: &str,
        out: &mut Vec<u8>,
    ) -> Result<(), XmlParseError> {
        let mut depth: usize = 1;
        while depth > 0 {
            let Some(b) = self.peek_byte()? else {
                return Err(XmlParseError::Lex(format!(
                    "unclosed element <{expected_root}>"
                )));
            };
            if b != b'<' {
                self.read_text_until_lt(out)?;
                continue;
            }
            if self.starts_with(b"<!--")? {
                self.pos += 4;
                self.skip_until_bytes(b"-->", "unterminated XML comment")?;
            } else if self.starts_with(b"<![CDATA[")? {
                self.pos += 9;
                out.extend_from_slice(b"<![CDATA[");
                loop {
                    if self.starts_with(b"]]>")? {
                        self.pos += 3;
                        out.extend_from_slice(b"]]>");
                        break;
                    }
                    let Some(cb) = self.peek_byte()? else {
                        return Err(XmlParseError::Lex("unterminated CDATA section".into()));
                    };
                    self.pos += 1;
                    out.push(cb);
                    self.compact_if_needed();
                }
            } else if self.starts_with(b"<?")? {
                self.pos += 2;
                self.skip_until_bytes(b"?>", "unterminated processing instruction")?;
            } else {
                let (is_close, self_closing) = self.capture_tag(out)?;
                if is_close {
                    depth -= 1;
                } else if !self_closing {
                    depth += 1;
                }
            }
        }
        Ok(())
    }
}

/// Parse an OWL/XML document into an [`Ontology`]. Mirror of
/// [`emit_owlxml`]; see that function for the supported shapes.
///
/// Implementation: a minimal hand-rolled XML lexer + recursive-descent
/// parser. We don't aim for full XML-spec conformance — the supported
/// dialect covers the W3C OWL 2 XML serialisation as actually emitted
/// by reasoners (HermiT, Pellet, the OWL API). Unknown elements yield
/// a [`XmlParseError::Structure`] error rather than being silently
/// skipped, so unsupported shapes are loud.
pub fn parse_owlxml(input: &str) -> Result<Ontology, XmlParseError> {
    let mut lexer = XmlLexer::new(input);
    // Stream top-level children of `<Ontology>` one axiom at a time instead of
    // tokenizing the entire document into a `Vec<XmlToken>` and materializing a
    // full-file DOM tree. Peak parser memory stays O(single axiom) even on
    // multi-hundred-MiB OWL/XML files, and inert annotation axioms are skipped
    // without allocating any DOM nodes.
    let root_attrs = loop {
        match lexer.next_token()? {
            None => return Err(XmlParseError::Lex("unexpected EOF".into())),
            Some(XmlToken::ProcessingInstruction) => continue,
            Some(XmlToken::Text(t)) if t.trim().is_empty() => continue,
            Some(XmlToken::ElementOpen {
                name,
                attrs,
                self_closing,
            }) => {
                if name != "Ontology" {
                    return Err(XmlParseError::Structure(format!(
                        "expected <Ontology>, got <{name}>"
                    )));
                }
                if self_closing {
                    return Ok(Ontology::new());
                }
                break attrs;
            }
            Some(other) => {
                return Err(XmlParseError::Lex(format!(
                    "expected element start, got {other:?}"
                )));
            }
        }
    };

    let base = root_attrs
        .iter()
        .find_map(|(k, v)| (*k == "xml:base").then(|| v.to_string()));
    let mut prefixes: BTreeMap<String, String> = BTreeMap::new();
    let mut ontology = Ontology::new();

    loop {
        match lexer.next_token()? {
            None => return Err(XmlParseError::Lex("unclosed element <Ontology>".into())),
            Some(XmlToken::ProcessingInstruction) => continue,
            Some(XmlToken::Text(t)) if t.trim().is_empty() => continue,
            Some(XmlToken::Text(_)) => continue,
            Some(XmlToken::ElementClose(close_name)) => {
                if close_name == "Ontology" {
                    return Ok(ontology);
                }
                return Err(XmlParseError::Lex(format!(
                    "mismatched close tag </{close_name}> in <Ontology>"
                )));
            }
            Some(XmlToken::ElementOpen {
                name,
                attrs,
                self_closing,
            }) => match name {
                "Prefix" => {
                    let mut pfx_name = None;
                    let mut pfx_iri = None;
                    for (k, v) in attrs {
                        if k == "name" {
                            pfx_name = Some(v);
                        } else if k == "IRI" {
                            pfx_iri = Some(v);
                        }
                    }
                    if let (Some(pname), Some(piri)) = (pfx_name, pfx_iri) {
                        prefixes.insert(
                            pname.trim_end_matches(':').to_string(),
                            piri.into_owned(),
                        );
                    }
                    if !self_closing {
                        lexer.skip_element_body("Prefix")?;
                    }
                }
                "AnnotationAssertion"
                | "AnnotationPropertyDomain"
                | "AnnotationPropertyRange"
                | "SubAnnotationPropertyOf"
                | "Annotation" => {
                    if !self_closing {
                        lexer.skip_element_body(name)?;
                    }
                }
                _ => {
                    let mut elem = parse_element_streaming(&mut lexer, name, attrs, self_closing)?;
                    expand_iris(&mut elem, &prefixes, base.as_deref())?;
                    parse_top_level(&mut ontology, &elem)?;
                }
            },
        }
    }
}

/// Resolve `abbreviatedIRI` and base-relative `IRI` attributes to absolute
/// IRIs across a single axiom element subtree, in place.
fn expand_iris(
    elem: &mut XmlElement,
    prefixes: &BTreeMap<String, String>,
    base: Option<&str>,
) -> Result<(), XmlParseError> {
    if elem.attribute("IRI").is_none() {
        if let Some(abbr) = elem.attribute("abbreviatedIRI") {
            let resolved = resolve_abbreviated(abbr, prefixes)?;
            elem.attrs.push(("IRI".to_string(), resolved));
        }
    } else if let Some(base) = base {
        let iri = elem.attribute("IRI").unwrap_or_default();
        if !is_absolute_iri(iri) {
            let abs = resolve_against_base(iri, base);
            for (k, v) in &mut elem.attrs {
                if k == "IRI" {
                    *v = abs.clone();
                }
            }
        }
    }
    for node in &mut elem.children {
        if let XmlNode::Element(child) = node {
            expand_iris(child, prefixes, base)?;
        }
    }
    Ok(())
}

/// Expand `pfx:Local` (or `:Local` for the default prefix) using `prefixes`.
fn resolve_abbreviated(
    abbr: &str,
    prefixes: &BTreeMap<String, String>,
) -> Result<String, XmlParseError> {
    let colon = abbr.find(':').ok_or_else(|| {
        XmlParseError::Structure(format!("abbreviatedIRI `{abbr}` has no `:` separator"))
    })?;
    let (pfx, local) = (&abbr[..colon], &abbr[colon + 1..]);
    match prefixes.get(pfx) {
        Some(ns) => Ok(format!("{ns}{local}")),
        None => Err(XmlParseError::Structure(format!(
            "abbreviatedIRI `{abbr}` uses undeclared prefix `{pfx}:`"
        ))),
    }
}

/// An IRI is absolute iff it has a `scheme:` prefix (RFC 3986 scheme grammar).
fn is_absolute_iri(s: &str) -> bool {
    match s.find(':') {
        Some(i) if i > 0 => {
            let scheme = &s[..i];
            scheme.starts_with(|c: char| c.is_ascii_alphabetic())
                && scheme
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
        }
        _ => false,
    }
}

/// Minimal `xml:base` resolution sufficient for OWL/XML: a `#fragment` ref
/// replaces the base's fragment; any other relative ref is appended (most OWL
/// bases end in `#` or `/`). Not full RFC 3986, but covers what serialisers emit.
fn resolve_against_base(rel: &str, base: &str) -> String {
    if let Some(frag) = rel.strip_prefix('#') {
        let base_no_frag = base.split('#').next().unwrap_or(base);
        format!("{base_no_frag}#{frag}")
    } else {
        format!("{base}{rel}")
    }
}

fn parse_top_level(o: &mut Ontology, elem: &XmlElement) -> Result<(), XmlParseError> {
    match elem.name.as_str() {
        "Prefix" => Ok(()),
        "Declaration" => {
            // <Declaration><Kind IRI="..."/></Declaration>. The OFN
            // parser interns names lazily; we mirror by interning the
            // declared IRI in the appropriate pool.
            for child in elem.children() {
                match child.name.as_str() {
                    "Class" => {
                        let _ = o.interner_mut().intern_concept(&child.iri()?);
                    }
                    "ObjectProperty" => {
                        let _ = o.interner_mut().intern_role(&child.iri()?);
                    }
                    "NamedIndividual" => {
                        let _ = o.interner_mut().intern_individual(&child.iri()?);
                    }
                    "DataProperty" => {
                        let _ = o.interner_mut().intern_data_property(&child.iri()?);
                    }
                    "Datatype" | "AnnotationProperty" => {}
                    other => {
                        return Err(XmlParseError::Structure(format!(
                            "unsupported declaration kind `{other}`"
                        )));
                    }
                }
            }
            Ok(())
        }
        "AnnotationAssertion"
        | "AnnotationPropertyDomain"
        | "AnnotationPropertyRange"
        | "SubAnnotationPropertyOf"
        | "Annotation" => Ok(()),
        "Import" => {
            // <Import>...iri text...</Import> or attribute-bearing
            // form. We accept the text-content form; ignore otherwise.
            let iri = elem.text_content();
            if !iri.is_empty() {
                o.add_import(iri);
            }
            Ok(())
        }
        "SubClassOf" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "SubClassOf expects 2 child class expressions".into(),
                ));
            }
            let sub = parse_class_expression(o, kids[0])?;
            let sup = parse_class_expression(o, kids[1])?;
            o.add_axiom(Axiom::SubClassOf(sub, sup));
            Ok(())
        }
        "EquivalentClasses" => {
            let parts: Result<Vec<Concept>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_class_expression(o, c))
                .collect();
            o.add_axiom(Axiom::EquivalentClasses(parts?));
            Ok(())
        }
        "DisjointClasses" => {
            let parts: Result<Vec<Concept>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_class_expression(o, c))
                .collect();
            o.add_axiom(Axiom::DisjointClasses(parts?));
            Ok(())
        }
        "ClassAssertion" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "ClassAssertion expects 2 children".into(),
                ));
            }
            let c = parse_class_expression(o, kids[0])?;
            let ind = parse_individual(o, kids[1])?;
            o.add_axiom(Axiom::ClassAssertion(c, ind));
            Ok(())
        }
        "ObjectPropertyAssertion" => {
            let kids = elem.element_children();
            if kids.len() != 3 {
                return Err(XmlParseError::Structure(
                    "ObjectPropertyAssertion expects 3 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let a = parse_individual(o, kids[1])?;
            let b = parse_individual(o, kids[2])?;
            o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
            Ok(())
        }
        "NegativeObjectPropertyAssertion" => {
            let kids = elem.element_children();
            if kids.len() != 3 {
                return Err(XmlParseError::Structure(
                    "NegativeObjectPropertyAssertion expects 3 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let a = parse_individual(o, kids[1])?;
            let b = parse_individual(o, kids[2])?;
            o.add_axiom(Axiom::NegativeObjectPropertyAssertion(r, a, b));
            Ok(())
        }
        "SameIndividual" => {
            let inds: Result<Vec<sroiq_syntax::IndividualName>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_individual(o, c))
                .collect();
            o.add_axiom(Axiom::SameIndividual(inds?));
            Ok(())
        }
        "DifferentIndividuals" => {
            let inds: Result<Vec<sroiq_syntax::IndividualName>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_individual(o, c))
                .collect();
            o.add_axiom(Axiom::DifferentIndividuals(inds?));
            Ok(())
        }
        "SubObjectPropertyOf" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "SubObjectPropertyOf expects 2 children".into(),
                ));
            }
            let sub = parse_sub_role(o, kids[0])?;
            let sup = parse_role(o, kids[1])?;
            o.add_axiom(Axiom::SubObjectPropertyOf(sub, sup));
            Ok(())
        }
        "EquivalentObjectProperties" => {
            let rs: Result<Vec<Role>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_role(o, c))
                .collect();
            o.add_axiom(Axiom::EquivalentObjectProperties(rs?));
            Ok(())
        }
        "DisjointObjectProperties" => {
            let rs: Result<Vec<Role>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_role(o, c))
                .collect();
            o.add_axiom(Axiom::DisjointObjectProperties(rs?));
            Ok(())
        }
        "InverseObjectProperties" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "InverseObjectProperties expects 2 children".into(),
                ));
            }
            let a = parse_role(o, kids[0])?;
            let b = parse_role(o, kids[1])?;
            o.add_axiom(Axiom::InverseObjectProperties(a, b));
            Ok(())
        }
        "ObjectPropertyDomain" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "ObjectPropertyDomain expects 2 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let c = parse_class_expression(o, kids[1])?;
            o.add_axiom(Axiom::ObjectPropertyDomain(r, c));
            Ok(())
        }
        "ObjectPropertyRange" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "ObjectPropertyRange expects 2 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let c = parse_class_expression(o, kids[1])?;
            o.add_axiom(Axiom::ObjectPropertyRange(r, c));
            Ok(())
        }
        "FunctionalObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::FunctionalObjectProperty(r));
            Ok(())
        }
        "InverseFunctionalObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::InverseFunctionalObjectProperty(r));
            Ok(())
        }
        "ReflexiveObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::ReflexiveObjectProperty(r));
            Ok(())
        }
        "IrreflexiveObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::IrreflexiveObjectProperty(r));
            Ok(())
        }
        "SymmetricObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::SymmetricObjectProperty(r));
            Ok(())
        }
        "AsymmetricObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::AsymmetricObjectProperty(r));
            Ok(())
        }
        "TransitiveObjectProperty" => {
            let r = parse_role(o, elem.element_children()[0])?;
            o.add_axiom(Axiom::TransitiveObjectProperty(r));
            Ok(())
        }
        "DataPropertyAssertion" => {
            let kids = elem.element_children();
            if kids.len() != 3 {
                return Err(XmlParseError::Structure(
                    "DataPropertyAssertion expects 3 children".into(),
                ));
            }
            let p = parse_data_property(o, kids[0])?;
            let a = parse_individual(o, kids[1])?;
            let v = parse_literal(kids[2])?;
            o.add_axiom(Axiom::DataPropertyAssertion(p, a, v));
            Ok(())
        }
        "NegativeDataPropertyAssertion" => {
            let kids = elem.element_children();
            if kids.len() != 3 {
                return Err(XmlParseError::Structure(
                    "NegativeDataPropertyAssertion expects 3 children".into(),
                ));
            }
            let p = parse_data_property(o, kids[0])?;
            let a = parse_individual(o, kids[1])?;
            let v = parse_literal(kids[2])?;
            o.add_axiom(Axiom::NegativeDataPropertyAssertion(p, a, v));
            Ok(())
        }
        "DataPropertyDomain" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "DataPropertyDomain expects 2 children".into(),
                ));
            }
            let p = parse_data_property(o, kids[0])?;
            let c = parse_class_expression(o, kids[1])?;
            o.add_axiom(Axiom::DataPropertyDomain(p, c));
            Ok(())
        }
        "DataPropertyRange" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "DataPropertyRange expects 2 children".into(),
                ));
            }
            let p = parse_data_property(o, kids[0])?;
            let dr = parse_data_range(kids[1])?;
            o.add_axiom(Axiom::DataPropertyRange(p, dr));
            Ok(())
        }
        "FunctionalDataProperty" => {
            let kids = elem.element_children();
            if kids.len() != 1 {
                return Err(XmlParseError::Structure(
                    "FunctionalDataProperty expects 1 child".into(),
                ));
            }
            let p = parse_data_property(o, kids[0])?;
            o.add_axiom(Axiom::FunctionalDataProperty(p));
            Ok(())
        }
        "SubDataPropertyOf" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "SubDataPropertyOf expects 2 children".into(),
                ));
            }
            let sub = parse_data_property(o, kids[0])?;
            let sup = parse_data_property(o, kids[1])?;
            o.add_axiom(Axiom::SubDataPropertyOf(sub, sup));
            Ok(())
        }
        "EquivalentDataProperties" => {
            let ps: Result<Vec<_>, _> = elem
                .element_children()
                .iter()
                .map(|k| parse_data_property(o, k))
                .collect();
            o.add_axiom(Axiom::EquivalentDataProperties(ps?));
            Ok(())
        }
        "DisjointDataProperties" => {
            let ps: Result<Vec<_>, _> = elem
                .element_children()
                .iter()
                .map(|k| parse_data_property(o, k))
                .collect();
            o.add_axiom(Axiom::DisjointDataProperties(ps?));
            Ok(())
        }
        "DatatypeDefinition" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "DatatypeDefinition expects 2 children".into(),
                ));
            }
            // The first child is a Datatype declaration; in OWL/XML
            // form, that's `<Datatype IRI="..."/>`. Parse as a custom
            // datatype.
            let datatype_iri = kids[0].iri()?;
            let dt = sroiq_syntax::datatype::Datatype::from_iri(&datatype_iri);
            let dr = parse_data_range(kids[1])?;
            o.add_axiom(Axiom::DatatypeDefinition(dt, dr));
            Ok(())
        }
        "DisjointUnion" => {
            let kids = elem.element_children();
            if kids.len() < 2 {
                return Err(XmlParseError::Structure(
                    "DisjointUnion expects at least 2 children".into(),
                ));
            }
            let head_class = parse_class_expression(o, kids[0])?;
            let parts: Result<Vec<Concept>, _> = kids[1..]
                .iter()
                .map(|c| parse_class_expression(o, c))
                .collect();
            let parts = parts?;
            // Mirror the OFN parser's desugaring: emit one
            // EquivalentClasses + one DisjointClasses.
            let union = Concept::or(parts.iter().cloned());
            o.add_axiom(Axiom::EquivalentClasses(vec![head_class, union]));
            o.add_axiom(Axiom::DisjointClasses(parts));
            Ok(())
        }
        "HasKey" => {
            // First child is the class. Object properties and data
            // properties are intermixed; partition on element name.
            let kids = elem.element_children();
            if kids.is_empty() {
                return Err(XmlParseError::Structure(
                    "HasKey expects at least a class child".into(),
                ));
            }
            let class = parse_class_expression(o, kids[0])?;
            let mut roles = Vec::new();
            let mut dprops = Vec::new();
            for k in &kids[1..] {
                match k.name.as_str() {
                    "ObjectProperty" | "ObjectInverseOf" => {
                        roles.push(parse_role(o, k)?);
                    }
                    "DataProperty" => {
                        let p = o.interner_mut().intern_data_property(&k.iri()?);
                        dprops.push(p);
                    }
                    other => {
                        return Err(XmlParseError::Structure(format!(
                            "HasKey: unexpected child `{other}`"
                        )));
                    }
                }
            }
            o.add_axiom(Axiom::HasKey(class, roles, dprops));
            Ok(())
        }
        "DLSafeRule" => {
            let rule = parse_dl_safe_rule(o, elem)?;
            o.add_axiom(Axiom::DlSafeRule(rule));
            Ok(())
        }
        other => Err(XmlParseError::Structure(format!(
            "unsupported axiom element `{other}`"
        ))),
    }
}

fn parse_dl_safe_rule(
    o: &mut Ontology,
    elem: &XmlElement,
) -> Result<sroiq_syntax::DlSafeRule, XmlParseError> {
    let kids = elem.element_children();
    if kids.len() != 2 || kids[0].name != "Body" || kids[1].name != "Head" {
        return Err(XmlParseError::Structure(
            "DLSafeRule expects Body followed by Head".into(),
        ));
    }
    if kids[0].element_children().is_empty() || kids[1].element_children().is_empty() {
        return Err(XmlParseError::Structure(
            "DLSafeRule requires nonempty Body and Head".into(),
        ));
    }

    let mut variables = BTreeMap::<String, u8>::new();
    let mut body_vars = BTreeSet::new();
    let mut head_vars = BTreeSet::new();
    let body = kids[0]
        .element_children()
        .iter()
        .map(|atom| parse_dl_safe_atom(o, atom, &mut variables, &mut body_vars))
        .collect::<Result<Vec<_>, _>>()?;
    let head = kids[1]
        .element_children()
        .iter()
        .map(|atom| parse_dl_safe_atom(o, atom, &mut variables, &mut head_vars))
        .collect::<Result<Vec<_>, _>>()?;
    if !head_vars.is_subset(&body_vars) {
        return Err(XmlParseError::Structure(
            "DLSafeRule head variables must occur in its body".into(),
        ));
    }
    Ok(sroiq_syntax::DlSafeRule {
        body,
        head,
        num_vars: u8::try_from(variables.len()).expect("rule variable limit fits in u8"),
    })
}

fn parse_dl_safe_atom(
    o: &mut Ontology,
    elem: &XmlElement,
    variables: &mut BTreeMap<String, u8>,
    used_vars: &mut BTreeSet<u8>,
) -> Result<sroiq_syntax::Atom, XmlParseError> {
    use sroiq_syntax::{Atom, Polarity};
    let kids = elem.element_children();
    match elem.name.as_str() {
        "ClassAtom" if kids.len() == 2 && kids[0].name == "Class" => {
            let class = o.interner_mut().intern_concept(&kids[0].iri()?);
            Ok(Atom::Concept {
                c: class,
                polarity: Polarity::Pos,
                x: parse_dl_safe_term(o, kids[1], variables, used_vars)?,
            })
        }
        "ObjectPropertyAtom" if kids.len() == 3 => Ok(Atom::Role {
            r: parse_role(o, kids[0])?,
            x: parse_dl_safe_term(o, kids[1], variables, used_vars)?,
            y: parse_dl_safe_term(o, kids[2], variables, used_vars)?,
        }),
        "ClassAtom" | "ObjectPropertyAtom" => Err(XmlParseError::Structure(format!(
            "{} has an invalid child shape",
            elem.name
        ))),
        other => Err(XmlParseError::Structure(format!(
            "DLSafeRule atom `{other}` is outside the supported ClassAtom/ObjectPropertyAtom fragment"
        ))),
    }
}

fn parse_dl_safe_term(
    o: &mut Ontology,
    elem: &XmlElement,
    variables: &mut BTreeMap<String, u8>,
    used_vars: &mut BTreeSet<u8>,
) -> Result<sroiq_syntax::Term, XmlParseError> {
    use sroiq_syntax::Term;
    match elem.name.as_str() {
        "Variable" => {
            let iri = elem.iri()?;
            let var = if let Some(var) = variables.get(&iri) {
                *var
            } else {
                if variables.len() >= sroiq_syntax::MAX_DL_SAFE_RULE_VARS {
                    return Err(XmlParseError::Structure(format!(
                        "DLSafeRule exceeds the supported {}-variable limit",
                        sroiq_syntax::MAX_DL_SAFE_RULE_VARS
                    )));
                }
                let var = variables.len() as u8;
                variables.insert(iri, var);
                var
            };
            used_vars.insert(var);
            Ok(Term::Var(var))
        }
        "NamedIndividual" => Ok(Term::Ind(o.interner_mut().intern_individual(&elem.iri()?))),
        other => Err(XmlParseError::Structure(format!(
            "DLSafeRule term `{other}` is outside the supported variable/named-individual fragment"
        ))),
    }
}

fn parse_class_expression(o: &mut Ontology, elem: &XmlElement) -> Result<Concept, XmlParseError> {
    match elem.name.as_str() {
        "Class" => {
            let iri = elem.iri()?;
            if iri == "http://www.w3.org/2002/07/owl#Thing" {
                return Ok(Concept::Top);
            }
            if iri == "http://www.w3.org/2002/07/owl#Nothing" {
                return Ok(Concept::Bottom);
            }
            let c = o.interner_mut().intern_concept(&iri);
            Ok(Concept::named(c))
        }
        "ObjectComplementOf" => {
            let kids = elem.element_children();
            if kids.len() != 1 {
                return Err(XmlParseError::Structure(
                    "ObjectComplementOf expects 1 child".into(),
                ));
            }
            let inner = parse_class_expression(o, kids[0])?;
            Ok(Concept::not(inner))
        }
        "ObjectIntersectionOf" => {
            let parts: Result<Vec<Concept>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_class_expression(o, c))
                .collect();
            Ok(Concept::and(parts?))
        }
        "ObjectUnionOf" => {
            let parts: Result<Vec<Concept>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_class_expression(o, c))
                .collect();
            Ok(Concept::Or(parts?))
        }
        "ObjectOneOf" => {
            let inds: Result<Vec<Concept>, _> = elem
                .element_children()
                .iter()
                .map(|c| {
                    let i = parse_individual(o, c)?;
                    Ok(Concept::nominal(i))
                })
                .collect();
            Ok(Concept::Or(inds?))
        }
        "ObjectSomeValuesFrom" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "ObjectSomeValuesFrom expects 2 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let c = parse_class_expression(o, kids[1])?;
            Ok(Concept::exists(r, c))
        }
        "ObjectAllValuesFrom" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "ObjectAllValuesFrom expects 2 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let c = parse_class_expression(o, kids[1])?;
            Ok(Concept::forall(r, c))
        }
        "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality" => {
            let n: u32 = elem
                .attribute("cardinality")
                .ok_or_else(|| {
                    XmlParseError::Structure(format!(
                        "{} missing `cardinality` attribute",
                        elem.name
                    ))
                })?
                .parse()
                .map_err(|_| XmlParseError::Structure("invalid cardinality value".into()))?;
            let kids = elem.element_children();
            if kids.is_empty() {
                return Err(XmlParseError::Structure(format!(
                    "{} missing role child",
                    elem.name
                )));
            }
            let r = parse_role(o, kids[0])?;
            let c = if kids.len() >= 2 {
                parse_class_expression(o, kids[1])?
            } else {
                Concept::Top
            };
            Ok(match elem.name.as_str() {
                "ObjectMinCardinality" => Concept::at_least(n, r, c),
                "ObjectMaxCardinality" => Concept::at_most(n, r, c),
                _ => Concept::and([
                    Concept::at_least(n, r, c.clone()),
                    Concept::at_most(n, r, c),
                ]),
            })
        }
        "ObjectHasSelf" => {
            let kids = elem.element_children();
            if kids.len() != 1 {
                return Err(XmlParseError::Structure(
                    "ObjectHasSelf expects 1 child".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            Ok(Concept::has_self(r))
        }
        "ObjectHasValue" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "ObjectHasValue expects 2 children".into(),
                ));
            }
            let r = parse_role(o, kids[0])?;
            let i = parse_individual(o, kids[1])?;
            Ok(Concept::exists(r, Concept::nominal(i)))
        }
        "DataSomeValuesFrom" | "DataAllValuesFrom" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(format!(
                    "{} expects 2 children",
                    elem.name
                )));
            }
            let p = parse_data_property(o, kids[0])?;
            let dr = parse_data_range(kids[1])?;
            Ok(if elem.name == "DataSomeValuesFrom" {
                Concept::data_exists(p, dr)
            } else {
                Concept::data_forall(p, dr)
            })
        }
        "DataHasValue" => {
            let kids = elem.element_children();
            if kids.len() != 2 {
                return Err(XmlParseError::Structure(
                    "DataHasValue expects 2 children".into(),
                ));
            }
            let p = parse_data_property(o, kids[0])?;
            let lit = parse_literal(kids[1])?;
            Ok(Concept::data_has_value(p, lit))
        }
        "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality" => {
            let n: u32 = elem
                .attribute("cardinality")
                .ok_or_else(|| {
                    XmlParseError::Structure(format!(
                        "{} missing `cardinality` attribute",
                        elem.name
                    ))
                })?
                .parse()
                .map_err(|_| XmlParseError::Structure("invalid cardinality value".into()))?;
            let kids = elem.element_children();
            if kids.is_empty() {
                return Err(XmlParseError::Structure(format!(
                    "{} missing data-property child",
                    elem.name
                )));
            }
            let p = parse_data_property(o, kids[0])?;
            let dr = if kids.len() >= 2 {
                parse_data_range(kids[1])?
            } else {
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::RdfsLiteral,
                )
            };
            Ok(match elem.name.as_str() {
                "DataMinCardinality" => Concept::data_at_least(n, p, dr),
                "DataMaxCardinality" => Concept::data_at_most(n, p, dr),
                _ => Concept::data_exactly(n, p, dr),
            })
        }
        other => Err(XmlParseError::Structure(format!(
            "unsupported class-expression element `{other}`"
        ))),
    }
}

fn parse_data_property(
    o: &mut Ontology,
    elem: &XmlElement,
) -> Result<sroiq_syntax::DataPropertyName, XmlParseError> {
    if elem.name != "DataProperty" {
        return Err(XmlParseError::Structure(format!(
            "expected DataProperty, got `{}`",
            elem.name
        )));
    }
    let iri = elem.iri()?;
    Ok(o.interner_mut().intern_data_property(&iri))
}

fn parse_literal(elem: &XmlElement) -> Result<sroiq_syntax::datatype::Literal, XmlParseError> {
    if elem.name != "Literal" {
        return Err(XmlParseError::Structure(format!(
            "expected Literal, got `{}`",
            elem.name
        )));
    }
    let datatype_iri = elem
        .attribute("datatypeIRI")
        .unwrap_or("http://www.w3.org/2001/XMLSchema#string");
    let datatype = sroiq_syntax::datatype::Datatype::from_iri(datatype_iri);
    let lang = elem.attribute("xml:lang").map(str::to_string);
    let lexical = elem.text_content();
    Ok(sroiq_syntax::datatype::Literal {
        lexical,
        datatype,
        lang,
    })
}

fn parse_data_range(elem: &XmlElement) -> Result<sroiq_syntax::datatype::DataRange, XmlParseError> {
    use sroiq_syntax::datatype::{DataRange, Datatype, Facet};
    match elem.name.as_str() {
        "Datatype" => {
            let iri = elem.iri()?;
            Ok(DataRange::Datatype(Datatype::from_iri(&iri)))
        }
        "DataIntersectionOf" => {
            let parts: Result<Vec<DataRange>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_data_range(c))
                .collect();
            Ok(DataRange::Intersection(parts?))
        }
        "DataUnionOf" => {
            let parts: Result<Vec<DataRange>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_data_range(c))
                .collect();
            Ok(DataRange::Union(parts?))
        }
        "DataComplementOf" => {
            let kids = elem.element_children();
            if kids.len() != 1 {
                return Err(XmlParseError::Structure(
                    "DataComplementOf expects 1 child".into(),
                ));
            }
            Ok(DataRange::Complement(Box::new(parse_data_range(kids[0])?)))
        }
        "DataOneOf" => {
            let lits: Result<Vec<sroiq_syntax::datatype::Literal>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_literal(c))
                .collect();
            Ok(DataRange::OneOf(lits?))
        }
        "DatatypeRestriction" => {
            let kids = elem.element_children();
            if kids.is_empty() {
                return Err(XmlParseError::Structure(
                    "DatatypeRestriction missing base Datatype".into(),
                ));
            }
            let base_iri = kids[0].iri()?;
            let base = Datatype::from_iri(&base_iri);
            let mut facets = Vec::new();
            for facet_elem in &kids[1..] {
                if facet_elem.name != "FacetRestriction" {
                    return Err(XmlParseError::Structure(format!(
                        "DatatypeRestriction child must be FacetRestriction, got `{}`",
                        facet_elem.name
                    )));
                }
                let facet_iri = facet_elem.attribute("facet").ok_or_else(|| {
                    XmlParseError::Structure("FacetRestriction missing `facet` attribute".into())
                })?;
                let facet = Facet::from_iri(facet_iri).ok_or_else(|| {
                    XmlParseError::Structure(format!("unknown facet IRI `{facet_iri}`"))
                })?;
                let value_kids = facet_elem.element_children();
                if value_kids.is_empty() {
                    return Err(XmlParseError::Structure(
                        "FacetRestriction missing value".into(),
                    ));
                }
                let value = parse_literal(value_kids[0])?;
                facets.push((facet, value));
            }
            Ok(DataRange::Restriction { base, facets })
        }
        other => Err(XmlParseError::Structure(format!(
            "unsupported data-range element `{other}`"
        ))),
    }
}

fn parse_role(o: &mut Ontology, elem: &XmlElement) -> Result<Role, XmlParseError> {
    match elem.name.as_str() {
        "ObjectProperty" => {
            let iri = elem.iri()?;
            if iri == "http://www.w3.org/2002/07/owl#topObjectProperty" {
                return Ok(Role::Top);
            }
            let r = o.interner_mut().intern_role(&iri);
            Ok(Role::Atomic(r))
        }
        "ObjectInverseOf" => {
            let kids = elem.element_children();
            if kids.len() != 1 {
                return Err(XmlParseError::Structure(
                    "ObjectInverseOf expects 1 child".into(),
                ));
            }
            let inner = parse_role(o, kids[0])?;
            match inner {
                Role::Atomic(r) => Ok(Role::Inverse(r)),
                Role::Inverse(r) => Ok(Role::Atomic(r)),
                Role::Top => Ok(Role::Top),
            }
        }
        other => Err(XmlParseError::Structure(format!(
            "unsupported role element `{other}`"
        ))),
    }
}

fn parse_sub_role(o: &mut Ontology, elem: &XmlElement) -> Result<SubRoleExpression, XmlParseError> {
    match elem.name.as_str() {
        "ObjectPropertyChain" => {
            let roles: Result<Vec<Role>, _> = elem
                .element_children()
                .iter()
                .map(|c| parse_role(o, c))
                .collect();
            Ok(SubRoleExpression::Chain(roles?))
        }
        _ => Ok(SubRoleExpression::Role(parse_role(o, elem)?)),
    }
}

fn parse_individual(
    o: &mut Ontology,
    elem: &XmlElement,
) -> Result<sroiq_syntax::IndividualName, XmlParseError> {
    match elem.name.as_str() {
        "NamedIndividual" => {
            let iri = elem.iri()?;
            Ok(o.interner_mut().intern_individual(&iri))
        }
        "AnonymousIndividual" => {
            let node_id = elem.attribute("nodeID").ok_or_else(|| {
                XmlParseError::Structure("<AnonymousIndividual> missing nodeID attribute".into())
            })?;
            let label = node_id.strip_prefix("_:").unwrap_or(node_id);
            if label.is_empty() {
                return Err(XmlParseError::Structure(
                    "<AnonymousIndividual> has an empty nodeID".into(),
                ));
            }
            Ok(o.interner_mut()
                .intern_anonymous_individual_with_label(label))
        }
        other => Err(XmlParseError::Structure(format!(
            "expected NamedIndividual or AnonymousIndividual, got `{other}`"
        ))),
    }
}

fn parse_element_streaming<'a>(
    lexer: &mut XmlLexer<'a>,
    name: &'a str,
    attrs: Vec<(&'a str, std::borrow::Cow<'a, str>)>,
    self_closing: bool,
) -> Result<XmlElement, XmlParseError> {
    let owned_attrs: Vec<(String, String)> = attrs
        .into_iter()
        .map(|(k, v)| (k.to_string(), v.into_owned()))
        .collect();
    if self_closing {
        return Ok(XmlElement {
            name: name.to_string(),
            attrs: owned_attrs,
            children: Vec::new(),
        });
    }
    let mut children: Vec<XmlNode> = Vec::new();
    loop {
        let Some(tok) = lexer.next_token()? else {
            return Err(XmlParseError::Lex(format!("unclosed element <{name}>")));
        };
        match tok {
            XmlToken::ElementClose(close_name) => {
                if close_name == name {
                    return Ok(XmlElement {
                        name: name.to_string(),
                        attrs: owned_attrs,
                        children,
                    });
                }
                return Err(XmlParseError::Lex(format!(
                    "mismatched close tag </{close_name}> in <{name}>"
                )));
            }
            XmlToken::ElementOpen {
                name: child_name,
                attrs: child_attrs,
                self_closing: child_self_closing,
            } => {
                // Drop semantically inert `<Annotation>` subtrees on the fly
                // without building intermediate DOM nodes.
                if child_name == "Annotation" {
                    if !child_self_closing {
                        lexer.skip_element_body("Annotation")?;
                    }
                    continue;
                }
                let child =
                    parse_element_streaming(lexer, child_name, child_attrs, child_self_closing)?;
                children.push(XmlNode::Element(child));
            }
            XmlToken::Text(s) => {
                if !s.trim().is_empty() {
                    children.push(XmlNode::Text(s.into_owned()));
                }
            }
            XmlToken::ProcessingInstruction => {}
        }
    }
}

#[derive(Debug)]
enum XmlNode {
    Element(XmlElement),
    Text(String),
}

#[derive(Debug)]
struct XmlElement {
    name: String,
    attrs: Vec<(String, String)>,
    children: Vec<XmlNode>,
}

impl XmlElement {
    fn iri(&self) -> Result<String, XmlParseError> {
        self.attribute("IRI").map(str::to_string).ok_or_else(|| {
            XmlParseError::Structure(format!("<{}> missing IRI attribute", self.name))
        })
    }
    fn attribute(&self, name: &str) -> Option<&str> {
        self.attrs
            .iter()
            .find_map(|(k, v)| if k == name { Some(v.as_str()) } else { None })
    }
    fn children(&self) -> impl Iterator<Item = &XmlElement> {
        self.children.iter().filter_map(|n| match n {
            XmlNode::Element(e) => Some(e),
            _ => None,
        })
    }
    /// Element children, skipping Annotation wrappers. HermiT,
    /// Pellet, and the OWL API attach `<Annotation>` children to
    /// every axiom; semantically inert for reasoning, so the parser
    /// drops them here so per-axiom child-count assertions still
    /// hold.
    fn element_children(&self) -> Vec<&XmlElement> {
        self.children().filter(|c| c.name != "Annotation").collect()
    }
    fn text_content(&self) -> String {
        self.children
            .iter()
            .filter_map(|n| match n {
                XmlNode::Text(s) => Some(s.trim()),
                _ => None,
            })
            .collect::<Vec<_>>()
            .join("")
    }
}

#[derive(Debug)]
enum XmlToken<'a> {
    ElementOpen {
        name: &'a str,
        attrs: Vec<(&'a str, std::borrow::Cow<'a, str>)>,
        self_closing: bool,
    },
    ElementClose(&'a str),
    Text(std::borrow::Cow<'a, str>),
    ProcessingInstruction,
}

struct XmlLexer<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> XmlLexer<'a> {
    fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    fn next_token(&mut self) -> Result<Option<XmlToken<'a>>, XmlParseError> {
        self.skip_comment_or_doctype();
        if self.pos >= self.src.len() {
            return Ok(None);
        }
        let bytes = self.src.as_bytes();
        if bytes[self.pos] == b'<' {
            if self.starts_with("<?") {
                self.skip_pi()?;
                Ok(Some(XmlToken::ProcessingInstruction))
            } else if self.starts_with("</") {
                Ok(Some(XmlToken::ElementClose(self.read_close_tag()?)))
            } else {
                Ok(Some(self.read_open_tag()?))
            }
        } else {
            Ok(Some(XmlToken::Text(self.read_text())))
        }
    }

    /// Skip the balanced body of an already-opened element without allocating
    /// any attribute vectors, unescaped strings, or DOM nodes.
    fn skip_element_body(&mut self, expected_root: &str) -> Result<(), XmlParseError> {
        let mut depth: usize = 1;
        while depth > 0 {
            self.skip_comment_or_doctype();
            if self.pos >= self.src.len() {
                return Err(XmlParseError::Lex(format!(
                    "unclosed element <{expected_root}>"
                )));
            }
            let bytes = self.src.as_bytes();
            if bytes[self.pos] == b'<' {
                if self.starts_with("<?") {
                    self.skip_pi()?;
                } else if self.starts_with("</") {
                    let close_name = self.read_close_tag()?;
                    depth -= 1;
                    if depth == 0 && close_name != expected_root {
                        return Err(XmlParseError::Lex(format!(
                            "mismatched close tag </{close_name}> in <{expected_root}>"
                        )));
                    }
                } else {
                    let self_closing = self.skip_open_tag()?;
                    if !self_closing {
                        depth += 1;
                    }
                }
            } else {
                while self.pos < self.src.len() && bytes[self.pos] != b'<' {
                    self.pos += 1;
                }
            }
        }
        Ok(())
    }

    fn skip_open_tag(&mut self) -> Result<bool, XmlParseError> {
        self.pos += 1; // skip '<'
        let bytes = self.src.as_bytes();
        while self.pos < self.src.len() {
            match bytes[self.pos] {
                b'"' => {
                    self.pos += 1;
                    while self.pos < self.src.len() && bytes[self.pos] != b'"' {
                        self.pos += 1;
                    }
                    if self.pos >= self.src.len() {
                        return Err(XmlParseError::Lex("unterminated attribute value".into()));
                    }
                    self.pos += 1;
                }
                b'/' if self.pos + 1 < self.src.len() && bytes[self.pos + 1] == b'>' => {
                    self.pos += 2;
                    return Ok(true);
                }
                b'>' => {
                    self.pos += 1;
                    return Ok(false);
                }
                _ => self.pos += 1,
            }
        }
        Err(XmlParseError::Lex("unterminated element tag".into()))
    }

    fn skip_comment_or_doctype(&mut self) {
        // Collapse comments <!-- ... --> and DOCTYPE declarations.
        loop {
            self.skip_whitespace();
            if self.starts_with("<!--") {
                let end = self.src[self.pos..]
                    .find("-->")
                    .map(|i| self.pos + i + 3)
                    .unwrap_or(self.src.len());
                self.pos = end;
            } else if self.starts_with("<!") {
                let end = self.src[self.pos..]
                    .find('>')
                    .map(|i| self.pos + i + 1)
                    .unwrap_or(self.src.len());
                self.pos = end;
            } else {
                break;
            }
        }
    }

    fn starts_with(&self, prefix: &str) -> bool {
        self.src[self.pos..].starts_with(prefix)
    }

    fn skip_whitespace(&mut self) {
        let bytes = self.src.as_bytes();
        while self.pos < self.src.len() && bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn skip_pi(&mut self) -> Result<(), XmlParseError> {
        // Consume up to '?>'.
        let end = self.src[self.pos..]
            .find("?>")
            .ok_or_else(|| XmlParseError::Lex("unterminated processing instruction".into()))?;
        self.pos = self.pos + end + 2;
        Ok(())
    }

    fn read_close_tag(&mut self) -> Result<&'a str, XmlParseError> {
        // Consume "</name>".
        self.pos += 2; // skip "</"
        let bytes = self.src.as_bytes();
        let name_start = self.pos;
        while self.pos < self.src.len()
            && bytes[self.pos] != b'>'
            && !bytes[self.pos].is_ascii_whitespace()
        {
            self.pos += 1;
        }
        let name = &self.src[name_start..self.pos];
        // Skip whitespace and >.
        while self.pos < self.src.len() && bytes[self.pos] != b'>' {
            self.pos += 1;
        }
        if self.pos < self.src.len() {
            self.pos += 1;
        } else {
            return Err(XmlParseError::Lex(format!("unterminated </{name}>")));
        }
        Ok(name)
    }

    fn read_open_tag(&mut self) -> Result<XmlToken<'a>, XmlParseError> {
        // Consume "<name attr=\"...\" ... (/?)>".
        self.pos += 1; // skip "<"
        let bytes = self.src.as_bytes();
        let name_start = self.pos;
        while self.pos < self.src.len()
            && !bytes[self.pos].is_ascii_whitespace()
            && bytes[self.pos] != b'>'
            && bytes[self.pos] != b'/'
        {
            self.pos += 1;
        }
        let name = &self.src[name_start..self.pos];
        let mut attrs = Vec::new();
        loop {
            self.skip_whitespace();
            if self.pos >= self.src.len() {
                return Err(XmlParseError::Lex(format!("unterminated <{name}>")));
            }
            let bytes = self.src.as_bytes();
            if bytes[self.pos] == b'/'
                && self.pos + 1 < self.src.len()
                && bytes[self.pos + 1] == b'>'
            {
                self.pos += 2;
                return Ok(XmlToken::ElementOpen {
                    name,
                    attrs,
                    self_closing: true,
                });
            }
            if bytes[self.pos] == b'>' {
                self.pos += 1;
                return Ok(XmlToken::ElementOpen {
                    name,
                    attrs,
                    self_closing: false,
                });
            }
            // attribute_name = "value"
            let attr_start = self.pos;
            while self.pos < self.src.len()
                && bytes[self.pos] != b'='
                && !bytes[self.pos].is_ascii_whitespace()
                && bytes[self.pos] != b'>'
                && bytes[self.pos] != b'/'
            {
                self.pos += 1;
            }
            if self.pos == attr_start {
                return Err(XmlParseError::Lex(format!(
                    "malformed attribute in <{name}>"
                )));
            }
            let attr_name = &self.src[attr_start..self.pos];
            self.skip_whitespace();
            if self.pos >= self.src.len() || self.src.as_bytes()[self.pos] != b'=' {
                return Err(XmlParseError::Lex(format!(
                    "missing `=` after attribute `{attr_name}` in <{name}>"
                )));
            }
            self.pos += 1; // skip '='
            self.skip_whitespace();
            if self.pos >= self.src.len() || self.src.as_bytes()[self.pos] != b'"' {
                return Err(XmlParseError::Lex(format!(
                    "expected `\"` for attribute `{attr_name}` in <{name}>"
                )));
            }
            self.pos += 1;
            let val_start = self.pos;
            while self.pos < self.src.len() && self.src.as_bytes()[self.pos] != b'"' {
                self.pos += 1;
            }
            if self.pos >= self.src.len() {
                return Err(XmlParseError::Lex(format!(
                    "unterminated attribute value for `{attr_name}` in <{name}>"
                )));
            }
            let raw = &self.src[val_start..self.pos];
            self.pos += 1; // skip closing '"'
            attrs.push((attr_name, unescape_xml_cow(raw)));
        }
    }

    fn read_text(&mut self) -> std::borrow::Cow<'a, str> {
        let start = self.pos;
        while self.pos < self.src.len() && self.src.as_bytes()[self.pos] != b'<' {
            self.pos += 1;
        }
        unescape_xml_cow(&self.src[start..self.pos])
    }
}

fn unescape_xml_cow(s: &str) -> std::borrow::Cow<'_, str> {
    if !s.contains('&') {
        return std::borrow::Cow::Borrowed(s);
    }
    std::borrow::Cow::Owned(
        s.replace("&lt;", "<")
            .replace("&gt;", ">")
            .replace("&quot;", "\"")
            .replace("&apos;", "'")
            .replace("&amp;", "&"),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Concept};

    /// Find a `SubClassOf(Named, Named)` whose sides resolve to the given IRIs.
    fn has_named_subclassof(o: &Ontology, sub_iri: &str, sup_iri: &str) -> bool {
        let i = o.interner();
        o.axioms_slice().iter().any(|ax| {
            matches!(ax, Axiom::SubClassOf(Concept::Named(s), Concept::Named(p))
                if i.resolve_concept(*s) == Some(sub_iri) && i.resolve_concept(*p) == Some(sup_iri))
        })
    }

    #[test]
    fn owlapi_abbreviated_iris_resolve_via_prefixes() {
        // The form OWL API / Protégé / ORE emit: <Prefix> + abbreviatedIRI.
        let owx = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://ex">
  <Prefix name="" IRI="http://ex#"/>
  <Prefix name="owl" IRI="http://www.w3.org/2002/07/owl#"/>
  <Declaration><Class abbreviatedIRI=":A"/></Declaration>
  <Declaration><Class abbreviatedIRI=":B"/></Declaration>
  <SubClassOf>
    <Class abbreviatedIRI=":A"/>
    <Class abbreviatedIRI=":B"/>
  </SubClassOf>
</Ontology>"#;
        let o = parse_owlxml(owx).expect("parse abbreviatedIRI OWL/XML");
        assert!(
            has_named_subclassof(&o, "http://ex#A", "http://ex#B"),
            ":A ⊑ :B must resolve to http://ex#A ⊑ http://ex#B; got {:?}",
            o.axioms_slice()
        );
    }

    #[test]
    fn relative_iris_resolve_against_xml_base() {
        let owx = r##"<Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://ex#">
  <SubClassOf><Class IRI="A"/><Class IRI="#B"/></SubClassOf>
</Ontology>"##;
        let o = parse_owlxml(owx).expect("parse xml:base OWL/XML");
        // "A" appends to the base; "#B" replaces the base fragment.
        assert!(
            has_named_subclassof(&o, "http://ex#A", "http://ex#B"),
            "relative IRIs must resolve against xml:base; got {:?}",
            o.axioms_slice()
        );
    }

    #[test]
    fn absolute_iris_are_untouched_by_base() {
        let owx = r#"<Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://ex#">
  <SubClassOf><Class IRI="http://other#A"/><Class IRI="http://other#B"/></SubClassOf>
</Ontology>"#;
        let o = parse_owlxml(owx).expect("parse");
        assert!(
            has_named_subclassof(&o, "http://other#A", "http://other#B"),
            "absolute IRIs must NOT be rewritten by xml:base; got {:?}",
            o.axioms_slice()
        );
    }

    #[test]
    fn unknown_prefix_is_a_clean_error() {
        let owx = r#"<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <Declaration><Class abbreviatedIRI="bogus:A"/></Declaration>
</Ontology>"#;
        let err = parse_owlxml(owx).unwrap_err();
        assert!(
            format!("{err:?}").contains("bogus"),
            "undeclared prefix should error mentioning it; got {err:?}"
        );
    }

    #[test]
    fn empty_ontology_emits_well_formed_xml() {
        let o = Ontology::new();
        let xml = emit_owlxml(&o);
        assert!(xml.starts_with("<?xml"));
        assert!(xml.contains("<Ontology"));
        assert!(xml.ends_with("</Ontology>\n"));
    }

    #[test]
    fn subclass_axiom_emits_subclassof_element() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("http://x.org/A");
        let b = o.interner_mut().intern_concept("http://x.org/B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let xml = emit_owlxml(&o);
        assert!(xml.contains("<SubClassOf>"));
        assert!(xml.contains("<Class IRI=\"http://x.org/A\"/>"));
        assert!(xml.contains("<Class IRI=\"http://x.org/B\"/>"));
    }

    #[test]
    fn class_assertion_emits_named_individual() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("http://x.org/Person");
        let alice = o.interner_mut().intern_individual("http://x.org/alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let xml = emit_owlxml(&o);
        assert!(xml.contains("<ClassAssertion>"));
        assert!(xml.contains("<NamedIndividual IRI=\"http://x.org/alice\"/>"));
    }

    #[test]
    fn anonymous_individuals_emit_as_node_ids_and_roundtrip_identity() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("http://x.org/Person");
        let knows = o.interner_mut().intern_role("http://x.org/knows");
        let blank = o
            .interner_mut()
            .intern_anonymous_individual_with_label("b0");
        let named = o.interner_mut().intern_individual("b0");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), blank));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(knows),
            blank,
            named,
        ));

        let xml = emit_owlxml(&o);
        assert!(xml.contains("<AnonymousIndividual nodeID=\"b0\"/>"));
        assert!(!xml.contains("<Declaration><NamedIndividual IRI=\"_:b0\""));
        let parsed = parse_owlxml(&xml).expect("anonymous OWL/XML must reparse");
        let axioms: Vec<_> = parsed.axioms().map(|(_, axiom)| axiom).collect();
        let parsed_blank = match axioms[0] {
            Axiom::ClassAssertion(_, individual) => *individual,
            other => panic!("unexpected first axiom: {other:?}"),
        };
        let (subject, object) = match axioms[1] {
            Axiom::ObjectPropertyAssertion(_, subject, object) => (*subject, *object),
            other => panic!("unexpected second axiom: {other:?}"),
        };
        assert_eq!(parsed_blank, subject);
        assert!(parsed.interner().is_anonymous_individual(parsed_blank));
        assert!(!parsed.interner().is_anonymous_individual(object));
        assert_eq!(parsed.interner().resolve_individual(object), Some("b0"));
    }

    #[test]
    fn intersection_emits_object_intersection_of() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("http://x.org/A");
        let b = o.interner_mut().intern_concept("http://x.org/B");
        let c = o.interner_mut().intern_concept("http://x.org/C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(b)]),
            Concept::named(c),
        ));
        let xml = emit_owlxml(&o);
        assert!(xml.contains("<ObjectIntersectionOf>"));
    }

    #[test]
    fn special_characters_in_iri_are_escaped() {
        let mut o = Ontology::new();
        let weird = o.interner_mut().intern_concept("http://x.org/<>&\"'unsafe");
        let target = o.interner_mut().intern_concept("http://x.org/safe");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(weird),
            Concept::named(target),
        ));
        let xml = emit_owlxml(&o);
        assert!(xml.contains("&lt;"));
        assert!(xml.contains("&gt;"));
        assert!(xml.contains("&amp;"));
        assert!(xml.contains("&quot;"));
        assert!(xml.contains("&apos;"));
        // The raw unsafe characters must NOT appear in the IRI value.
        assert!(!xml.contains("<>&\"'unsafe"));
    }

    #[test]
    fn property_chain_emits_object_property_chain() {
        let mut o = Ontology::new();
        let r1 = o.interner_mut().intern_role("http://x.org/R1");
        let r2 = o.interner_mut().intern_role("http://x.org/R2");
        let s = o.interner_mut().intern_role("http://x.org/S");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        let xml = emit_owlxml(&o);
        assert!(xml.contains("<SubObjectPropertyOf>"));
        assert!(xml.contains("<ObjectPropertyChain>"));
    }

    #[test]
    fn pizza_toy_corpus_emits_well_formed_xml() {
        // Smoke test on the pizza-toy fixture: real-world axiom
        // shapes (existential, intersection, equivalence). We don't
        // assert specific structure — just that the emitter doesn't
        // panic and that the output is well-formed enough to start
        // and end with the right elements.
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/pizza-toy/ontology.ofn");
        let text = std::fs::read_to_string(&path).expect("pizza-toy fixture must be readable");
        let o = crate::ofn::parse(&text).expect("pizza-toy must parse");
        let xml = emit_owlxml(&o);
        assert!(xml.starts_with("<?xml"));
        assert!(xml.contains("<Ontology"));
        assert!(xml.ends_with("</Ontology>\n"));
        // Check that a typical class declaration survives.
        assert!(xml.contains("<Declaration><Class"));
    }

    #[test]
    fn has_key_emits_grouping() {
        let mut o = Ontology::new();
        let c = o.interner_mut().intern_concept("http://x.org/Person");
        let r = o.interner_mut().intern_role("http://x.org/hasPassport");
        let p = o.interner_mut().intern_data_property("http://x.org/ssn");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![Role::Atomic(r)],
            vec![p],
        ));
        let xml = emit_owlxml(&o);
        assert!(xml.contains("<HasKey>"));
        assert!(xml.contains("<DataProperty IRI=\"http://x.org/ssn\"/>"));
    }

    #[test]
    fn parse_emit_round_trip_subclass() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("http://x.org/A");
        let b = o.interner_mut().intern_concept("http://x.org/B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let xml = emit_owlxml(&o);
        let parsed = parse_owlxml(&xml).unwrap();
        // Same number of SubClassOf axioms.
        let count_subclass = |o: &Ontology| {
            o.axioms()
                .filter(|(_, a)| matches!(a, Axiom::SubClassOf(..)))
                .count()
        };
        assert_eq!(count_subclass(&o), count_subclass(&parsed));
    }

    #[test]
    fn dl_safe_rule_round_trips_through_owlxml() {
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
        let xml = emit_owlxml(&original);
        let reparsed = parse_owlxml(&xml).expect("emitted rule OWL/XML must reparse");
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
    fn dl_safe_rule_rejects_head_only_variables_in_owlxml() {
        let xml = r#"<Ontology xmlns="http://www.w3.org/2002/07/owl#">
          <DLSafeRule>
            <Body><ClassAtom><Class IRI="urn:ex:A"/><Variable IRI="urn:ex:x"/></ClassAtom></Body>
            <Head><ClassAtom><Class IRI="urn:ex:B"/><Variable IRI="urn:ex:y"/></ClassAtom></Head>
          </DLSafeRule>
        </Ontology>"#;
        let error = parse_owlxml(xml).expect_err("head-only variable must be rejected");
        assert!(error.to_string().contains("head variables"), "{error}");
    }

    #[test]
    fn parse_class_assertion() {
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <ClassAssertion>
    <Class IRI="http://x.org/Person"/>
    <NamedIndividual IRI="http://x.org/alice"/>
  </ClassAssertion>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        assert!(
            o.axioms()
                .any(|(_, a)| matches!(a, Axiom::ClassAssertion(..)))
        );
    }

    #[test]
    fn parse_object_property_assertion_and_individuals() {
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <ObjectPropertyAssertion>
    <ObjectProperty IRI="http://x.org/knows"/>
    <NamedIndividual IRI="http://x.org/alice"/>
    <NamedIndividual IRI="http://x.org/bob"/>
  </ObjectPropertyAssertion>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn parse_intersection_subclass() {
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <SubClassOf>
    <ObjectIntersectionOf>
      <Class IRI="http://x.org/Female"/>
      <Class IRI="http://x.org/Parent"/>
    </ObjectIntersectionOf>
    <Class IRI="http://x.org/Mother"/>
  </SubClassOf>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        let kinds: Vec<_> = o.axioms().map(|(_, a)| a.kind()).collect();
        assert!(kinds.contains(&"SubClassOf"));
    }

    #[test]
    fn pizza_toy_round_trips_through_owlxml() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap()
            .join("corpus/pizza-toy/ontology.ofn");
        let text = std::fs::read_to_string(&path).expect("pizza-toy must be readable");
        let original = crate::ofn::parse(&text).expect("pizza-toy must parse");
        let xml = emit_owlxml(&original);
        let reparsed = parse_owlxml(&xml).expect("emitted OWL/XML must reparse");
        // Axiom counts must match (modulo declarations the OFN parser
        // treats as no-ops).
        assert_eq!(
            original.len(),
            reparsed.len(),
            "pizza-toy axiom count must round-trip through OWL/XML"
        );
    }

    #[test]
    fn parse_skips_annotation_children_on_axioms() {
        // HermiT, Pellet, and the OWL API attach `<Annotation>`
        // children to every axiom. The parser must skip them, not
        // count them as positional axiom arguments.
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <SubClassOf>
    <Annotation>
      <AnnotationProperty IRI="http://www.w3.org/2000/01/rdf-schema#comment"/>
      <Literal datatypeIRI="http://www.w3.org/2001/XMLSchema#string">a comment</Literal>
    </Annotation>
    <Class IRI="http://x.org/A"/>
    <Class IRI="http://x.org/B"/>
  </SubClassOf>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn parse_data_some_values_from() {
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <SubClassOf>
    <Class IRI="http://x.org/Adult"/>
    <DataSomeValuesFrom>
      <DataProperty IRI="http://x.org/age"/>
      <DatatypeRestriction>
        <Datatype IRI="http://www.w3.org/2001/XMLSchema#integer"/>
        <FacetRestriction facet="http://www.w3.org/2001/XMLSchema#minInclusive">
          <Literal datatypeIRI="http://www.w3.org/2001/XMLSchema#integer">18</Literal>
        </FacetRestriction>
      </DatatypeRestriction>
    </DataSomeValuesFrom>
  </SubClassOf>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn parse_data_max_cardinality_with_default_range() {
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <SubClassOf>
    <Class IRI="http://x.org/Person"/>
    <DataMaxCardinality cardinality="1">
      <DataProperty IRI="http://x.org/age"/>
    </DataMaxCardinality>
  </SubClassOf>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn parse_self_closing_declaration() {
        let xml = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#">
  <Declaration><Class IRI="http://x.org/A"/></Declaration>
</Ontology>"#;
        let o = parse_owlxml(xml).unwrap();
        // Declarations don't add axioms but should intern.
        assert_eq!(o.len(), 0);
    }

    #[test]
    fn parse_owlxml_reader_matches_slice_across_tiny_chunks_and_annotations() {
        let xml = concat!(
            "\u{feff}<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n",
            "<!-- top comment with <fake> tags -->\n",
            "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://example.org/base/\">\n",
            "  <Prefix name=\"ex\" IRI=\"http://example.org/ns#\"/>\n",
            "  <AnnotationAssertion>\n",
            "    <Annotation><AnnotationProperty IRI=\"http://www.w3.org/2000/01/rdf-schema#seeAlso\"/><Literal>nested</Literal></Annotation>\n",
            "    <AnnotationProperty IRI=\"http://www.w3.org/2000/01/rdf-schema#comment\"/>\n",
            "    <IRI>http://example.org/ns#A</IRI>\n",
            "    <Literal>Ignored annotation with &lt;nested&gt; and \"quoted\"</Literal>\n",
            "  </AnnotationAssertion>\n",
            "  <SubClassOf>\n",
            "    <Annotation><AnnotationProperty IRI=\"http://www.w3.org/2000/01/rdf-schema#label\"/><Literal>lbl</Literal></Annotation>\n",
            "    <Class abbreviatedIRI=\"ex:Alpha\"/>\n",
            "    <Class IRI=\"#Beta\"/>\n",
            "  </SubClassOf>\n",
            "  <ClassAssertion>\n",
            "    <Class abbreviatedIRI=\"ex:Alpha\"/>\n",
            "    <NamedIndividual IRI=\"ind1\"/>\n",
            "  </ClassAssertion>\n",
            "</Ontology>\n"
        );
        let expected = parse_owlxml(xml.trim_start_matches('\u{feff}')).unwrap();
        let tiny_reader = std::io::BufReader::with_capacity(7, std::io::Cursor::new(xml.as_bytes()));
        let streamed = parse_owlxml_reader(tiny_reader).unwrap();
        assert_eq!(streamed.len(), expected.len());
        assert_eq!(
            crate::emit::emit(&streamed),
            crate::emit::emit(&expected)
        );
    }
}
