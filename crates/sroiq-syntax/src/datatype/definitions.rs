//! Bounded unfolding for OWL `DatatypeDefinition` references.
//!
//! The resolver is syntax-only: callers retain authority over which source
//! axioms populate the definition map and how failures become `Unknown`.

use super::{DataRange, Datatype};
use crate::FxMap;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DatatypeDefinitionError {
    Unknown(String),
    Cycle(String),
    Depth,
    Nodes,
    UnsupportedRestrictionBase(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedDataRange {
    pub range: DataRange,
    /// Definition IRIs used transitively while producing `range`.
    pub definitions: BTreeSet<String>,
}

struct Resolver<'a> {
    definitions: &'a FxMap<String, DataRange>,
    depth_limit: usize,
    node_limit: usize,
    nodes: usize,
    stack: Vec<String>,
    memo: FxMap<String, ResolvedDataRange>,
}

impl Resolver<'_> {
    fn node(&mut self, depth: usize) -> Result<(), DatatypeDefinitionError> {
        if depth > self.depth_limit {
            return Err(DatatypeDefinitionError::Depth);
        }
        self.nodes = self
            .nodes
            .checked_add(1)
            .ok_or(DatatypeDefinitionError::Nodes)?;
        if self.nodes > self.node_limit {
            return Err(DatatypeDefinitionError::Nodes);
        }
        Ok(())
    }

    fn datatype(
        &mut self,
        iri: &str,
        depth: usize,
    ) -> Result<ResolvedDataRange, DatatypeDefinitionError> {
        self.node(depth)?;
        if let Some(resolved) = self.memo.get(iri) {
            return Ok(resolved.clone());
        }
        if self.stack.iter().any(|active| active == iri) {
            return Err(DatatypeDefinitionError::Cycle(iri.to_owned()));
        }
        let definition = self
            .definitions
            .get(iri)
            .ok_or_else(|| DatatypeDefinitionError::Unknown(iri.to_owned()))?
            .clone();
        self.stack.push(iri.to_owned());
        let mut resolved = self.range(&definition, depth + 1)?;
        let popped = self.stack.pop();
        debug_assert_eq!(popped.as_deref(), Some(iri));
        resolved.definitions.insert(iri.to_owned());
        self.memo.insert(iri.to_owned(), resolved.clone());
        Ok(resolved)
    }

    fn range(
        &mut self,
        range: &DataRange,
        depth: usize,
    ) -> Result<ResolvedDataRange, DatatypeDefinitionError> {
        self.node(depth)?;
        let mut used = BTreeSet::new();
        let range = match range {
            // `rdf:langString` is represented by `Datatype::Custom` for
            // compatibility with the existing public enum, but it is a
            // built-in OWL datatype rather than a user definition.
            DataRange::Datatype(datatype) if datatype.is_language_string() => range.clone(),
            DataRange::Datatype(Datatype::Custom(iri)) => {
                return self.datatype(iri, depth + 1);
            }
            DataRange::Datatype(_) | DataRange::OneOf(_) => range.clone(),
            DataRange::Restriction { base, facets } => {
                if let Datatype::Custom(iri) = base {
                    return Err(DatatypeDefinitionError::UnsupportedRestrictionBase(
                        iri.clone(),
                    ));
                } else {
                    DataRange::Restriction {
                        base: base.clone(),
                        facets: facets.clone(),
                    }
                }
            }
            DataRange::Intersection(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for part in parts {
                    let resolved = self.range(part, depth + 1)?;
                    used.extend(resolved.definitions);
                    out.push(resolved.range);
                }
                DataRange::Intersection(out)
            }
            DataRange::Union(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for part in parts {
                    let resolved = self.range(part, depth + 1)?;
                    used.extend(resolved.definitions);
                    out.push(resolved.range);
                }
                DataRange::Union(out)
            }
            DataRange::Complement(inner) => {
                let resolved = self.range(inner, depth + 1)?;
                used.extend(resolved.definitions);
                DataRange::Complement(Box::new(resolved.range))
            }
        };
        Ok(ResolvedDataRange {
            range,
            definitions: used,
        })
    }
}

/// Resolve every custom datatype reference in `range` using `definitions`.
/// The operation is bounded before every recursive node and rejects cycles and
/// unknown names. Definitions cannot be facet bases: OWL 2 assigns them no
/// facet space.
pub fn resolve_user_datatypes_checked(
    range: &DataRange,
    definitions: &FxMap<String, DataRange>,
    depth_limit: usize,
    node_limit: usize,
) -> Result<ResolvedDataRange, DatatypeDefinitionError> {
    Resolver {
        definitions,
        depth_limit,
        node_limit,
        nodes: 0,
        stack: Vec::new(),
        memo: FxMap::default(),
    }
    .range(range, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datatype::{Facet, Literal};

    fn custom(name: &str) -> Datatype {
        Datatype::Custom(name.to_owned())
    }

    #[test]
    fn resolves_transitive_boolean_ranges_and_tracks_support() {
        let mut definitions = FxMap::default();
        definitions.insert(
            "urn:b".into(),
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![(Facet::MinInclusive, Literal::int_literal("2"))],
            },
        );
        definitions.insert(
            "urn:a".into(),
            DataRange::Union(vec![
                DataRange::Datatype(custom("urn:b")),
                DataRange::OneOf(vec![Literal::int_literal("9")]),
            ]),
        );
        let resolved = resolve_user_datatypes_checked(
            &DataRange::Complement(Box::new(DataRange::Datatype(custom("urn:a")))),
            &definitions,
            16,
            64,
        )
        .unwrap();
        assert_eq!(
            resolved.definitions,
            BTreeSet::from(["urn:a".to_owned(), "urn:b".to_owned()])
        );
        assert!(!format!("{:?}", resolved.range).contains("Custom"));
    }

    #[test]
    fn rejects_defined_datatypes_as_facet_bases() {
        let mut definitions = FxMap::default();
        definitions.insert(
            "urn:bounded".into(),
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![(Facet::MinInclusive, Literal::int_literal("0"))],
            },
        );
        assert!(matches!(
            resolve_user_datatypes_checked(
                &DataRange::Restriction {
                    base: custom("urn:bounded"),
                    facets: vec![(Facet::MaxInclusive, Literal::int_literal("4"))],
                },
                &definitions,
                16,
                64,
            ),
            Err(DatatypeDefinitionError::UnsupportedRestrictionBase(_))
        ));

        definitions.insert(
            "urn:union".into(),
            DataRange::Union(vec![
                DataRange::Datatype(Datatype::Integer),
                DataRange::Datatype(Datatype::String),
            ]),
        );
        assert!(matches!(
            resolve_user_datatypes_checked(
                &DataRange::Restriction {
                    base: custom("urn:union"),
                    facets: vec![(Facet::Length, Literal::int_literal("1"))],
                },
                &definitions,
                16,
                64,
            ),
            Err(DatatypeDefinitionError::UnsupportedRestrictionBase(_))
        ));
    }

    #[test]
    fn rejects_unknown_cycles_and_resource_exhaustion() {
        let mut definitions = FxMap::default();
        definitions.insert("urn:a".into(), DataRange::Datatype(custom("urn:b")));
        definitions.insert("urn:b".into(), DataRange::Datatype(custom("urn:a")));
        assert!(matches!(
            resolve_user_datatypes_checked(
                &DataRange::Datatype(custom("urn:a")),
                &definitions,
                16,
                64,
            ),
            Err(DatatypeDefinitionError::Cycle(_))
        ));
        assert!(matches!(
            resolve_user_datatypes_checked(
                &DataRange::Datatype(custom("urn:missing")),
                &definitions,
                16,
                64,
            ),
            Err(DatatypeDefinitionError::Unknown(_))
        ));
        assert!(matches!(
            resolve_user_datatypes_checked(
                &DataRange::Datatype(Datatype::Integer),
                &definitions,
                16,
                0,
            ),
            Err(DatatypeDefinitionError::Nodes)
        ));
    }

    #[test]
    fn preserves_builtin_lang_string_without_a_definition() {
        let lang_string =
            Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString");
        let range = DataRange::Datatype(lang_string);
        let resolved = resolve_user_datatypes_checked(&range, &FxMap::default(), 16, 64).unwrap();
        assert_eq!(resolved.range, range);
        assert!(resolved.definitions.is_empty());
    }
}
