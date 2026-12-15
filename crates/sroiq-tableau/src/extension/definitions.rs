use super::{Budget, ExtensionMiss};
use sroiq_syntax::datatype::{
    DataRange, Datatype, DatatypeDefinitionError, resolve_user_datatypes_checked,
};
use sroiq_syntax::{Axiom, FxMap, Ontology};

const MAX_DEFINITION_NODES: usize = 4_096;

pub(super) struct Definitions {
    pub(super) ranges: FxMap<String, DataRange>,
}

impl Definitions {
    pub(super) fn collect(
        source: &Ontology,
        budget: &mut Budget<'_>,
    ) -> Result<Self, ExtensionMiss> {
        let mut ranges = FxMap::default();
        for (_, axiom) in source.axioms() {
            let Axiom::DatatypeDefinition(datatype, range) = axiom else {
                continue;
            };
            budget.step()?;
            if datatype.is_language_string() {
                return Err(ExtensionMiss::Unsupported);
            }
            let Datatype::Custom(iri) = datatype else {
                return Err(ExtensionMiss::Unsupported);
            };
            budget.charge(iri.len().saturating_add(64))?;
            if ranges.insert(iri.clone(), range.clone()).is_some() {
                return Err(ExtensionMiss::Unsupported);
            }
        }
        let definitions = Self { ranges };
        // Validate every declaration, including currently unused aliases. This
        // rejects cycles and unresolved names before either proposal or replay.
        for iri in definitions.ranges.keys() {
            budget.step()?;
            definitions.resolve(&DataRange::Datatype(Datatype::Custom(iri.clone())), budget)?;
        }
        Ok(definitions)
    }

    pub(super) fn resolve(
        &self,
        range: &DataRange,
        budget: &mut Budget<'_>,
    ) -> Result<DataRange, ExtensionMiss> {
        let resolved = resolve_user_datatypes_checked(
            range,
            &self.ranges,
            budget.limits.depth,
            MAX_DEFINITION_NODES.min(budget.limits.source_nodes),
        )
        .map_err(|error| match error {
            DatatypeDefinitionError::Depth | DatatypeDefinitionError::Nodes => {
                ExtensionMiss::Budget
            }
            DatatypeDefinitionError::Unknown(_)
            | DatatypeDefinitionError::Cycle(_)
            | DatatypeDefinitionError::UnsupportedRestrictionBase(_) => ExtensionMiss::Unsupported,
        })?;
        budget.charge(std::mem::size_of::<DataRange>())?;
        Ok(resolved.range)
    }
}
