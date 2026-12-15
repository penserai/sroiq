//! Checked conservative one-point extensions.
//!
//! Proposals in this module are untrusted.  Only [`verify::verify`] may mint a
//! [`CheckedTypeExtension`], after replaying every logical source axiom against
//! the proposed fresh point.  The certificate proves only a result (named
//! satisfiability or named non-subsumption); it is not an interpretation of the
//! source ontology and must never be exported as a model witness.

use crate::CancellationToken;
use sroiq_syntax::datatype::{Datatype, Literal};
use sroiq_syntax::{ConceptName, DataPropertyName, Ontology};
use std::mem::size_of;
use std::sync::Arc;

mod definitions;
mod facts;
mod propose;
mod verify;

#[cfg(test)]
mod tests;

pub(crate) use facts::CheckedExtensionFacts;
#[cfg(test)]
pub(crate) use propose::propose;
pub(crate) use propose::propose_with_budget;
#[cfg(test)]
pub(crate) use verify::verify;
pub(crate) use verify::{supports_source, verify_with_budget};

/// Per-transaction limits. These bounds cover every proposal alternative and
/// independent replay in one direct query or frontier build; they are not a
/// process-wide allocator quota.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ExtensionLimits {
    pub(crate) classes: usize,
    pub(crate) data_properties: usize,
    pub(crate) data_atoms: usize,
    pub(crate) axioms: usize,
    pub(crate) source_nodes: usize,
    pub(crate) alternatives: usize,
    pub(crate) work: usize,
    pub(crate) bytes: usize,
    pub(crate) depth: usize,
}

impl Default for ExtensionLimits {
    fn default() -> Self {
        Self {
            classes: 512,
            data_properties: 64,
            data_atoms: 64,
            axioms: 4096,
            source_nodes: 65_536,
            alternatives: 16,
            work: 1_000_000,
            bytes: 1024 * 1024,
            depth: 128,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ExtensionMiss {
    SourceMismatch,
    Malformed,
    Unsupported,
    Violated,
    Budget,
    Cancelled,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LocalDataAtom {
    pub(crate) property: DataPropertyName,
    pub(crate) value: Literal,
}

/// Untrusted candidate produced from the requested endpoints.
#[derive(Clone, Debug)]
pub(crate) struct TypeExtensionProposal {
    source: Arc<Ontology>,
    classes: Vec<ConceptName>,
    data: Vec<LocalDataAtom>,
    positive: ConceptName,
    negative: Option<ConceptName>,
}

impl TypeExtensionProposal {
    #[cfg(test)]
    pub(crate) fn untrusted(
        source: Arc<Ontology>,
        classes: Vec<ConceptName>,
        data: Vec<LocalDataAtom>,
        positive: ConceptName,
        negative: Option<ConceptName>,
    ) -> Self {
        Self {
            source,
            classes,
            data,
            positive,
            negative,
        }
    }
}

/// Sealed evidence that adding one fresh unnamed point preserves the exact
/// source and satisfies the requested named endpoints.
#[derive(Debug)]
pub(crate) struct CheckedTypeExtension {
    source: Arc<Ontology>,
    classes: Arc<[ConceptName]>,
    _data: Arc<[LocalDataAtom]>,
    positive: ConceptName,
    negative: Option<ConceptName>,
}

impl CheckedTypeExtension {
    /// Conservative dynamic-retention charge for caching this certificate.
    /// The source ontology is shared session authority and is deliberately not
    /// charged again; every allocation owned uniquely by the certificate is.
    pub(crate) fn retained_bytes(&self) -> usize {
        let arc_header = 2 * size_of::<usize>();
        let mut bytes = size_of::<Self>().saturating_add(arc_header);
        bytes = bytes.saturating_add(
            arc_header.saturating_add(self.classes.len().saturating_mul(size_of::<ConceptName>())),
        );
        bytes = bytes.saturating_add(
            arc_header.saturating_add(self._data.len().saturating_mul(size_of::<LocalDataAtom>())),
        );
        for atom in self._data.iter() {
            bytes = bytes.saturating_add(atom.value.lexical.capacity());
            bytes = bytes.saturating_add(atom.value.lang.as_ref().map_or(0, String::capacity));
            if let Datatype::Custom(iri) = &atom.value.datatype {
                bytes = bytes.saturating_add(iri.capacity());
            }
        }
        bytes
    }

    pub(crate) fn is_for(&self, source: &Arc<Ontology>) -> bool {
        Arc::ptr_eq(&self.source, source)
    }

    pub(crate) fn witnesses_satisfiable(&self, source: &Arc<Ontology>, class: ConceptName) -> bool {
        self.is_for(source) && self.positive == class && self.negative.is_none()
    }

    pub(crate) fn witnesses_non_subsumption(
        &self,
        source: &Arc<Ontology>,
        sub: ConceptName,
        sup: ConceptName,
    ) -> bool {
        self.is_for(source) && self.positive == sub && self.negative == Some(sup)
    }

    pub(crate) fn classes(&self) -> &[ConceptName] {
        &self.classes
    }

    #[cfg(test)]
    pub(crate) fn data(&self) -> &[LocalDataAtom] {
        &self._data
    }
}

pub(crate) struct Budget<'a> {
    limits: ExtensionLimits,
    token: Option<&'a CancellationToken>,
    work: usize,
    bytes: usize,
    nodes: usize,
    exhausted: bool,
}

impl<'a> Budget<'a> {
    pub(crate) fn new(limits: ExtensionLimits, token: Option<&'a CancellationToken>) -> Self {
        Self {
            limits,
            token,
            work: 0,
            bytes: 0,
            nodes: 0,
            exhausted: false,
        }
    }

    pub(crate) fn work(&self) -> usize {
        self.work
    }

    pub(crate) fn bytes(&self) -> usize {
        self.bytes
    }

    pub(crate) fn exhausted(&self) -> bool {
        self.exhausted
    }

    pub(crate) fn mark_exhausted(&mut self) {
        self.exhausted = true;
    }

    pub(crate) fn check(&self) -> Result<(), ExtensionMiss> {
        if self.token.is_some_and(CancellationToken::is_cancelled) {
            Err(ExtensionMiss::Cancelled)
        } else {
            Ok(())
        }
    }

    fn step(&mut self) -> Result<(), ExtensionMiss> {
        self.check()?;
        let Some(work) = self.work.checked_add(1) else {
            self.exhausted = true;
            return Err(ExtensionMiss::Budget);
        };
        self.work = work;
        if work > self.limits.work {
            self.exhausted = true;
            return Err(ExtensionMiss::Budget);
        }
        Ok(())
    }

    fn node(&mut self, depth: usize) -> Result<(), ExtensionMiss> {
        self.step()?;
        let Some(nodes) = self.nodes.checked_add(1) else {
            self.exhausted = true;
            return Err(ExtensionMiss::Budget);
        };
        self.nodes = nodes;
        if depth > self.limits.depth || self.nodes > self.limits.source_nodes {
            self.exhausted = true;
            return Err(ExtensionMiss::Budget);
        }
        Ok(())
    }

    fn charge(&mut self, bytes: usize) -> Result<(), ExtensionMiss> {
        let Some(total) = self.bytes.checked_add(bytes) else {
            self.exhausted = true;
            return Err(ExtensionMiss::Budget);
        };
        if total > self.limits.bytes {
            self.exhausted = true;
            return Err(ExtensionMiss::Budget);
        }
        self.bytes = total;
        Ok(())
    }
}
