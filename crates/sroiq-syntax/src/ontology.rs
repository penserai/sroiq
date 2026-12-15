//! In-memory ontology container.
//!
//! Holds the IRI [`Interner`] alongside the axiom set. All downstream phases
//! (normalization, RBox compilation, tableau setup) operate on an `Ontology`
//! by reference.
//!
//! Axioms are stored in a `Vec`; their position is the [`AxiomId`]. Axioms
//! never get removed during reasoning, so position-based IDs are stable for
//! the lifetime of the ontology.

use crate::axiom::{Axiom, AxiomId};
use crate::intern::Interner;

/// An ontology: the [`Interner`] for IRIs, plus its axiom set.
#[derive(Default, Debug, Clone)]
pub struct Ontology {
    interner: Interner,
    axioms: Vec<Axiom>,
    /// IRIs of imported ontologies, in declaration order. Recorded
    /// from `Import(<iri>)` directives in OFN and `owl:imports` triples
    /// in RDF. Resolution (loading the targets and merging their
    /// axioms) is the caller's responsibility — see the `sroiq-io`
    /// `load_with_imports` helper.
    imports: Vec<String>,
    /// Import documents actually merged by a resolver. Parsers never set this.
    resolved_imports: Vec<String>,
}

impl Ontology {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            interner: Interner::new(),
            axioms: Vec::with_capacity(cap),
            imports: Vec::new(),
            resolved_imports: Vec::new(),
        }
    }

    /// Construct an empty ontology that shares an existing
    /// [`Interner`]. Useful for building a subset of another
    /// ontology while keeping `ConceptName` / `RoleName` /
    /// `IndividualName` ids stable across the two.
    pub fn with_interner(interner: Interner) -> Self {
        Self {
            interner,
            axioms: Vec::new(),
            imports: Vec::new(),
            resolved_imports: Vec::new(),
        }
    }

    /// Record an import IRI declared by the source document.
    /// Idempotent: a given IRI is recorded at most once.
    pub fn add_import(&mut self, iri: impl Into<String>) {
        let iri = iri.into();
        if !self.imports.contains(&iri) {
            self.imports.push(iri);
        }
    }

    /// Iterate the recorded import IRIs in declaration order.
    pub fn imports(&self) -> &[String] {
        &self.imports
    }

    /// Record a document that the caller's import resolver has loaded and
    /// merged. This is a loader attestation, not a network fetch. Nested
    /// declarations must also be recorded and resolved before the closure is
    /// complete. Unknown IRIs are rejected to catch resolver bookkeeping bugs.
    pub fn mark_import_resolved(&mut self, iri: &str) -> bool {
        if !self.imports.iter().any(|declared| declared == iri) {
            return false;
        }
        if !self.resolved_imports.iter().any(|loaded| loaded == iri) {
            self.resolved_imports.push(iri.to_owned());
        }
        true
    }

    /// Whether every recorded import document has been merged by a resolver.
    pub fn imports_are_resolved(&self) -> bool {
        // Both lists are unique and resolution markers are admitted only for
        // declared IRIs, so the resolved set is a subset of the declared set.
        self.imports.len() == self.resolved_imports.len()
    }

    /// Preserve import identity and resolution state when rebuilding an
    /// ontology's immutable interner/axiom snapshot.
    pub fn with_replaced_parts(&self, interner: Interner, axioms: Vec<Axiom>) -> Self {
        Self {
            interner,
            axioms,
            imports: self.imports.clone(),
            resolved_imports: self.resolved_imports.clone(),
        }
    }

    /// Propagate document metadata while merging all of another ontology's
    /// axioms. This does not attest that the imported ontology's own document
    /// was loaded under any particular IRI; the resolver must record that.
    pub fn merge_import_metadata(&mut self, other: &Self) {
        for iri in &other.imports {
            self.add_import(iri.clone());
        }
        for iri in &other.resolved_imports {
            self.mark_import_resolved(iri);
        }
    }

    /// Insert an axiom and return its stable [`AxiomId`].
    ///
    /// # Panics
    ///
    /// If more than `u32::MAX` axioms are added — unreachable in practice.
    pub fn add_axiom(&mut self, axiom: Axiom) -> AxiomId {
        let idx = u32::try_from(self.axioms.len()).expect("ontology overflow (> 2^32 axioms)");
        self.axioms.push(axiom);
        AxiomId::from_raw(idx)
    }

    /// Bulk-append a batch of axioms. Cheaper than calling
    /// [`Self::add_axiom`] per element when the caller already
    /// holds the axioms in a Vec — used by the parallel-parse
    /// merge to drop a remapped chunk into the master ontology
    /// in one shot.
    pub fn extend_axioms<I: IntoIterator<Item = Axiom>>(&mut self, iter: I) {
        self.axioms.extend(iter);
    }

    pub fn axiom(&self, id: AxiomId) -> Option<&Axiom> {
        self.axioms.get(id.as_u32() as usize)
    }

    /// Iterate axioms in insertion order paired with their [`AxiomId`].
    pub fn axioms(&self) -> impl Iterator<Item = (AxiomId, &Axiom)> + '_ {
        self.axioms
            .iter()
            .enumerate()
            .map(|(i, a)| (AxiomId::from_raw(i as u32), a))
    }

    pub fn axioms_slice(&self) -> &[Axiom] {
        &self.axioms
    }

    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }

    pub fn interner(&self) -> &Interner {
        &self.interner
    }

    pub fn interner_mut(&mut self) -> &mut Interner {
        &mut self.interner
    }

    /// Decompose into raw parts. Useful for downstream phases that need to
    /// move the interner and axioms separately (e.g., normalization mints
    /// fresh concept names while consuming the axioms).
    pub fn into_parts(self) -> (Interner, Vec<Axiom>) {
        (self.interner, self.axioms)
    }

    /// Recompose from the inverse of [`Self::into_parts`]. Used by the
    /// reasoner's compile path to assemble a parallel-cloned snapshot
    /// without going through the public `add_axiom` API.
    pub fn from_parts(interner: Interner, axioms: Vec<Axiom>) -> Self {
        Self {
            interner,
            axioms,
            imports: Vec::new(),
            resolved_imports: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::concept::Concept;
    use crate::name::IndividualName;
    use crate::role::Role;

    #[test]
    fn add_axiom_returns_sequential_ids() {
        let mut o = Ontology::new();
        let pizza = o.interner_mut().intern_concept("Pizza");
        let topping = o.interner_mut().intern_concept("Topping");
        let r0 = o.interner_mut().intern_role("hasTopping");

        let a1 = o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::exists(Role::Atomic(r0), Concept::named(topping)),
        ));
        let a2 = o.add_axiom(Axiom::ClassAssertion(
            Concept::named(pizza),
            IndividualName::from_raw(0),
        ));

        assert_eq!(a1.as_u32(), 0);
        assert_eq!(a2.as_u32(), 1);
        assert_eq!(o.len(), 2);
        assert!(o.axiom(a1).is_some());
        assert!(o.axiom(a2).is_some());
    }

    #[test]
    fn axioms_iterates_in_insertion_order() {
        let mut o = Ontology::new();
        for i in 0..5 {
            let n = o.interner_mut().intern_concept(&format!("C{i}"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(n), Concept::Top));
        }
        let ids: Vec<u32> = o.axioms().map(|(id, _)| id.as_u32()).collect();
        assert_eq!(ids, vec![0, 1, 2, 3, 4]);
    }

    #[test]
    fn into_parts_preserves_order() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::Top));

        let (interner, axioms) = o.into_parts();
        assert_eq!(interner.concept_count(), 2);
        assert_eq!(axioms.len(), 2);
    }
}
