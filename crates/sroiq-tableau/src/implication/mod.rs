//! Source-owned, independently checked pointwise implications.
//!
//! A checked E -> F holds at every object in every interpretation of the exact
//! source. This deliberately incomplete calculus never uses bounded UNSAT,
//! query assumptions, or a unique-name assumption to prove an inclusion.
mod datatype;
mod program;
#[cfg(test)]
mod tests;
mod verify;

use crate::cancel::CancellationToken;
use sroiq_syntax::expr::SignedExpr;
use sroiq_syntax::{AxiomId, ConceptName, IndividualName, Ontology};
use std::{collections::BTreeSet, sync::Arc};

pub use program::{CheckedProgram, ImplicationCertificate, ImplicationStats};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImplicationMiss {
    Resource,
    Cancelled,
    Unsupported,
    InvalidProof,
    ForeignSource,
}

#[derive(Clone, Copy, Debug)]
pub struct ImplicationLimits {
    pub nodes: usize,
    pub edges: usize,
    pub work: usize,
    /// Conservative allocation charges, not a process RSS limit.
    pub bytes: usize,
}
impl Default for ImplicationLimits {
    fn default() -> Self {
        Self {
            nodes: 1536,
            edges: 250_000,
            work: 50_000_000,
            bytes: 64 * 1024 * 1024,
        }
    }
}

struct Budget<'a> {
    limits: ImplicationLimits,
    token: Option<&'a CancellationToken>,
    work: usize,
    bytes: usize,
}
impl Budget<'_> {
    fn work(&mut self, count: usize) -> Result<(), ImplicationMiss> {
        if self.token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ImplicationMiss::Cancelled);
        }
        self.work = self
            .work
            .checked_add(count)
            .ok_or(ImplicationMiss::Resource)?;
        if self.work > self.limits.work {
            return Err(ImplicationMiss::Resource);
        }
        Ok(())
    }
    fn charge(&mut self, count: usize) -> Result<(), ImplicationMiss> {
        self.bytes = self
            .bytes
            .checked_add(count)
            .ok_or(ImplicationMiss::Resource)?;
        if self.bytes > self.limits.bytes {
            return Err(ImplicationMiss::Resource);
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
enum Rule {
    Reflexive,
    Top,
    Bottom,
    Inclusion {
        axiom: AxiomId,
        left: usize,
        right: usize,
    },
    ClassAssertion {
        axiom: AxiomId,
    },
    RoleAssertion {
        axiom: AxiomId,
    },
    Same {
        axiom: AxiomId,
        left: usize,
        right: usize,
    },
    Domain {
        axiom: AxiomId,
    },
    TransitiveAssertion {
        transitive: AxiomId,
        assertion: AxiomId,
    },
    Compose {
        first: u32,
        second: u32,
    },
    AndEliminate,
    OrIntroduce,
    AndIntroduce {
        premises: Box<[u32]>,
    },
    OrEliminate {
        premises: Box<[u32]>,
    },
    ExistsMonotone {
        premise: u32,
    },
    ForallMonotone {
        premise: u32,
    },
    GroundForall {
        premise: u32,
        assertion: AxiomId,
        reversed: bool,
    },
    Functional {
        axiom: AxiomId,
        premise: u32,
    },
    LocalMaximum {
        bound: u32,
        existence: u32,
        filler: u32,
    },
    DatatypeBridge {
        bridge: datatype::Bridge,
    },
}
impl Rule {
    fn premises(&self) -> &[u32] {
        match self {
            Self::AndIntroduce { premises } | Self::OrEliminate { premises } => premises,
            _ => &[],
        }
    }
    fn visit_premises(&self, mut visit: impl FnMut(u32)) {
        match *self {
            Self::Compose { first, second } => {
                visit(first);
                visit(second);
            }
            Self::ExistsMonotone { premise }
            | Self::ForallMonotone { premise }
            | Self::GroundForall { premise, .. }
            | Self::Functional { premise, .. } => visit(premise),
            Self::LocalMaximum {
                bound,
                existence,
                filler,
            } => {
                visit(bound);
                visit(existence);
                visit(filler);
            }
            _ => {
                for &p in self.premises() {
                    visit(p);
                }
            }
        }
    }
    fn sources(&self, mut visit: impl FnMut(AxiomId)) {
        match *self {
            Self::Inclusion { axiom, .. }
            | Self::ClassAssertion { axiom }
            | Self::RoleAssertion { axiom }
            | Self::Same { axiom, .. }
            | Self::Domain { axiom }
            | Self::Functional { axiom, .. } => visit(axiom),
            Self::GroundForall { assertion, .. } => visit(assertion),
            Self::TransitiveAssertion {
                transitive,
                assertion,
            } => {
                visit(transitive);
                visit(assertion);
            }
            Self::DatatypeBridge { ref bridge } => bridge.sources(visit),
            _ => (),
        }
    }
}
#[derive(Debug)]
struct Step {
    left: usize,
    right: usize,
    rule: Rule,
}

impl From<sroiq_syntax::expr::ExprError> for ImplicationMiss {
    fn from(error: sroiq_syntax::expr::ExprError) -> Self {
        use sroiq_syntax::expr::ExprError;
        match error {
            ExprError::Unsupported => Self::Unsupported,
            ExprError::Resource => Self::Resource,
            ExprError::Cancelled => Self::Cancelled,
            ExprError::ForeignId | ExprError::Vocabulary => Self::InvalidProof,
        }
    }
}
