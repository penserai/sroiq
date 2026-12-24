"""SROIQ: Byte-deterministic, source-certified hybrid OWL 2 DL reasoner in pure Rust."""

from ._sroiq import (
    ClassificationResult,
    RealizationResult,
    Reasoner,
    __version__,
    classify,
    export_lean4_inconsistency,
    export_lean4_subsumption,
    is_consistent,
    query,
    realize,
)

__all__ = [
    "__version__",
    "Reasoner",
    "ClassificationResult",
    "RealizationResult",
    "classify",
    "is_consistent",
    "realize",
    "query",
    "export_lean4_subsumption",
    "export_lean4_inconsistency",
]
