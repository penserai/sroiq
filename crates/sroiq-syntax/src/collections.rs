//! Deterministic map and set aliases used throughout the reasoner.
//!
//! Determinism is a discipline: any collection whose iteration order is
//! observable in reasoner output must be either insertion-ordered ([`FxMap`],
//! [`FxSet`]) or key-ordered (`BTreeMap`, `BTreeSet`). Raw `HashMap`/`HashSet`
//! are banned by `clippy.toml` at the workspace root.

use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxBuildHasher;

/// Insertion-ordered map with a fast, seedless hasher. Iteration order is the
/// order keys were first inserted.
pub type FxMap<K, V> = IndexMap<K, V, FxBuildHasher>;

/// Insertion-ordered set with a fast, seedless hasher.
pub type FxSet<T> = IndexSet<T, FxBuildHasher>;
