import Lake
open Lake DSL

package sroiq_proofs where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib SroiqProofs where
  roots := #[`SroiqProofs]
