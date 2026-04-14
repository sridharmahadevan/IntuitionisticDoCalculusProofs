import Lake
open Lake DSL

package "IntuitionisticDoCalculusProofs" where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩
  ]

require "leanprover-community" / "mathlib"

@[default_target]
lean_lib «IntuitionisticDoCalculus» where
  globs := #[.submodules `IntuitionisticDoCalculus]
