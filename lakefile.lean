import Lake
open Lake DSL

/-! Lean formalization of "Quantitative homogenization of a diffusion in a small isotropic drift in
dimensions larger than two". Dependencies are pinned to exact commits. -/

package «isotropic_drift» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

require «elliptic_regularity» from git
  "https://github.com/scottnarmstrong/EllipticRegularityLean" @ "1e29da02bcc6e3c2359a5b8e0559e76d02ec4002"

/-- The formalization. -/
@[default_target]
lean_lib «IsotropicDrift» where
  globs := #[.andSubmodules `IsotropicDrift]

/-- Mathlib-only restatements of the main theorems (each `Challenge` has one intentional `sorry`),
and their proofs from the formalization (`Solution`). -/
lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
