/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import IsotropicDrift.Frozen.Defs.CRad

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The dimensional constants that Theorem B depends on, with the ranges the paper states for
them, in the order of Definition `d.parameters`: the contraction exponent `γ_A`, the contrast
allowance `c_eff`, the separation constant `R_sep`, the annulus constant `C_shell` and the contrast
bound `c₀` (Appendix A; Section 3). -/
structure DimensionalConstants (d : ℕ) where
  gammaA : ℝ
  gammaA_pos : 0 < gammaA
  gammaA_le : gammaA ≤ 1 / 32
  cEff : ℝ
  cEff_pos : 0 < cEff
  cEff_le : cEff ≤ 1 / 16
  rSep : ℝ
  rSep_ge : 24 * cRad d ≤ rSep
  cShell : ℝ
  two_le_cShell : 2 ≤ cShell
  c0 : ℝ
  c0_pos : 0 < c0
  c0_le : c0 ≤ 1 / 10 ^ 10
  c0_le_cEff : c0 ≤ cEff ^ 2 / 64

end IsotropicDrift

end
