/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersR

/-!
# The scale formulas `L_n` and `ε_n` (Section 3, Appendix A)

The modules `Frozen.Defs` define `m_n`, `r_n`, `N_j`, `τ`, `δ₁`, `δ`, `Υ`; the ratio `L_n = r_{n+1}/r_n` and the
tolerance `ε_n = 10⁻⁴ r_n^{-τ}` are used only by the construction.
-/

@[expose] public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- `L_n = r_{n+1} / r_n`. -/
noncomputable def bigL (n : ℕ) : ℝ := S.r (n + 1) / S.r n

/-- `ε_n = 10⁻⁴ r_n^{-τ}`. -/
noncomputable def eps (n : ℕ) : ℝ := S.r n ^ (-K.tau α) / 10 ^ 4

end IsotropicDrift.ScaleParameters

end
