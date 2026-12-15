/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Foundations.Params.Joint
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Scale facts for the contraction step

The efficiency constant is eventually below any positive bound, and the contraction row of
Appendix A bounds `C₁ (f_*^{min{1/2,2/d}} + C f_*)` by `1/8` for large base scale.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The efficiency constant is eventually below any positive bound, in the scale prefix. -/
theorem forHierarchyScales_cEff_le {c : ℝ} (hc : 0 < c) :
    ForHierarchyScales d fun K _ _ => K.cEff ≤ c := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  filter_upwards with γA
  filter_upwards [(eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds] with cEff hc
  filter_upwards with rSep
  filter_upwards with cShell
  filter_upwards with cB
  filter_upwards with cCap
  filter_upwards with cDep
  filter_upwards with c0
  intro K _ h₂ _ _ _ E _ _ _ α _ _
  filter_upwards with m
  filter_upwards with η
  intro S _
  exact h₂ ▸ hc

/-- The contraction row (Appendix A): the coverage fraction `f_*` is small. -/
theorem forHierarchyScales_contraction_fraction (hd : 3 ≤ d) (C₁ Cf : ℝ) (hC₁ : 0 < C₁) :
    ForHierarchyScales d fun K α S =>
      C₁ * ((∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ^ min (1 / 2 : ℝ) (2 / d) +
        Cf * ∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ 1 / 8 := by
  refine ForHierarchyScales.of_eventually_mBase _ fun K α hα => ?_
  obtain ⟨mbar, h⟩ := ScaleParameters.eventually_contraction_row K hd hα C₁ Cf hC₁
  exact ⟨mbar, fun S hS => (h S hS 0).2⟩

end IsotropicDrift.Construction

end
