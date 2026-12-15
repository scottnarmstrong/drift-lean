/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Group.Basic

/-! # Ramp cutoffs `min{1, (R - s)_+/(R - r)}`

The cutoffs `ξ = min{1,(σ'-ψ)_+/(σ'-σ)}` (Section 9), `ζ = min{1,(1.42-ψ)_+/0.17}`
(Section 9) and the ramp of the quotient distance in Section 13 are `ramp r R ∘ ψ`
for a `1`-Lipschitz `ψ`; `ramp r R` is `(R-r)⁻¹`-Lipschitz, `1` for `s ≤ r`, `0` for `s ≥ R`,
with values in `[0,1]`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

/-- The ramp `min{1, (R-s)_+/(R-r)}`. -/
@[expose] noncomputable def ramp (r R s : ℝ) : ℝ := min 1 (max (R - s) 0 / (R - r))

theorem ramp_nonneg (r R s : ℝ) (h : r < R) : 0 ≤ ramp r R s :=
  le_min zero_le_one (div_nonneg (le_max_right _ _) (sub_pos.mpr h).le)

theorem ramp_le_one (r R s : ℝ) : ramp r R s ≤ 1 := min_le_left _ _

theorem ramp_eq_one {r R s : ℝ} (h : r < R) (hs : s ≤ r) : ramp r R s = 1 := by
  refine min_eq_left ?_
  rw [le_div_iff₀ (sub_pos.mpr h), one_mul]
  exact (by linarith : R - r ≤ R - s).trans (le_max_left _ _)

theorem ramp_eq_zero {r R s : ℝ} (hs : R ≤ s) : ramp r R s = 0 := by
  have : max (R - s) 0 = 0 := max_eq_right (by linarith)
  simp [ramp, this]

theorem abs_ramp_sub_le (r R s t : ℝ) (h : r < R) :
    |ramp r R s - ramp r R t| ≤ |s - t| / (R - r) := by
  have hRr : 0 < R - r := sub_pos.mpr h
  have h1 : |max (R - s) 0 - max (R - t) 0| ≤ |s - t| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le ?_ (by simp)
    rw [show R - s - (R - t) = -(s - t) by ring, abs_neg]
  unfold ramp
  calc |min 1 (max (R - s) 0 / (R - r)) - min 1 (max (R - t) 0 / (R - r))| ≤ max |1 - 1| |max (R - s) 0 / (R - r) - max (R - t) 0 / (R - r)| :=
        abs_min_sub_min_le_max _ _ _ _
    _ ≤ |s - t| / (R - r) := by
        refine max_le (by simp only [sub_self, abs_zero]; positivity) ?_
        rw [← sub_div, abs_div, abs_of_pos hRr]
        exact div_le_div_of_nonneg_right h1 hRr.le

/-- `ramp r R` is `(R-r)⁻¹`-Lipschitz. -/
theorem lipschitzWith_ramp (r R : ℝ) (h : r < R) :
    LipschitzWith (Real.toNNReal (R - r)⁻¹) (ramp r R) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr (sub_pos.mpr h).le)]
  calc _ ≤ |s - t| / (R - r) := abs_ramp_sub_le r R s t h
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- `ramp r R ∘ ψ` for a `K`-Lipschitz `ψ` is `K (R-r)⁻¹`-Lipschitz (so `|∇ξ| ≤ (R-r)⁻¹` for a
`1`-Lipschitz `ψ`). -/
theorem lipschitzWith_ramp_comp {α : Type*} [PseudoMetricSpace α] {ψ : α → ℝ} {K : NNReal}
    (hψ : LipschitzWith K ψ) (r R : ℝ) (h : r < R) :
    LipschitzWith (Real.toNNReal (R - r)⁻¹ * K) (fun x => ramp r R (ψ x)) :=
  (lipschitzWith_ramp r R h).comp hψ

end IsotropicDrift.Foundations.HarnackTools
