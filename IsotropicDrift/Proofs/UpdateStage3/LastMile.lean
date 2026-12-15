/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stage 3: the last step of `e.upd.compare` (Section 11)

From `‖f‖_{L²(U)} · B ≤ ‖f‖₂ A ε N`, `N ‖f‖_{L²(U)} ≤ C_inc l d_ν` and `A C_inc ≤ r^{0.02τ}`,
`ε = r^{-0.2τ}`, the bound `r^{-0.18τ} l d_ν`.
-/

public section

namespace IsotropicDrift.UpdateStage3

/-- The exponent bookkeeping `r^{0.02τ} · r^{-0.2τ} = r^{-0.18τ}`. -/
theorem stage3_rpow_018 {r τ : ℝ} (hr : 0 < r) :
    r ^ (0.02 * τ) * r ^ (-(0.2 * τ)) = r ^ (-(0.18 * τ)) := by
  rw [← Real.rpow_add hr]
  congr 1
  ring

/-- **The last mile**: `‖f‖₂ B ≤ r^{-0.18τ} l d_ν`. -/
theorem stage3_last_mile {nf B N A ε Cinc L D r τ : ℝ} (hr : 0 < r) (hnf : 0 ≤ nf)
    (hA : 0 ≤ A) (hε : ε = r ^ (-(0.2 * τ))) (hB : B ≤ A * ε * N)
    (hf : nf * N ≤ Cinc * L * D) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hAC : A * Cinc ≤ r ^ (0.02 * τ)) :
    nf * B ≤ r ^ (-(0.18 * τ)) * L * D := by
  have hε0 : 0 ≤ ε := by rw [hε]; exact Real.rpow_nonneg hr.le _
  calc nf * B ≤ nf * (A * ε * N) := mul_le_mul_of_nonneg_left hB hnf
    _ = A * ε * (nf * N) := by ring
    _ ≤ A * ε * (Cinc * L * D) := mul_le_mul_of_nonneg_left hf (mul_nonneg hA hε0)
    _ = (A * Cinc) * ε * (L * D) := by ring
    _ ≤ r ^ (0.02 * τ) * ε * (L * D) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hε0) (mul_nonneg hL hD)
    _ = r ^ (-(0.18 * τ)) * L * D := by
        rw [hε, stage3_rpow_018 hr]; ring

end IsotropicDrift.UpdateStage3
