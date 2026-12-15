/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
import IsotropicDrift.Proofs.Cover.ScaleFacts
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The scale `r_{n(m)}` of the stage (Section 15)

For `m ≥ 3`, `r_{n(m)} ≥ 3^{m/2}`: by maximality of `n(m)`, `3^{(1-τ/4)m} < r_{n(m)+1} ≤ 3 r_{n(m)}^{1+τ/2}`.
The paper shows `r_{n(m)} ≥ 3^{m(1-τ)}`; the weaker exponent `1/2` suffices below.
-/

public section

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem r_eq_rpow (S : ScaleParameters K α) (n : ℕ) :
    S.r n = (3 : ℝ) ^ (S.m n : ℝ) := by
  rw [Real.rpow_natCast]
  rfl

/-- The stage exponent satisfies `m/2 ≤ m_{n(m)}` for `m ≥ 3`, given the growth bound
`r_{n+1} ≤ 3 r_n^{1+τ/2}`. -/
theorem stage_exponent_ge (S : ScaleParameters K α)
    (hgrow : ∀ n, S.r (n + 1) ≤ 3 * S.r n ^ (1 + K.tau α / 2)) (m : ℕ) (hm : 3 ≤ m) :
    (m : ℝ) / 2 ≤ (S.m (S.stage m) : ℝ) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hlt := Cover.lt_r_succ_stageOf S ((3 : ℝ) ^ m)
  rw [Cover.stageOf_three_pow] at hlt
  have hg := hgrow (S.stage m)
  set N := S.stage m with hN
  rw [r_eq_rpow S (N + 1), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hlt
  rw [r_eq_rpow S (N + 1), r_eq_rpow S N, ← Real.rpow_mul (by norm_num)] at hg
  have h1 : (1 - K.tau α / 4) * (m : ℝ) < (S.m (N + 1) : ℝ) := by
    have := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp
      (by rwa [mul_comm] at hlt)
    exact this
  have h2 : (S.m (N + 1) : ℝ) ≤ 1 + (S.m N : ℝ) * (1 + K.tau α / 2) := by
    have h3 : (3 : ℝ) * (3 : ℝ) ^ ((S.m N : ℝ) * (1 + K.tau α / 2)) =
        (3 : ℝ) ^ (1 + (S.m N : ℝ) * (1 + K.tau α / 2)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h3] at hg
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hg
  by_contra hcon
  have hcon' : (S.m N : ℝ) < (m : ℝ) / 2 := not_le.mp hcon
  have h4 : (S.m N : ℝ) * (1 + K.tau α / 2) < (m : ℝ) / 2 * (1 + K.tau α / 2) :=
    mul_lt_mul_of_pos_right hcon' (by linarith only [ht])
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h5 : K.tau α * (m : ℝ) ≤ (m : ℝ) / 128 := by nlinarith only [htm, hm3]
  nlinarith only [h1, h2, h4, h5, hm3]

end IsotropicDrift.Construction.StructureInternal

end
