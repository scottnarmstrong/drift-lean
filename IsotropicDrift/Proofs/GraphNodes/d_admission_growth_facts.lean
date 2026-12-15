/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.RepairConseq.Scales

/-!
# Graph node `d.admission#growth-facts`

Section 13: for `t = n + 1 ≥ 9`, with `r = r_n` and `L = L_n`,
`r^{τ/2} ≤ L ≤ 3 r^{τ/2}`, `r_{n-8} ≤ r^{1-3.92τ}` and
`r_{n-4} ≤ r^{(1+τ/2)^{-4}} ≤ r^{1-1.98τ}`.

The third chain needs no largeness of the base scale.  Its proof follows the private lemma
`radius_four_back` of `Proofs/Repair/InputScales.lean`.
-/

public section

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem graphNode_four_step_exponent {τ : ℝ} (ht : 0 ≤ τ) (htm : τ ≤ 1 / 128) :
    1 ≤ (1 - 1.98 * τ) * (1 + τ / 2) ^ 4 := by
  have hpos : 0 ≤ 1 - 1.98 * τ := by linarith only [htm]
  have hp : 1 + 2 * τ + 1.5 * τ ^ 2 ≤ (1 + τ / 2) ^ 4 := by
    nlinarith only [pow_nonneg ht 3, pow_nonneg ht 4]
  have hc : 0 ≤ 0.02 - (2.46 + 2.97 / 128) * τ := by linarith only [htm]
  calc
    1 ≤ (1 - 1.98 * τ) * (1 + 2 * τ + 1.5 * τ ^ 2) := by
      nlinarith only [mul_nonneg ht hc, mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr htm)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hpos

/-- `r_{n-4} ≤ r_n^{(1+τ/2)^{-4}}` for `n ≥ 4`. -/
theorem graphNode_radius_four_back_inv (S : ScaleParameters K α) {n : ℕ} (hn : 4 ≤ n) :
    S.r (n - 4) ≤ S.r n ^ (((1 + K.tau α / 2) ^ 4)⁻¹) := by
  have ht := K.tau_pos S.one_lt_alpha
  have h := (Scales.exponent_iterate (m₀ := S.mBase) ht.le (n - 4 + 2) 4 (by decide)).1
  rw [show n - 4 + 2 + 4 = n + 2 by omega] at h
  have h' : (1 + K.tau α / 2) ^ 4 * (S.m (n - 4) : ℝ) ≤ S.m n := by
    simpa only [ScaleParameters.m, mShifted_eq_exponent] using h
  have hq : 0 < (1 + K.tau α / 2) ^ 4 := pow_pos (by linarith only [ht]) _
  unfold ScaleParameters.r
  rw [← Real.rpow_natCast (3 : ℝ) (S.m (n - 4)), ← Real.rpow_natCast (3 : ℝ) (S.m n),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [← div_eq_mul_inv, le_div_iff₀ hq, mul_comm]
  exact h'

/-- `r_{n-4} ≤ r_n^{1-1.98τ}` for `n ≥ 4`. -/
theorem graphNode_radius_four_back (S : ScaleParameters K α) {n : ℕ} (hn : 4 ≤ n) :
    S.r (n - 4) ≤ S.r n ^ (1 - 1.98 * K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have htm := K.tau_bounds (α := α) |>.1
  have hq : 0 < (1 + K.tau α / 2) ^ 4 := pow_pos (by linarith only [ht]) _
  refine (graphNode_radius_four_back_inv S hn).trans
    (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
  · unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  rw [inv_le_iff_one_le_mul₀ hq]
  exact graphNode_four_step_exponent ht.le htm

/-- **`d.admission#growth-facts`** (Section 13): for `t = n + 1 ≥ 9` and `m_{-2} ≥ 40`,
`r^{τ/2} ≤ L ≤ 3 r^{τ/2}`, `r_{n-8} ≤ r^{1-3.92τ}` and `r_{n-4} ≤ r^{1-1.98τ}`, where
`r = r_n` and `L = L_n`. -/
theorem graphNode_d_admission_growth_facts (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    {n : ℕ} (hn : 8 ≤ n) :
    (S.r n ^ (K.tau α / 2) ≤ S.bigL n ∧ S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2)) ∧
      S.r (n - 8) ≤ S.r n ^ (1 - 3.92 * K.tau α) ∧
      S.r (n - 4) ≤ S.r n ^ (1 - 1.98 * K.tau α) := by
  refine ⟨repair_entrance_ratio S hm n, ?_, graphNode_radius_four_back S (by omega)⟩
  rw [show n - 8 = n + 1 - 9 by omega]
  exact (repair_entrance_eight S hm n hn).2

end IsotropicDrift.GraphNodes

end
