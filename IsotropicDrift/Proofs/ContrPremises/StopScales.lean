/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The stopping exponent against `ε_{n+1}` (Section 10)

`r_n^{-7 Υ δ₁/8} ≤ ε_{n+1}/10³` for every stage `n`, once `m₋₂ ≥ 40`: this is the numerical
step that turns the bound of `l.separated`(iii) into the bound `ε_{n+1}/10³` on the
stopping probability in Step 4 (`Mean`) of the proof of `p.contraction.step`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem three_le_stage_radius (S : ScaleParameters K α) (n : ℕ) :
    (3 : ℝ) ^ 40 ≤ S.r n ∨ S.mBase < 40 := by
  by_cases hm : 40 ≤ S.mBase
  · left
    have h : S.mBase + (n + 2) ≤ S.m n := by
      rw [ScaleParameters.m, mShifted_eq_exponent]
      exact Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2)
    unfold ScaleParameters.r
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · right
    omega

/-- The stopping exponent is below `ε_{n+1}/10³` (Section 10, `e.params.other`, `e.scales`). -/
theorem stop_exponent_le_eps_succ (hd : 3 ≤ d) (S : ScaleParameters K α)
    (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ S.eps (n + 1) / 10 ^ 3 := by
  have hτ := K.tau_pos S.one_lt_alpha
  have hτ1 := (K.tau_bounds (α := α)).1
  have hr : (3 : ℝ) ^ 40 ≤ S.r n := (three_le_stage_radius S n).resolve_right (by omega)
  have hr0 : 0 < S.r n := lt_of_lt_of_le (by positivity) hr
  have hr1 : 1 ≤ S.r n := le_trans (one_le_pow₀ (by norm_num)) hr
  -- the exponent
  have hU : (6 * 10 ^ 6 * (d : ℝ)) * (K.tau α)⁻¹ ≤ (K.upsilon α : ℝ) * K.delta1 α := by
    obtain ⟨_, _, _, _, _, _, _, h8, h9, _⟩ := K.upsilon_bounds hd S.one_lt_alpha
    exact h9.trans_eq' (by ring) |>.trans h8.ge
  have hd1 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (128 : ℝ) ≤ (K.tau α)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hτ]
    exact hτ1.trans_eq (by norm_num)
  have hp : 2 * K.tau α + 1 ≤ 7 * (K.upsilon α : ℝ) * K.delta1 α / 8 := by
    have h1 : (6 * 10 ^ 6 * 3 : ℝ) * 128 ≤ (6 * 10 ^ 6 * (d : ℝ)) * (K.tau α)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd1 (by norm_num)) hinv (by norm_num) (by positivity)
    linarith only [hU, h1, hτ1]
  -- ε_{n+1} in terms of r_n
  obtain ⟨hL1, hL2⟩ := repair_entrance_ratio S hm n
  have hrn : S.r (n + 1) = S.bigL n * S.r n := repair_radius_next S n
  have hrn' : S.r (n + 1) ≤ 3 * S.r n ^ (1 + K.tau α / 2) := by
    rw [hrn]
    calc S.bigL n * S.r n ≤ (3 * S.r n ^ (K.tau α / 2)) * S.r n :=
          mul_le_mul_of_nonneg_right hL2 hr0.le
      _ = 3 * S.r n ^ (1 + K.tau α / 2) := by
          rw [Real.rpow_add hr0, Real.rpow_one]; ring
  have hrn2 : S.r (n + 1) ≤ 3 * S.r n ^ (2 : ℝ) :=
    hrn'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ1])) (by norm_num))
  have hR0 : 0 < S.r (n + 1) := by unfold ScaleParameters.r; positivity
  -- r_{n+1}^{-τ} ≥ (3 r_n^2)^{-τ} ≥ r_n^{-2τ}/3
  have hneg : (3 * S.r n ^ (2 : ℝ)) ^ (-K.tau α) ≤ S.r (n + 1) ^ (-K.tau α) :=
    Real.rpow_le_rpow_of_nonpos hR0 hrn2 (by linarith only [hτ])
  have hsplit : (3 * S.r n ^ (2 : ℝ)) ^ (-K.tau α) =
      3 ^ (-K.tau α) * S.r n ^ (-(2 * K.tau α)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le]
    congr 2
    ring
  have h3 : (1 / 3 : ℝ) ≤ 3 ^ (-K.tau α) := by
    have : (3 : ℝ) ^ (-1 : ℝ) ≤ 3 ^ (-K.tau α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hτ1])
    simpa [Real.rpow_neg_one] using this
  have hlow : S.r n ^ (-(2 * K.tau α)) / 3 ≤ S.r (n + 1) ^ (-K.tau α) := by
    refine le_trans ?_ (hsplit ▸ hneg)
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  -- r_n^{-p} ≤ r_n^{-(2τ+1)} ≤ r_n^{-2τ}/r_n
  have hbig : (3 : ℝ) * 10 ^ 7 ≤ S.r n :=
    le_trans (by norm_num [pow_succ]) hr
  have h1 : S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤
      S.r n ^ (-(2 * K.tau α + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hp])
  have h2 : S.r n ^ (-(2 * K.tau α + 1)) = S.r n ^ (-(2 * K.tau α)) * (S.r n)⁻¹ := by
    rw [show -(2 * K.tau α + 1) = -(2 * K.tau α) + (-1 : ℝ) by ring, Real.rpow_add hr0,
      Real.rpow_neg_one]
  have hpos : 0 < S.r n ^ (-(2 * K.tau α)) := Real.rpow_pos_of_pos hr0 _
  have h4 : (S.r n)⁻¹ ≤ 1 / (3 * 10 ^ 7) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hbig
  have : S.r n ^ (-(2 * K.tau α)) * (S.r n)⁻¹ ≤
      S.r n ^ (-(2 * K.tau α)) / 3 / 10 ^ 7 := by
    calc _ ≤ S.r n ^ (-(2 * K.tau α)) * (1 / (3 * 10 ^ 7)) :=
          mul_le_mul_of_nonneg_left h4 hpos.le
      _ = _ := by ring
  have hε : S.eps (n + 1) / 10 ^ 3 = S.r (n + 1) ^ (-K.tau α) / 10 ^ 4 / 10 ^ 3 := rfl
  rw [hε]
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := this
    _ ≤ S.r (n + 1) ^ (-K.tau α) / 10 ^ 4 / 10 ^ 3 := by
        rw [div_div, div_div]
        exact div_le_div_of_nonneg_right hlow (by positivity) |>.trans_eq' (by ring)

/-- `ε_{n+1}/10³ ≤ 1`, hence the stopping exponent is at most one. -/
theorem stop_exponent_le_one (hd : 3 ≤ d) (S : ScaleParameters K α)
    (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ 1 := by
  refine (stop_exponent_le_eps_succ hd S hm n).trans ?_
  have hτ := K.tau_pos S.one_lt_alpha
  have hr1 : 1 ≤ S.r (n + 1) := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have h : S.r (n + 1) ^ (-K.tau α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hτ])
  change S.r (n + 1) ^ (-K.tau α) / 10 ^ 4 / 10 ^ 3 ≤ 1
  rw [div_div, div_le_one (by positivity)]
  linarith only [h]

end IsotropicDrift.Construction

end
