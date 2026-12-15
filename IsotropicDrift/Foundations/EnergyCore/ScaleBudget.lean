/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-!
# Absorption of the energy errors by the next excess budget

The two bounds for `κ` in Section 12 of the paper.
-/

public section

namespace IsotropicDrift.Foundations.EnergyCore

variable {d : ℕ}

private theorem eps_le_power {r τ : ℝ} (hr : 0 ≤ r) :
    r ^ (-τ) / (10 ^ 4 : ℝ) ≤ r ^ (-τ) :=
  div_le_self (Real.rpow_nonneg hr _) (by norm_num)

private theorem mul_rpow_le_rpow {r a b c : ℝ} (hr : 1 ≤ r) (h : a + b ≤ c) :
    r ^ a * r ^ b ≤ r ^ c := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hr)]
  exact Real.rpow_le_rpow_of_exponent_le hr h

private theorem lower_next_eps {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) (hL : S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2)) :
    (1 / 100000 : ℝ) * S.r n ^ (-(1.01 * K.tau α)) ≤ S.eps (n + 1) := by
  let τ := K.tau α
  let r := S.r n
  let L := S.bigL n
  have ht : 0 ≤ τ := (K.tau_pos S.one_lt_alpha).le
  have ht' : τ ≤ 1 / 128 := K.tau_bounds.1
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr0 := zero_lt_one.trans_le hr
  have hL0 : 0 < L := div_pos (by unfold ScaleParameters.r; positivity) hr0
  have hnext : S.r (n + 1) = r * L := by
    change S.r (n + 1) = r * (S.r (n + 1) / r)
    rw [mul_comm, div_mul_cancel₀ _ hr0.ne']
  have hk : (1 / 10 : ℝ) ≤ (3 : ℝ) ^ (-τ) := by
    calc
      _ ≤ (3 : ℝ)⁻¹ := by norm_num
      _ = (3 : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ht'])
  have hτsq : (τ / 2) * τ ≤ 0.01 * τ :=
    mul_le_mul_of_nonneg_right (by linarith only [ht']) ht
  calc
    _ ≤ (1 / 100000 : ℝ) * r ^ (-τ + (τ / 2) * (-τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hτsq])
    _ = (r ^ (-τ) * ((1 / 10) * (r ^ (τ / 2)) ^ (-τ))) / (10 ^ 4 : ℝ) := by
      rw [Real.rpow_add hr0, Real.rpow_mul hr0.le]
      ring
    _ ≤ (r ^ (-τ) * ((3 * r ^ (τ / 2)) ^ (-τ))) / (10 ^ 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)) (by norm_num)
    _ ≤ (r ^ (-τ) * L ^ (-τ)) / (10 ^ 4 : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL0 hL (neg_nonpos.mpr ht))
          (by positivity)) (by norm_num)
    _ = _ := by rw [ScaleParameters.eps, hnext, Real.mul_rpow hr0.le hL0.le]

/-- Part (i), Section 12. The base threshold is uniform in the stage and in the
cube. The input `C` is the dimensional constant in the installation bound. -/
theorem next_side_scale_payment {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) (C : ℝ) (hC : 0 ≤ C) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) →
      let r := S.r n
      let τ := K.tau α
      r ^ (τ / 100) * (r ^ (-(1.2 * τ)) + 2 * r ^ (-τ / 2) * S.eps n +
          C * r ^ (-(2.55 * τ)) + r ^ (2 * K.delta1 α - τ / 8) * S.eps n) ≤
        S.eps (n + 1) / 2 := by
  obtain ⟨mbar, hm⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (200000 * (C + 4))
    (mul_pos (by norm_num : (0 : ℝ) < 0.09) (K.tau_pos hα))
  refine ⟨mbar, fun S hS n hL => ?_⟩
  intro r τ
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hpos := zero_lt_one.trans_le hr
  have ht : 0 ≤ τ := (K.tau_pos hα).le
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : K.delta1 α ≤ τ / 2000 := by
    rw [K.delta1_eq]
    exact div_le_div_of_nonneg_left ht (by norm_num) (by linarith only [hd'])
  have hε : S.eps n ≤ r ^ (-τ) := eps_le_power hpos.le
  have hA : r ^ (τ / 100) * r ^ (-(1.2 * τ)) ≤ r ^ (-(1.1 * τ)) :=
    mul_rpow_le_rpow hr (by linarith only [ht])
  have hB : r ^ (τ / 100) * (2 * r ^ (-τ / 2) * S.eps n) ≤ 2 * r ^ (-(1.1 * τ)) := by
    calc
      _ ≤ r ^ (τ / 100) * (2 * r ^ (-τ / 2) * r ^ (-τ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε (by positivity)) (by positivity)
      _ = 2 * (r ^ (τ / 100 + -τ / 2) * r ^ (-τ)) := by rw [Real.rpow_add hpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_rpow_le_rpow hr (by linarith only [ht])) (by norm_num)
  have hC' : r ^ (τ / 100) * (C * r ^ (-(2.55 * τ))) ≤ C * r ^ (-(1.1 * τ)) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_rpow_le_rpow hr (by linarith only [ht])) hC
  have hD : r ^ (τ / 100) * (r ^ (2 * K.delta1 α - τ / 8) * S.eps n) ≤
      r ^ (-(1.1 * τ)) := by
    calc
      _ ≤ r ^ (τ / 100) * (r ^ (2 * K.delta1 α - τ / 8) * r ^ (-τ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε (by positivity)) (by positivity)
      _ = r ^ (τ / 100 + (2 * K.delta1 α - τ / 8)) * r ^ (-τ) := by
        rw [Real.rpow_add hpos, mul_assoc]
      _ ≤ _ := mul_rpow_le_rpow hr (by linarith only [hδ, ht])
  have hconst : C + 4 ≤ (1 / 200000 : ℝ) * r ^ (0.09 * τ) := by
    have h := hm S hS n
    change 200000 * (C + 4) ≤ r ^ (0.09 * τ) at h
    linarith only [h]
  calc
    _ ≤ (C + 4) * r ^ (-(1.1 * τ)) := by
      simp only [mul_add]
      linarith only [hA, hB, hC', hD]
    _ ≤ (1 / 200000 : ℝ) * r ^ (-(1.01 * τ)) := by
      calc
        _ ≤ (1 / 200000 * r ^ (0.09 * τ)) * r ^ (-(1.1 * τ)) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hpos]
          congr 2
          ring
    _ ≤ _ := by linarith only [lower_next_eps S n hL]

/-- Part (ii), Section 12. The base threshold is uniform in both lower-scale
cases and in the stage. -/
theorem previous_side_scale_payment {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      let r := S.r n
      let τ := K.tau α
      r ^ (τ / 100) * (r ^ (-(1.025 * τ)) + r ^ (-τ / 2) * S.eps n + r ^ (-(1.43 * τ))) ≤
        S.eps n / 2 := by
  obtain ⟨mbar, hm⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 60000
    (mul_pos (by norm_num : (0 : ℝ) < 0.015) (K.tau_pos hα))
  refine ⟨mbar, fun S hS n => ?_⟩
  intro r τ
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hpos := zero_lt_one.trans_le hr
  have ht : 0 ≤ τ := (K.tau_pos hα).le
  have hε : S.eps n ≤ r ^ (-τ) := eps_le_power hpos.le
  have hA : r ^ (τ / 100) * r ^ (-(1.025 * τ)) ≤ r ^ (-(1.015 * τ)) :=
    mul_rpow_le_rpow hr (by linarith only)
  have hB : r ^ (τ / 100) * (r ^ (-τ / 2) * S.eps n) ≤ r ^ (-(1.015 * τ)) := by
    calc
      _ ≤ r ^ (τ / 100) * (r ^ (-τ / 2) * r ^ (-τ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε (by positivity)) (by positivity)
      _ = r ^ (τ / 100 + -τ / 2) * r ^ (-τ) := by rw [Real.rpow_add hpos, mul_assoc]
      _ ≤ _ := mul_rpow_le_rpow hr (by linarith only [ht])
  have hC : r ^ (τ / 100) * r ^ (-(1.43 * τ)) ≤ r ^ (-(1.015 * τ)) :=
    mul_rpow_le_rpow hr (by linarith only [ht])
  have hconst : (3 : ℝ) ≤ (1 / 20000 : ℝ) * r ^ (0.015 * τ) := by
    have h := hm S hS n
    change (60000 : ℝ) ≤ r ^ (0.015 * τ) at h
    linarith only [h]
  calc
    _ ≤ 3 * r ^ (-(1.015 * τ)) := by
      simp only [mul_add]
      linarith only [hA, hB, hC]
    _ ≤ (1 / 20000 : ℝ) * r ^ (-τ) := by
      calc
        _ ≤ (1 / 20000 * r ^ (0.015 * τ)) * r ^ (-(1.015 * τ)) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hpos]
          congr 2
          ring
    _ = _ := by unfold ScaleParameters.eps; ring

end IsotropicDrift.Foundations.EnergyCore

end
