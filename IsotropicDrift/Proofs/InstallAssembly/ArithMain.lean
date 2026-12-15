/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Constants of `p.install`

Elementary inequalities for the choice of the constant `C` in `p.install`: `C₁ ≤ 2^{C₁ m²}` and
the absorption `Λ |Cu| r^{-.19τ} ≤ r^{-.17τ}`.
-/

public section

namespace IsotropicDrift.Construction

/-- `C₁ ≤ 2^{C₁ m}` for `C₁ ≥ 1` and `m ≥ 1`. -/
theorem instAsm_C_le_pow {C₁ m : ℝ} (hC : 1 ≤ C₁) (hm : 1 ≤ m) : C₁ ≤ (2 : ℝ) ^ (C₁ * m) := by
  have h1 : 1 + C₁ * 1 ≤ (1 + 1) ^ C₁ :=
    one_add_mul_self_le_rpow_one_add (by norm_num) hC
  have h2 : (2 : ℝ) ^ C₁ ≤ (2 : ℝ) ^ (C₁ * m) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hC, hm])
  have h3 : (1 + 1 : ℝ) = 2 := by norm_num
  rw [h3] at h1
  linarith only [h1, h2]

/-- `(Λ |Cu|) r^{-.19τ} ≤ r^{-.17τ}` if `Λ |Cu| ≤ r^{.02τ}`. -/
theorem instAsm_ii_absorb {r τ Λ : ℝ} (hr : 1 ≤ r) {Cu : ℝ} (h : Λ * |Cu| ≤ r ^ (0.02 * τ)) :
    Λ * |Cu| * r ^ (-(0.19 * τ)) ≤ r ^ (-(0.17 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  calc Λ * |Cu| * r ^ (-(0.19 * τ)) ≤ r ^ (0.02 * τ) * r ^ (-(0.19 * τ)) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr0.le _)
    _ = r ^ (-(0.17 * τ)) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring

/-- The final power count of `p.install`(iv). -/
theorem instAsm_iv_bound {d : ℕ} {r τ N W Cc Crad Λ L : ℝ} (hr : 1 ≤ r)
    (hN : N ≤ 130 ^ d * W) (hW0 : 0 ≤ W) (hW : W ≤ Cc * L)
    (hCrad : 0 ≤ Crad) (hΛ : 0 ≤ Λ)
    (hS4 : 128 * 130 ^ d * Crad * Cc ^ 2 * Λ * L ^ 2 ≤ r ^ (0.0895 * τ)) :
    N * (128 * Crad * Λ * W * r ^ (-(2.6395 * τ))) ≤ r ^ (-(2.55 * τ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have he : 0 ≤ r ^ (-(2.6395 * τ)) := Real.rpow_nonneg hr0.le _
  have hW2 : W ^ 2 ≤ (Cc * L) ^ 2 := pow_le_pow_left₀ hW0 hW 2
  calc N * (128 * Crad * Λ * W * r ^ (-(2.6395 * τ)))
      ≤ (130 ^ d * W) * (128 * Crad * Λ * W * r ^ (-(2.6395 * τ))) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (128 * 130 ^ d * Crad * Λ) * W ^ 2 * r ^ (-(2.6395 * τ)) := by ring
    _ ≤ (128 * 130 ^ d * Crad * Λ) * (Cc * L) ^ 2 * r ^ (-(2.6395 * τ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW2 (by positivity)) he
    _ = (128 * 130 ^ d * Crad * Cc ^ 2 * Λ * L ^ 2) * r ^ (-(2.6395 * τ)) := by ring
    _ ≤ r ^ (0.0895 * τ) * r ^ (-(2.6395 * τ)) := mul_le_mul_of_nonneg_right hS4 he
    _ = r ^ (-(2.55 * τ)) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring

end IsotropicDrift.Construction

end
