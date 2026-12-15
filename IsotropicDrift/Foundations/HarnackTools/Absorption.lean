/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Absorption inequalities of Section 9, Step 3

* `energy_le_of_quadratic`: from `c I ≤ C (m P √I + m J √I + P J)` to
  `I ≤ 2C² (m²c⁻² + c⁻¹)(P² + J²)` (Section 9).
* `le_of_young_two_thirds_half`: `X ≤ a + b X^{2/3} + c X^{1/2}` gives
  `X ≤ 3a + 27 b³ + 9 c²` (the Young absorption of `J_E², J_I²` into `X`, Section 9).
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

/-- `c I ≤ C(mP√I + mJ√I + PJ)` implies `I ≤ 2C²(m²/c² + 1/c)(P²+J²)` for `C ≥ 1`. -/
theorem energy_le_of_quadratic {c C m P J I : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hm : 0 ≤ m)
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hI : 0 ≤ I)
    (h : c * I ≤ C * (m * P * Real.sqrt I + m * J * Real.sqrt I + P * J)) :
    I ≤ 2 * C ^ 2 * (m ^ 2 / c ^ 2 + 1 / c) * (P ^ 2 + J ^ 2) := by
  set s := Real.sqrt I with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hIs : I = s ^ 2 := (Real.sq_sqrt hI).symm
  rw [hIs] at h ⊢
  have hC0 : 0 < C := by linarith
  set A := C * m * (P + J) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : c * s ^ 2 ≤ A * s + C * (P * J) := by rw [hA]; nlinarith
  have h2 : c ^ 2 * s ^ 2 ≤ A ^ 2 + 2 * c * (C * (P * J)) := by
    nlinarith [sq_nonneg (c * s - A), mul_pos hc hc]
  have h3 : A ^ 2 ≤ 2 * C ^ 2 * m ^ 2 * (P ^ 2 + J ^ 2) := by
    rw [hA]; nlinarith [sq_nonneg (P - J), mul_nonneg (mul_nonneg hC0.le hm) (mul_nonneg hC0.le hm)]
  have h4 : 2 * c * (C * (P * J)) ≤ c * C * (P ^ 2 + J ^ 2) := by
    nlinarith [sq_nonneg (P - J), mul_pos hc hC0]
  have h5 : c ^ 2 * s ^ 2 ≤ (2 * C ^ 2 * m ^ 2 + c * C) * (P ^ 2 + J ^ 2) := by nlinarith
  have hc2 : 0 < c ^ 2 := by positivity
  have h6 : s ^ 2 ≤ (2 * C ^ 2 * m ^ 2 + c * C) * (P ^ 2 + J ^ 2) / c ^ 2 := by
    rw [le_div_iff₀ hc2]; linarith
  refine h6.trans ?_
  have : (2 * C ^ 2 * m ^ 2 + c * C) / c ^ 2 ≤ 2 * C ^ 2 * (m ^ 2 / c ^ 2 + 1 / c) := by
    rw [div_le_iff₀ hc2]
    have : 2 * C ^ 2 * (m ^ 2 / c ^ 2 + 1 / c) * c ^ 2 = 2 * C ^ 2 * m ^ 2 + 2 * C ^ 2 * c := by
      field_simp
    rw [this]; nlinarith [mul_pos hc hC0]
  calc _ = (2 * C ^ 2 * m ^ 2 + c * C) / c ^ 2 * (P ^ 2 + J ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- Young absorption: `X ≤ a + b X^{2/3} + c X^{1/2}` implies `X ≤ 3a + 27b³ + 9c²`. -/
theorem le_of_young_two_thirds_half {X a b c : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : X ≤ a + b * X ^ (2 / 3 : ℝ) + c * X ^ (1 / 2 : ℝ)) :
    X ≤ 3 * a + 27 * b ^ 3 + 9 * c ^ 2 := by
  set y := X ^ (1 / 6 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hX _
  have hXy : X = y ^ 6 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  have h23 : X ^ (2 / 3 : ℝ) = y ^ 4 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  have h12 : X ^ (1 / 2 : ℝ) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
  rw [h23, h12] at h
  rw [hXy] at h ⊢
  by_contra hcon0
  have hcon := not_le.mp hcon0
  have hb' : 3 * b < y ^ 2 := by
    by_contra hh0; have hh := not_lt.mp hh0
    have : (y ^ 2) ^ 3 ≤ (3 * b) ^ 3 := pow_le_pow_left₀ (by positivity) hh 3
    nlinarith [pow_nonneg ha 1, sq_nonneg c]
  have hc' : 3 * c < y ^ 3 := by
    by_contra hh0; have hh := not_lt.mp hh0
    have : (y ^ 3) ^ 2 ≤ (3 * c) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
    nlinarith [pow_nonneg hb 3, ha]
  have e1 : b * y ^ 4 ≤ y ^ 6 / 3 := by nlinarith [pow_nonneg hy0 4]
  have e2 : c * y ^ 3 ≤ y ^ 6 / 3 := by nlinarith [pow_nonneg hy0 3]
  have e3 : a < y ^ 6 / 3 := by nlinarith [pow_nonneg hb 3, sq_nonneg c]
  linarith

end IsotropicDrift.Foundations.HarnackTools
