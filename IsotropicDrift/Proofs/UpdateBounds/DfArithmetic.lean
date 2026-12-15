/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real arithmetic for the sup bound of `d_F` (Section 11)

`R^{1/2} (c_D ρ) (ω (1.01 R)^{1/2} (c₃ (1+n) M / S)) ≤ C_cap M` once
`(1.01)^{1/2} c_D ω c₃ / C_cap · (1+n) ρ r_n ≤ S` and `R ≤ r_n`.
-/

public section

namespace IsotropicDrift.Construction

theorem dF_arith {R rn S ρ cD ω c3 cCap M n : ℝ} (hR : 0 < R) (hRr : R ≤ rn) (hS : 0 < S)
    (hcap : 0 < cCap) (hM : 0 ≤ M) (hcD : 0 ≤ cD) (hω : 0 ≤ ω) (hc3 : 0 ≤ c3) (hρ : 0 ≤ ρ)
    (hn : 0 ≤ n)
    (hQ : (Real.sqrt 1.01 * cD * ω * c3 / cCap) * (1 + n) * ρ * rn ≤ S) :
    R ^ (1 / 2 : ℝ) * (cD * ρ) * (ω * (1.01 * R) ^ (1 / 2 : ℝ) * (c3 * (1 + n) * M / S)) ≤
      cCap * M := by
  have hs : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← Real.rpow_add hR]
    norm_num
  have h101 : (1.01 * R) ^ (1 / 2 : ℝ) = Real.sqrt 1.01 * R ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hR.le, ← Real.sqrt_eq_rpow]
  have hq : 0 ≤ Real.sqrt 1.01 := Real.sqrt_nonneg _
  have e1 : R ^ (1 / 2 : ℝ) * (cD * ρ) * (ω * (1.01 * R) ^ (1 / 2 : ℝ) * (c3 * (1 + n) * M / S)) =
      (Real.sqrt 1.01 * cD * ω * c3 * (1 + n) * ρ * R * M) / S := by
    rw [h101]
    calc R ^ (1 / 2 : ℝ) * (cD * ρ) * (ω * (Real.sqrt 1.01 * R ^ (1 / 2 : ℝ)) *
          (c3 * (1 + n) * M / S))
        = (R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ)) *
          (Real.sqrt 1.01 * cD * ω * c3 * (1 + n) * ρ * M / S) := by ring
      _ = _ := by rw [hs]; ring
  rw [e1, div_le_iff₀ hS]
  set K0 := Real.sqrt 1.01 * cD * ω * c3 / cCap with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  have hK : Real.sqrt 1.01 * cD * ω * c3 = K0 * cCap := by
    rw [hK0]
    field_simp
  have h2 : K0 * (1 + n) * ρ * rn * cCap ≤ S * cCap := mul_le_mul_of_nonneg_right hQ hcap.le
  have h3 : 0 ≤ K0 * (1 + n) * ρ := by positivity
  calc Real.sqrt 1.01 * cD * ω * c3 * (1 + n) * ρ * R * M
      = (K0 * (1 + n) * ρ) * R * (cCap * M) := by rw [hK]; ring
    _ ≤ (K0 * (1 + n) * ρ) * rn * (cCap * M) := by
        gcongr
    _ = (K0 * (1 + n) * ρ * rn * cCap) * M := by ring
    _ ≤ (S * cCap) * M := mul_le_mul_of_nonneg_right h2 hM
    _ = cCap * M * S := by ring

end IsotropicDrift.Construction

end
