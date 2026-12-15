/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real arithmetic for the bound of `P_{ν,D}` (Section 11)

With `R ≤ ρ² S`, the two terms of `l.patch`(a)'s last bound, `r^{2δ₁}‖g_ν‖_{L^{2d}(D)}` and the shell
term, are `≲ ρ M`, where `ρ = (R/S)^{1/2}`.
-/

public section

namespace IsotropicDrift.Construction

theorem P_arith {R S ρ M e1 x1 a1 a2 c3 A k2 u : ℝ} (hR : 0 < R) (hS : 0 < S) (hM : 0 ≤ M)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hRS : R ≤ ρ ^ 2 * S) (he1 : 1 ≤ e1) (hx1 : 1 ≤ x1)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hc3 : 0 ≤ c3) (hA : 0 ≤ A) (hk2 : 1 ≤ k2) (hu : 1 ≤ u) :
    e1 * R ^ (1 / 2 : ℝ) * (x1 * (a1 * (1.01 * R) ^ (1 / 2 : ℝ) * (c3 * u * M / S)) +
        A * u * k2 * (a2 * (4 * S) ^ (1 / 2 : ℝ) * (M / S))) ≤
      e1 * x1 * k2 * u * (a1 * Real.sqrt 1.01 * c3 + 2 * A * a2) * ρ * M := by
  have hsR : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← Real.rpow_add hR]; norm_num
  have hsS : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
    rw [← Real.rpow_add hS]; norm_num
  have h101 : (1.01 * R) ^ (1 / 2 : ℝ) = Real.sqrt 1.01 * R ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hR.le, ← Real.sqrt_eq_rpow]
  have h4 : (4 * S) ^ (1 / 2 : ℝ) = 2 * S ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hS.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsRle : R ^ (1 / 2 : ℝ) ≤ ρ * S ^ (1 / 2 : ℝ) := by
    calc R ^ (1 / 2 : ℝ) ≤ (ρ ^ 2 * S) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hR.le hRS (by norm_num)
      _ = ρ * S ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hS.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hρ0]
  set sR := R ^ (1 / 2 : ℝ) with hsRdef
  set sS := S ^ (1 / 2 : ℝ) with hsSdef
  have hsR0 : 0 ≤ sR := Real.rpow_nonneg hR.le _
  have hsS0 : 0 < sS := Real.rpow_pos_of_pos hS _
  have hq0 : 0 ≤ Real.sqrt 1.01 := Real.sqrt_nonneg _
  rw [h101, h4]
  -- first term
  have hRS' : R / S ≤ ρ := by
    rw [div_le_iff₀ hS]
    have h2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ0, hρ1]
    nlinarith only [hRS, h2, hS]
  have hrs : sR * sS / S ≤ ρ := by
    rw [div_le_iff₀ hS, ← hsS]
    nlinarith only [hsRle, hsS0]
  have t1 : e1 * sR * (x1 * (a1 * (Real.sqrt 1.01 * sR) * (c3 * u * M / S))) =
      e1 * x1 * a1 * Real.sqrt 1.01 * c3 * u * M * (R / S) := by
    rw [← hsR]; field_simp
  have t2 : e1 * sR * (A * u * k2 * (a2 * (2 * sS) * (M / S))) =
      2 * e1 * A * u * k2 * a2 * M * (sR * sS / S) := by
    field_simp
  rw [mul_add, t1, t2]
  have hM1 : 0 ≤ e1 * x1 * a1 * Real.sqrt 1.01 * c3 * u * M := by
    have := zero_le_one.trans he1
    have := zero_le_one.trans hx1
    have := zero_le_one.trans hu
    positivity
  have hM2 : 0 ≤ 2 * e1 * A * u * k2 * a2 * M := by
    have := zero_le_one.trans he1
    have := zero_le_one.trans hu
    have := zero_le_one.trans hk2
    positivity
  calc e1 * x1 * a1 * Real.sqrt 1.01 * c3 * u * M * (R / S) +
        2 * e1 * A * u * k2 * a2 * M * (sR * sS / S)
      ≤ e1 * x1 * a1 * Real.sqrt 1.01 * c3 * u * M * ρ + 2 * e1 * A * u * k2 * a2 * M * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hRS' hM1) (mul_le_mul_of_nonneg_left hrs hM2)
    _ ≤ e1 * x1 * k2 * u * (a1 * Real.sqrt 1.01 * c3 + 2 * A * a2) * ρ * M := by
        have he0 := zero_le_one.trans he1
        have hx0 := zero_le_one.trans hx1
        have hk0 := zero_le_one.trans hk2
        have hu0 := zero_le_one.trans hu
        have hP : 0 ≤ e1 * u * M * ρ := by positivity
        have hK : 0 ≤ a1 * Real.sqrt 1.01 * c3 := by positivity
        have hB : 0 ≤ 2 * A * a2 := by positivity
        have key : x1 * (a1 * Real.sqrt 1.01 * c3) + k2 * (2 * A * a2) ≤
            x1 * k2 * (a1 * Real.sqrt 1.01 * c3 + 2 * A * a2) := by
          have h1 : x1 * (a1 * Real.sqrt 1.01 * c3) ≤ x1 * k2 * (a1 * Real.sqrt 1.01 * c3) := by
            have := mul_nonneg hx0 hK
            nlinarith only [hk2, this]
          have h2 : k2 * (2 * A * a2) ≤ x1 * k2 * (2 * A * a2) := by
            have := mul_nonneg hk0 hB
            nlinarith only [hx1, this]
          nlinarith only [h1, h2]
        have := mul_le_mul_of_nonneg_left key hP
        calc e1 * x1 * a1 * Real.sqrt 1.01 * c3 * u * M * ρ + 2 * e1 * A * u * k2 * a2 * M * ρ
            = (e1 * u * M * ρ) * (x1 * (a1 * Real.sqrt 1.01 * c3) + k2 * (2 * A * a2)) := by ring
          _ ≤ (e1 * u * M * ρ) * (x1 * k2 * (a1 * Real.sqrt 1.01 * c3 + 2 * A * a2)) := this
          _ = _ := by ring

end IsotropicDrift.Construction

end
