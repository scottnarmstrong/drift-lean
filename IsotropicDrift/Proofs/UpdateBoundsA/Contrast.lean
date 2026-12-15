/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# Contrast of the gauged coefficient of an intermediate pair (Section 11)

At one point, with `ρ = χ ρ_n` and `h = J + χ h_n`: if `|ρ_n - 1|, |h_n| ≤ c/2`, `|a - Id| ≤ c/8`,
`|χ - 1|, |J| ≤ c/16`, then `|ρ a - h - Id| ≤ 2c` and `|ρ - ρ_n| + |h - h_n|` is small
("with (e.contrast)", Section 11).
-/

public section

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- `|ρ a - h - Id| ≤ 2c`, for `ρ = χ ρ_n`, `h = J + χ h_n`. -/
theorem gauge_close_at {ρn χ t a1 a2 : ℝ} {hn a J : Mat d} (ht : 0 < t) (ht1 : t ≤ 1 / 16)
    (hρn : |ρn - 1| ≤ t / 2) (hhn : OpNormLe hn (t / 2)) (ha : OpNormLe (a - 1) (t / 8))
    (hχ : |χ - 1| ≤ a1) (hJ : OpNormLe J a2) (ha1 : a1 ≤ t / 16) (ha2 : a2 ≤ t / 16) :
    OpNormLe ((χ * ρn) • a - (J + χ • hn) - 1) (2 * t) := by
  have ha1' : 0 ≤ a1 := (abs_nonneg _).trans hχ
  have hρn' : ρn ≤ 11 / 10 := by
    have := (abs_le.mp hρn).2; linarith only [this, ht1]
  have hρn0 : 0 ≤ ρn := by
    have := (abs_le.mp hρn).1; linarith only [this, ht1]
  have hχ' : |χ| ≤ 11 / 10 := by
    have := abs_sub_abs_le_abs_sub χ 1
    rw [abs_one] at this
    linarith only [this, hχ, ha1, ht1]
  have hχρ : |χ * ρn| ≤ 121 / 100 := by
    rw [abs_mul, abs_of_nonneg hρn0]
    calc |χ| * ρn ≤ 11 / 10 * (11 / 10) := mul_le_mul hχ' hρn' hρn0 (by norm_num)
      _ = 121 / 100 := by norm_num
  have hid : (χ * ρn) • a - (J + χ • hn) - 1 =
      (χ * ρn) • (a - 1) + (χ * ρn - 1) • (1 : Mat d) - J - χ • hn := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  have e1 := ha.smul (χ * ρn)
  have e2 := opNormLe_smul_one (d := d) (χ * ρn - 1)
  have e3 := hhn.smul χ
  have hdev : |χ * ρn - 1| ≤ a1 * (11 / 10) + t / 2 := by
    have : χ * ρn - 1 = (χ - 1) * ρn + (ρn - 1) := by ring
    rw [this]
    calc |(χ - 1) * ρn + (ρn - 1)| ≤ |(χ - 1) * ρn| + |ρn - 1| := abs_add_le _ _
      _ = |χ - 1| * ρn + |ρn - 1| := by rw [abs_mul, abs_of_nonneg hρn0]
      _ ≤ a1 * (11 / 10) + t / 2 := by gcongr
  refine ((((e1.add e2).sub hJ).sub e3)).mono ?_
  have b1 : |χ * ρn| * (t / 8) ≤ 121 / 100 * (t / 8) := by gcongr
  have b2 : |χ| * (t / 2) ≤ 11 / 10 * (t / 2) := by gcongr
  nlinarith only [b1, b2, hdev, ha2, ha1, ht, ht1]

/-- The change of the pair itself (Section 11): `|ρ - ρ_n| ≤ a1 ρ_n`, and `|h - h_n| ≤ a2 + a1 t/2`. -/
theorem pair_change_at {ρn χ t a1 a2 : ℝ} {hn J : Mat d} (hρn0 : 0 ≤ ρn) (hhn : OpNormLe hn t)
    (hχ : |χ - 1| ≤ a1) (hJ : OpNormLe J a2) (ht : 0 ≤ t) :
    |χ * ρn - ρn| ≤ a1 * ρn ∧ OpNormLe (J + χ • hn - hn) (a2 + a1 * t) := by
  refine ⟨?_, ?_⟩
  · have : χ * ρn - ρn = (χ - 1) * ρn := by ring
    rw [this, abs_mul, abs_of_nonneg hρn0]
    exact mul_le_mul_of_nonneg_right hχ hρn0
  · have hid : J + χ • hn - hn = J + (χ - 1) • hn := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hid]
    refine (hJ.add (hhn.smul (χ - 1))).mono ?_
    nlinarith only [mul_le_mul_of_nonneg_right hχ ht]

end IsotropicDrift.Construction

end
