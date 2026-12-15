/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The exponents and constants of the Harnack proof (Section 9)

`κ = d/(d - 3/2)`, `2* = 2d/(d-2)`; `c_t = 4|t-1|/t²`, `m_t = 2(1 + |t|⁻¹)`,
`M_t = t²(1+t²)(1 + (t-1)⁻²)` (Step 3), the exponent identities of Steps 2–3 and the bound
`m_t² c_t⁻² + c_t⁻¹ ≤ M_t`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

/-- `κ = d/(d - 3/2)`. -/
@[expose] noncomputable def harnackKappa (d : ℝ) : ℝ := d / (d - 3 / 2)

/-- `2* = 2d/(d-2)`. -/
@[expose] noncomputable def sobolevTwoStar (d : ℝ) : ℝ := 2 * d / (d - 2)

/-- `c_t = 4|t-1|/t²`. -/
@[expose] noncomputable def harnackCt (t : ℝ) : ℝ := 4 * |t - 1| / t ^ 2

/-- `m_t = 2(1 + |t|⁻¹)`. -/
@[expose] noncomputable def harnackMt (t : ℝ) : ℝ := 2 * (1 + |t|⁻¹)

/-- `M_t = t²(1+t²)(1+(t-1)⁻²)`. -/
@[expose] noncomputable def harnackBigM (t : ℝ) : ℝ := t ^ 2 * (1 + t ^ 2) * (1 + ((t - 1) ^ 2)⁻¹)

theorem harnackKappa_gt_one {d : ℝ} (hd : 3 / 2 < d) : 1 < harnackKappa d := by
  unfold harnackKappa
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem harnackKappa_le_two {d : ℝ} (hd : 3 ≤ d) : harnackKappa d ≤ 2 := by
  unfold harnackKappa
  rw [div_le_iff₀ (by linarith)]; linarith

/-- `(1+κ)/4 = (4d-3)/(8d-12)` (the exponent of `λ` in the statement of `t.harnack`). -/
theorem harnackKappa_exponent {d : ℝ} (hd : 3 / 2 < d) :
    (1 + harnackKappa d) / 4 = (4 * d - 3) / (8 * d - 12) := by
  unfold harnackKappa
  have h1 : d - 3 / 2 ≠ 0 := by linarith
  have h2 : d * 2 - 3 ≠ 0 := by linarith
  rw [show 8 * d - 12 = 8 * (d - 3 / 2) by ring, show 4 * d - 3 = 2 * ((d - 3 / 2) + d) by ring]
  field_simp
  ring

/-- `1/(2κ) - 1/2* = 1/(4d)` (Hölder on `B_1`, Section 9). -/
theorem harnack_holder_gap {d : ℝ} (hd : 2 < d) :
    1 / (2 * harnackKappa d) - 1 / sobolevTwoStar d = 1 / (4 * d) := by
  unfold harnackKappa sobolevTwoStar
  have h1 : d - 3 / 2 ≠ 0 := by linarith
  have h2 : d - 2 ≠ 0 := by linarith
  have h3 : d ≠ 0 := by linarith
  field_simp; ring

/-- `(d-1)/(2d) = 1/3 · 1/2 + 2/3 · 1/(2κ)` (Section 9). -/
theorem harnack_interp_E {d : ℝ} (hd : 3 / 2 < d) :
    (d - 1) / (2 * d) = 1 / 3 * (1 / 2) + 2 / 3 * (1 / (2 * harnackKappa d)) := by
  unfold harnackKappa
  have h1 : d - 3 / 2 ≠ 0 := by linarith
  have h3 : d ≠ 0 := by linarith
  field_simp; ring

/-- `(d-1)/(2d) = 1/2 · 1/2 + 1/2 · 1/2*` (Section 9). -/
theorem harnack_interp_I {d : ℝ} (hd : 2 < d) :
    (d - 1) / (2 * d) = 1 / 2 * (1 / 2) + 1 / 2 * (1 / sobolevTwoStar d) := by
  unfold sobolevTwoStar
  have h2 : d - 2 ≠ 0 := by linarith
  have h3 : d ≠ 0 := by linarith
  field_simp; ring

/-- The power of `λ` cancels: `(1+κ)/2 - κ/2 - 1/2 = 0` (Section 9). -/
theorem harnack_lambda_cancel (κ : ℝ) : (1 + κ) / 2 - κ / 2 - 1 / 2 = 0 := by ring

/-- `m_t² c_t⁻² + c_t⁻¹ ≤ M_t` for `t ≠ 0, 1` (Section 9). -/
theorem harnack_mt_ct_le_bigM {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    harnackMt t ^ 2 / harnackCt t ^ 2 + 1 / harnackCt t ≤ harnackBigM t := by
  unfold harnackMt harnackCt harnackBigM
  have hu : 0 < |t| := abs_pos.mpr h0
  have hv : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr h1)
  rw [← sq_abs t, ← sq_abs (t - 1)]
  set u := |t|
  set v := |t - 1|
  have key : (u + 1) ^ 2 + v ≤ 4 * (1 + u ^ 2) * (v ^ 2 + 1) := by
    nlinarith [sq_nonneg (u - 1), sq_nonneg (v - 1), mul_nonneg (sq_nonneg u) (sq_nonneg v),
      sq_nonneg u, sq_nonneg v]
  have e1 : (2 * (1 + u⁻¹)) ^ 2 / (4 * v / u ^ 2) ^ 2 + 1 / (4 * v / u ^ 2) =
      u ^ 2 * ((u + 1) ^ 2 + v) / (4 * v ^ 2) := by
    field_simp; ring
  have e2 : u ^ 2 * (1 + u ^ 2) * (1 + (v ^ 2)⁻¹) =
      u ^ 2 * ((1 + u ^ 2) * (v ^ 2 + 1)) / v ^ 2 := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < u ^ 2 * v ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg u), mul_pos hu hv]

end IsotropicDrift.Foundations.HarnackTools
