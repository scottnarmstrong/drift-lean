/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Numerical bounds in the sparse comparison (Section 14)

`N_ball ≤ C R/w ≤ C (1 + m)` and `N_ball (s/R)^{1/2} ≤ C (1 + m)^{1/2}` for the outer boundary
(`s = w/4`), and `N_ball (s/R)^{1/2} ≤ C m L_U^{-1/2}` for the fill boundaries (`s = .12 r`).
-/

public section

namespace IsotropicDrift.Construction

/-- The outer-boundary count: `3(⌊16√d R_*/w⌋ + 1) ≤ 95 √d R/w`. -/
theorem sparse_outer_count {u R Rs w : ℝ} (hu : 1 ≤ u) (hR : 0 < R) (hw : 0 < w) (hRs0 : 0 < Rs)
    (hRs : Rs ≤ 19 / 10 * R) (hwR : w ≤ 35 / 100 * R) :
    3 * ((⌊u * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) ≤ 95 * u * (R / w) := by
  have hb : 1 ≤ R / w := by rw [le_div_iff₀ hw]; linarith only [hwR, hR]
  have h1 : (⌊u * (2 * Rs) / (w / 8)⌋₊ : ℝ) ≤ u * (2 * Rs) / (w / 8) :=
    Nat.floor_le (by positivity)
  have h2 : u * (2 * Rs) / (w / 8) ≤ 304 / 10 * u * (R / w) := by
    have : u * (2 * Rs) / (w / 8) = 16 * u * (Rs / w) := by field_simp; ring
    rw [this]
    have : Rs / w ≤ 19 / 10 * (R / w) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hRs hw.le
    nlinarith only [this, hu, hb]
  nlinarith only [h1, h2, hu, hb]

/-- **Outer boundary, numerics.** `N_ball K ≤ C(1+m) + C L_h^{1/2} R ‖Δ‖`-form, with
`K = C_R (1 + T₀³ √(s R √d) X)`, `s = w/4`. -/
theorem sparse_outer_numeric {u R Rs w m Lh CR T0 X : ℝ} (hu : 1 ≤ u) (hR : 0 < R) (hw0 : 0 < w)
    (hRs0 : 0 < Rs) (hRs : Rs ≤ 19 / 10 * R) (hwR : w ≤ 35 / 100 * R) (hm : 0 ≤ m)
    (hw : 33 / 100 * R / (1 + m) ≤ w) (hmL : 1 + m ≤ Lh) (hCR : 0 ≤ CR) (hT0 : 0 ≤ T0)
    (hX : 0 ≤ X) :
    3 * ((⌊u * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) *
        (CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X))) ≤
      380 * u * CR * (1 + m) + 95 * u * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X) := by
  have hN := sparse_outer_count hu hR hw0 hRs0 hRs hwR
  set b : ℝ := R / w with hb
  have hb1 : 1 ≤ b := by rw [hb, le_div_iff₀ hw0]; linarith only [hwR, hR]
  have hbR : R = b * w := by rw [hb]; field_simp
  have hb4 : b ≤ 4 * (1 + m) := by
    have h1 : 33 / 100 * R ≤ w * (1 + m) := by
      rwa [div_le_iff₀ (by linarith only [hm])] at hw
    rw [hbR] at h1
    nlinarith only [h1, hw0, hm, hb1]
  have hsb : Real.sqrt b ≤ 2 * Real.sqrt Lh := by
    have : b ≤ 4 * Lh := by linarith only [hb4, hmL]
    calc Real.sqrt b ≤ Real.sqrt (4 * Lh) := Real.sqrt_le_sqrt this
      _ = 2 * Real.sqrt Lh := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hKo : 0 ≤ CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X)) := by positivity
  have hKexp : CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X)) =
      CR + CR * T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X) := by ring
  -- the square root
  have hsq : Real.sqrt (w / 4 * R * u) ≤ 1 / 2 * u * Real.sqrt (w * R) := by
    have h0 : w / 4 * R * u = (1 / 4) * (w * R) * u := by ring
    rw [h0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : Real.sqrt u ≤ u := by
      calc Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hu])
        _ = u := Real.sqrt_sq (by linarith only [hu])
    have h3 : 0 ≤ Real.sqrt (w * R) := Real.sqrt_nonneg _
    nlinarith only [this, h3]
  have hbsq : b * Real.sqrt (w * R) = R * Real.sqrt b := by
    have : w * R = w ^ 2 * b := by rw [hbR]; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hw0.le]
    rw [hbR]; ring
  calc 3 * ((⌊u * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) *
        (CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X)))
      ≤ 95 * u * b * (CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X))) :=
        mul_le_mul_of_nonneg_right hN hKo
    _ = 95 * u * b * CR + 95 * u * b * CR * T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X) := by
        rw [hKexp]; ring
    _ ≤ 380 * u * CR * (1 + m) + 95 * u * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X) := by
        have h1 : 95 * u * b * CR ≤ 380 * u * CR * (1 + m) := by
          have := mul_le_mul_of_nonneg_left hb4 (by positivity : 0 ≤ 95 * u * CR)
          nlinarith only [this]
        have h2 : 95 * u * b * CR * T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X) ≤
            95 * u * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X) := by
          have hc : 0 ≤ 95 * u * b * CR * T0 ^ 3 * X := by positivity
          have h3 : b * Real.sqrt (w / 4 * R * u) ≤ u * (R * Real.sqrt Lh) := by
            calc b * Real.sqrt (w / 4 * R * u) ≤ b * (1 / 2 * u * Real.sqrt (w * R)) :=
                  mul_le_mul_of_nonneg_left hsq (by linarith only [hb1])
              _ = 1 / 2 * u * (R * Real.sqrt b) := by rw [← hbsq]; ring
              _ ≤ 1 / 2 * u * (R * (2 * Real.sqrt Lh)) := by
                  gcongr
              _ = u * (R * Real.sqrt Lh) := by ring
          calc 95 * u * b * CR * T0 ^ 3 * (Real.sqrt (w / 4 * R * u) * X)
              = (95 * u * CR * T0 ^ 3 * X) * (b * Real.sqrt (w / 4 * R * u)) := by ring
            _ ≤ (95 * u * CR * T0 ^ 3 * X) * (u * (R * Real.sqrt Lh)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = _ := by ring
        linarith only [h1, h2]

/-- **Fill boundaries, numerics.** `m C₁ K ≤ C₁ C_R m + C₁ √d C_R T₀³ L_h^{1/2} R X`, with
`K = C_R (1 + T₀³ √(.12 r R √d) X)`, `R = L_U r`, `m ≤ L_U/100`. -/
theorem sparse_fill_numeric {u r R LU Lh m C₁ CR T0 X : ℝ} (hu : 1 ≤ u) (hr : 0 < r)
    (hR : R = LU * r) (hLU : 1000 ≤ LU) (hLh : LU ≤ Lh) (hmL : m ≤ LU / 100)
    (hC₁ : 0 ≤ C₁) (hCR : 0 ≤ CR) (hT0 : 0 ≤ T0) (hX : 0 ≤ X) :
    m * C₁ * (CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * u) * X))) ≤
      C₁ * CR * m + C₁ * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X) := by
  have hLU0 : 0 < LU := by linarith only [hLU]
  have hsq : Real.sqrt (12 / 100 * r * R * u) ≤ u * (r * Real.sqrt Lh) := by
    have h0 : 12 / 100 * r * R * u = (12 / 100 * LU) * r ^ 2 * u := by rw [hR]; ring
    rw [h0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
    have h1 : Real.sqrt (12 / 100 * LU) ≤ Real.sqrt Lh :=
      Real.sqrt_le_sqrt (by linarith only [hLh, hLU])
    have h2 : Real.sqrt u ≤ u := by
      calc Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hu])
        _ = u := Real.sqrt_sq (by linarith only [hu])
    have h3 : 0 ≤ Real.sqrt (12 / 100 * LU) := Real.sqrt_nonneg _
    have h4 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
    nlinarith only [mul_le_mul h1 h2 h4 (Real.sqrt_nonneg _), hr]
  have hmsq : m * Real.sqrt (12 / 100 * r * R * u) ≤ u * (Real.sqrt Lh * R) := by
    calc m * Real.sqrt (12 / 100 * r * R * u) ≤ (LU / 100) * (u * (r * Real.sqrt Lh)) :=
          mul_le_mul hmL hsq (Real.sqrt_nonneg _) (by positivity)
      _ ≤ u * (Real.sqrt Lh * R) := by
          rw [hR]
          have : 0 ≤ u * (Real.sqrt Lh * (LU * r)) := by positivity
          nlinarith only [this]
  calc m * C₁ * (CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * u) * X)))
      = C₁ * CR * m + C₁ * CR * T0 ^ 3 * X * (m * Real.sqrt (12 / 100 * r * R * u)) := by ring
    _ ≤ C₁ * CR * m + C₁ * CR * T0 ^ 3 * X * (u * (Real.sqrt Lh * R)) := by
        gcongr
    _ = _ := by ring

end IsotropicDrift.Construction

end
