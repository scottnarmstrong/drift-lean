/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The final scale inequality of the outgoing bound (Section 11)

With `Y = r^{2δ₁} ≥ 1`, `X = r^{0.99δ₁}`, `Z = r^{1.01 δ₁}`, `P = C_d^{n+2}` and `W = l^{-1/2} d_ν`:
`C (1+n)(1+Cov) X W (1 + 2 (n+1) P Y) ≤ X Y Z W` as soon as `3 C (1+Cov)(1+n)² P ≤ Z`.
-/

public section

namespace IsotropicDrift.Construction

/-- The real arithmetic behind `C(1+n)²Λ_n ≤ r^{0.5δ₁}`. -/
theorem newres_outgoing_arith {Cg Cov P Y Z X W : ℝ} (n : ℕ) (hCg : 0 ≤ Cg) (hCov : 0 ≤ Cov)
    (hP : 1 ≤ P) (hY : 1 ≤ Y) (hX : 0 ≤ X) (hW : 0 ≤ W)
    (h : 3 * Cg * (1 + Cov) * ((1 + (n : ℝ)) ^ 2 * P) ≤ Z) :
    Cg * (1 + (n : ℝ)) * (1 + Cov) * (X * W) * (1 + 2 * ((n : ℝ) + 1) * (P * Y)) ≤
      X * Y * Z * W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 1 + 2 * ((n : ℝ) + 1) * (P * Y) ≤ Y * (3 * ((n : ℝ) + 1) * P) := by
    nlinarith only [hP, hY, hn, mul_nonneg (sub_nonneg.2 hY) (sub_nonneg.2 hP),
      mul_nonneg hn (sub_nonneg.2 hY), mul_nonneg hn (sub_nonneg.2 hP),
      mul_nonneg (mul_nonneg hn (sub_nonneg.2 hY)) (sub_nonneg.2 hP)]
  have hc : 0 ≤ Cg * (1 + (n : ℝ)) * (1 + Cov) := by positivity
  have h2 : Cg * (1 + (n : ℝ)) * (1 + Cov) * (1 + 2 * ((n : ℝ) + 1) * (P * Y)) ≤ Y * Z := by
    calc Cg * (1 + (n : ℝ)) * (1 + Cov) * (1 + 2 * ((n : ℝ) + 1) * (P * Y))
        ≤ Cg * (1 + (n : ℝ)) * (1 + Cov) * (Y * (3 * ((n : ℝ) + 1) * P)) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = Y * (3 * Cg * (1 + Cov) * ((1 + (n : ℝ)) ^ 2 * P)) := by ring
      _ ≤ Y * Z := mul_le_mul_of_nonneg_left h (by linarith only [hY])
  calc Cg * (1 + (n : ℝ)) * (1 + Cov) * (X * W) * (1 + 2 * ((n : ℝ) + 1) * (P * Y))
      = (X * W) * (Cg * (1 + (n : ℝ)) * (1 + Cov) * (1 + 2 * ((n : ℝ) + 1) * (P * Y))) := by
        ring
    _ ≤ (X * W) * (Y * Z) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hX hW)
    _ = X * Y * Z * W := by ring

end IsotropicDrift.Construction

end
