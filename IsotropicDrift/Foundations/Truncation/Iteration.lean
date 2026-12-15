/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.Iteration

/-!
# Level-set cutoff for truncation

The positive-increment version of the iteration in
Section 8. Allowing a positive excess in the cutoff also handles
a source with zero norm.
-/

public section

namespace IsotropicDrift.Foundations.Truncation

/-- The level-set recurrence forces vanishing at every level above the cutoff
`t + 2^(d-1) C M^(1/(2d))`. -/
theorem levelSet_eq_zero_above_cutoff {d : ℕ} (hd : 3 ≤ d)
    {N : ℝ → ℝ} {t k M C : ℝ}
    (hN : ∀ v, 0 ≤ N v) (hmono : Antitone N) (hM : N t ≤ M) (hC : 0 ≤ C)
    (hk : t + (2 : ℝ) ^ ((d : ℝ) - 1) * C * M ^ (1 / (2 * (d : ℝ))) < k)
    (hrec : ∀ v w, t ≤ v → v < w → w < k →
      (w - v) * N w ^ (((d : ℝ) - 2) / (2 * d)) ≤
        C * N v ^ (((d : ℝ) - 1) / (2 * d))) :
    N k = 0 := by
  let B := (2 : ℝ) ^ ((d : ℝ) - 1) * C * M ^ (1 / (2 * (d : ℝ)))
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC)
      (Real.rpow_nonneg ((hN t).trans hM) _)
  have hBk : B < k - t := by linarith only [hk]
  have he : t + (k - t) = k := by ring
  rw [← he]
  apply SobolevAdapt.levelSet_eq_zero_twoStar hd hN hmono hM (hB.trans_lt hBk) hC
  · have hp : 0 ≤ (1 / 2 : ℝ) ^ ((d : ℝ) - 2) :=
      Real.rpow_nonneg (by norm_num) _
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hBk.le hp)
    have hpow : (2 : ℝ) ^ ((d : ℝ) - 1) * (1 / 2 : ℝ) ^ ((d : ℝ) - 2) = 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      rw [show (d : ℝ) - 1 + -((d : ℝ) - 2) = 1 by ring, Real.rpow_one]
    dsimp only [B]
    calc
      2 * C * M ^ (1 / (2 * (d : ℝ))) =
          ((2 : ℝ) ^ ((d : ℝ) - 1) * (1 / 2 : ℝ) ^ ((d : ℝ) - 2)) *
            C * M ^ (1 / (2 * (d : ℝ))) := by rw [hpow]
      _ = _ := by ring
  · simpa only [he] using hrec

end IsotropicDrift.Foundations.Truncation
