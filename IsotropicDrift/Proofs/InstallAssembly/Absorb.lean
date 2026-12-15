/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Foundations.Params.Absorption

/-!
# Absorbing `2^{B (n+10)²}` and powers of `log r` into powers of `r_n`

For the constants chosen before the dimensional constants, `A · 2^{B (n+10)²} (1 + log r_n)² ≤ r_n^s`
once the base exponent is large (`l.entrance`(b), used in Section 13, proof of `(ii)`–`(iv)`).
-/

public section

namespace IsotropicDrift.ScaleParameters

variable {d : ℕ} (K : DimensionalConstants d) {α : ℝ}

private theorem instAsm_one_add_log_le {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    1 + Real.log r ≤ (1 + 1 / ε) * r ^ ε := by
  have h1 : Real.log r ≤ r ^ ε / ε := Real.log_le_rpow_div (zero_le_one.trans hr) hε
  have h2 : (1 : ℝ) ≤ r ^ ε := Real.one_le_rpow hr hε.le
  have h3 : r ^ ε / ε = (1 / ε) * r ^ ε := by ring
  nlinarith only [h1, h2, h3]

/-- **Entrance (b), with logarithms.** -/
theorem instAsm_absorb_log (hα : 1 < α) (A B : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      |A| * (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) * (1 + Real.log (S.r n)) ^ 3 ≤ S.r n ^ s := by
  have hs3 : 0 < s / 3 := by positivity
  have hs9 : 0 < s / 9 := by positivity
  obtain ⟨M₁, H₁⟩ := eventually_const_le_r_rpow K hα (|A| * (1 + 1 / (s / 9)) ^ 3) hs3
  obtain ⟨M₂, H₂⟩ := eventually_two_rpow_stage_le_r_rpow K hα B hs3
  refine ⟨max M₁ M₂, fun S hS n => ?_⟩
  have hr : 1 ≤ S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hr0 : 0 < S.r n := zero_lt_one.trans_le hr
  have h1 := H₁ S ((le_max_left _ _).trans hS) n
  have h2 := H₂ S ((le_max_right _ _).trans hS) n
  have hl := instAsm_one_add_log_le hr hs9
  have hl0 : 0 ≤ 1 + Real.log (S.r n) := by
    have := Real.log_nonneg hr
    linarith only [this]
  have hl2 : (1 + Real.log (S.r n)) ^ 3 ≤ (1 + 1 / (s / 9)) ^ 3 * S.r n ^ (s / 3) := by
    calc (1 + Real.log (S.r n)) ^ 3 ≤ ((1 + 1 / (s / 9)) * S.r n ^ (s / 9)) ^ 3 :=
          pow_le_pow_left₀ hl0 hl 3
      _ = (1 + 1 / (s / 9)) ^ 3 * (S.r n ^ (s / 9)) ^ 3 := by ring
      _ = (1 + 1 / (s / 9)) ^ 3 * S.r n ^ (s / 3) := by
          have e : (S.r n ^ (s / 9)) ^ 3 = S.r n ^ (s / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
            congr 1
            push_cast
            ring
          rw [e]
  have hp1 : 0 ≤ (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) := Real.rpow_nonneg (by norm_num) _
  have hpos : 0 ≤ S.r n ^ (s / 3) := Real.rpow_nonneg hr0.le _
  calc |A| * (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) * (1 + Real.log (S.r n)) ^ 3
      ≤ |A| * (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) *
          ((1 + 1 / (s / 9)) ^ 3 * S.r n ^ (s / 3)) :=
        mul_le_mul_of_nonneg_left hl2 (mul_nonneg (abs_nonneg _) hp1)
    _ = (|A| * (1 + 1 / (s / 9)) ^ 3) * (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) * S.r n ^ (s / 3) := by
        ring
    _ ≤ S.r n ^ (s / 3) * S.r n ^ (s / 3) * S.r n ^ (s / 3) := by
        gcongr
    _ = S.r n ^ s := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 1
        ring

end IsotropicDrift.ScaleParameters

end
