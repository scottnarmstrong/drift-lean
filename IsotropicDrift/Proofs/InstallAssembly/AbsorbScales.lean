/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.InstallAssembly.Absorb
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The scale conditions of `p.install`(ii)–(iv)

`l.entrance`(b) (Appendix A): for the constants chosen before the dimensional constants,
`2^{C(n+10)²} (log r)^k ≤ r^{s}` for every stage once the base exponent is large. The four
conditions below are those used at the end of the proofs of `(ii)`, `(iii)` and `(iv)`
(Section 13): the factors `C Λ² log r`, `143 Λ W₀`, the smallness of `|Q ∖ Q₀|`
and `13^d M · 128 C Λ W₀ r^{-.089τ}`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem instAsm_log_pow_le {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ (1 + Real.log r) ^ 3 ∧ Real.log r ^ 2 ≤ (1 + Real.log r) ^ 3 ∧
      Real.log r ^ 3 ≤ (1 + Real.log r) ^ 3 := by
  have h0 : 0 ≤ Real.log r := Real.log_nonneg hr
  have h1 : 1 ≤ 1 + Real.log r := by linarith only [h0]
  have h2 : Real.log r ≤ 1 + Real.log r := by linarith only
  refine ⟨?_, ?_, ?_⟩
  · exact h2.trans (le_self_pow₀ h1 (by norm_num))
  · exact (pow_le_pow_left₀ h0 h2 2).trans (pow_le_pow_right₀ h1 (by norm_num))
  · exact pow_le_pow_left₀ h0 h2 3

/-- The scale conditions. -/
theorem instAsm_absorb_scales (C₁ Cu Ccount Crad : ℝ) (hC₁ : 0 ≤ C₁) :
    ForHierarchyScales d fun K α S => ∀ n : ℕ,
      (C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n)) * |Cu| ≤
          S.r n ^ (0.02 * K.tau α) ∧
      143 * ((C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n)) *
          (Ccount * Real.log (S.r n))) ≤ S.r n ^ (0.0195 * K.tau α) ∧
      2 * (9 / 5 : ℝ) ^ d * |Ccount| * (1 + Real.log (S.r n)) ^ 3 ≤ S.r n ^ (2.25 * K.tau α) ∧
      128 * 130 ^ d * Crad * Ccount ^ 2 *
          (C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n)) * Real.log (S.r n) ^ 2 ≤
          S.r n ^ (0.0895 * K.tau α) := by
  refine forHierarchyScales_of_threshold 0 fun K _ α hα _ => ?_
  have ht := K.tau_pos hα
  obtain ⟨M₁, H₁⟩ := ScaleParameters.instAsm_absorb_log K hα (C₁ * |Cu|) C₁
    (show 0 < 0.02 * K.tau α by positivity)
  obtain ⟨M₂, H₂⟩ := ScaleParameters.instAsm_absorb_log K hα (143 * C₁ * Ccount) C₁
    (show 0 < 0.0195 * K.tau α by positivity)
  obtain ⟨M₃, H₃⟩ := ScaleParameters.instAsm_absorb_log K hα (2 * (9 / 5 : ℝ) ^ d * |Ccount|) 0
    (show 0 < 2.25 * K.tau α by positivity)
  obtain ⟨M₄, H₄⟩ := ScaleParameters.instAsm_absorb_log K hα
    (128 * 130 ^ d * Crad * Ccount ^ 2 * C₁) C₁ (show 0 < 0.0895 * K.tau α by positivity)
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun S hS n => ?_⟩
  have hr : 1 ≤ S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  obtain ⟨hl1, hl2, hl3⟩ := instAsm_log_pow_le hr
  have h0 : 0 ≤ Real.log (S.r n) := Real.log_nonneg hr
  have hp : 0 ≤ (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) := Real.rpow_nonneg (by norm_num) _
  have g1 := H₁ S (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hS) n
  have g2 := H₂ S (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hS) n
  have g3 := H₃ S (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hS) n
  have g4 := H₄ S (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hS) n
  have hP : 0 ≤ (1 + Real.log (S.r n)) ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ g1
    rw [abs_of_nonneg (mul_nonneg hC₁ (abs_nonneg _))]
    calc C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n) * |Cu|
        = (C₁ * |Cu|) * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n) := by ring
      _ ≤ (C₁ * |Cu|) * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * (1 + Real.log (S.r n)) ^ 3 :=
          mul_le_mul_of_nonneg_left hl1 (mul_nonneg (mul_nonneg hC₁ (abs_nonneg _)) hp)
  · refine le_trans ?_ g2
    calc 143 * (C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n) *
          (Ccount * Real.log (S.r n)))
        = (143 * C₁ * Ccount) * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n) ^ 2 := by ring
      _ ≤ |143 * C₁ * Ccount| * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (S.r n) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp)
            (by positivity)
      _ ≤ |143 * C₁ * Ccount| * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * (1 + Real.log (S.r n)) ^ 3 :=
          mul_le_mul_of_nonneg_left hl2 (mul_nonneg (abs_nonneg _) hp)
  · have e : abs (2 * (9 / 5 : ℝ) ^ d * |Ccount|) = 2 * (9 / 5 : ℝ) ^ d * |Ccount| :=
      abs_of_nonneg (by positivity)
    rw [e] at g3
    simpa using g3
  · refine le_trans ?_ g4
    calc 128 * 130 ^ d * Crad * Ccount ^ 2 * (C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) *
          Real.log (S.r n)) * Real.log (S.r n) ^ 2
        = (128 * 130 ^ d * Crad * Ccount ^ 2 * C₁) * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) *
          Real.log (S.r n) ^ 3 := by ring
      _ ≤ |128 * 130 ^ d * Crad * Ccount ^ 2 * C₁| * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) *
          Real.log (S.r n) ^ 3 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp)
            (by positivity)
      _ ≤ |128 * 130 ^ d * Crad * Ccount ^ 2 * C₁| * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) *
          (1 + Real.log (S.r n)) ^ 3 :=
          mul_le_mul_of_nonneg_left hl3 (mul_nonneg (abs_nonneg _) hp)

end IsotropicDrift.Construction

end
