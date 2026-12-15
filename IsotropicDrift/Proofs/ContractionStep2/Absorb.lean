/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.RemainingRows

/-! # Absorbing the Gaussian and gluing errors into the stage tolerance (Section 10)

For a large base exponent, `B e^{-m_n²}` and `r_n^{-1.6τ}` are at most `ε_n / 10`. -/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The Gaussian and the gluing error are at most a tenth of the stage tolerance. -/
theorem eventually_stage_errors (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      B * Real.exp (-(S.m n : ℝ) ^ 2) ≤ S.eps n / 10 ∧
        S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n / 10 := by
  have ht := K.tau_pos hα
  have hτ : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  obtain ⟨M₁, H₁⟩ := ScaleParameters.eventually_separation_gaussian K hd hα 1
  obtain ⟨M₂, H₂⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (100000 * B)
    (s := 1 / 2) (by norm_num)
  obtain ⟨M₃, H₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 100000
    (s := 0.6 * K.tau α) (by positivity)
  refine ⟨max M₁ (max M₂ M₃), fun S hS n => ?_⟩
  have hS₁ : M₁ ≤ S.mBase := (le_max_left _ _).trans hS
  have hS₂ : M₂ ≤ S.mBase := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS₃ : M₃ ≤ S.mBase := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  let r := S.r n
  have hr1 : 1 ≤ r := by
    change (1 : ℝ) ≤ (3 : ℝ) ^ S.m n
    exact one_le_pow₀ (by norm_num)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have heps : S.eps n / 10 = r ^ (-K.tau α) / 10 ^ 4 / 10 := rfl
  have hpow : ∀ s : ℝ, 0 ≤ s → 0 < r ^ s := fun s _ => Real.rpow_pos_of_pos hr s
  constructor
  · -- Gaussian
    have hg := H₁ S hS₁ n
    have hu : (0 : ℝ) ≤ (K.upsilon α : ℝ) := Nat.cast_nonneg _
    have hδ : 0 < K.delta1 α := by rw [K.delta1_eq]; positivity
    have hneg : r ^ (-7 * (K.upsilon α : ℝ) * K.delta1 α / 8) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by
        have := mul_nonneg hu hδ.le
        linarith only [this])
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ K.upsilon α := one_le_pow₀ (by norm_num)
    have hr133 : r ≤ r ^ (1.33 * (d : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one r]
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]
    have hE := Real.exp_nonneg (-(S.m n : ℝ) ^ 2)
    have hstep : r * Real.exp (-(S.m n : ℝ) ^ 2) ≤ 1 / 2 := by
      calc r * Real.exp (-(S.m n : ℝ) ^ 2)
          ≤ 1 * (2 : ℝ) ^ K.upsilon α * r ^ (1.33 * (d : ℝ)) * Real.exp (-(S.m n : ℝ) ^ 2) := by
            have := mul_le_mul hr133 h2 zero_le_one (hpow _ (by positivity)).le
            nlinarith only [this, hE, hr1]
        _ ≤ 1 / 2 * r ^ (-7 * (K.upsilon α : ℝ) * K.delta1 α / 8) := hg
        _ ≤ 1 / 2 * 1 := mul_le_mul_of_nonneg_left hneg (by norm_num)
        _ = 1 / 2 := mul_one _
    have hC := H₂ S hS₂ n
    change 100000 * B ≤ r ^ (1 / 2 : ℝ) at hC
    have hexp : Real.exp (-(S.m n : ℝ) ^ 2) ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]
      linarith only [hstep, mul_comm r (Real.exp (-(S.m n : ℝ) ^ 2))]
    have hr12 : r ^ (1 / 2 : ℝ) * r⁻¹ = r ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      norm_num
    have hτr : r ^ (-(1 / 2 : ℝ)) ≤ r ^ (-K.tau α) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    have hrinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    rw [heps]
    calc B * Real.exp (-(S.m n : ℝ) ^ 2) ≤ B * r⁻¹ := mul_le_mul_of_nonneg_left hexp hB
      _ ≤ (r ^ (1 / 2 : ℝ) / 100000) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [hC]) hrinv
      _ = r ^ (-(1 / 2 : ℝ)) / 100000 := by rw [div_mul_eq_mul_div, hr12]
      _ ≤ r ^ (-K.tau α) / 100000 := by gcongr
      _ = _ := by ring
  · have hC := H₃ S hS₃ n
    change 100000 ≤ r ^ (0.6 * K.tau α) at hC
    rw [heps]
    have hsplit : r ^ (-(1.6 * K.tau α)) = r ^ (-K.tau α) * (r ^ (0.6 * K.tau α))⁻¹ := by
      rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      ring_nf
    have hinv : (r ^ (0.6 * K.tau α))⁻¹ ≤ 1 / 100000 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hC
    rw [hsplit]
    have hnn : 0 ≤ r ^ (-K.tau α) := Real.rpow_nonneg hr.le _
    calc r ^ (-K.tau α) * (r ^ (0.6 * K.tau α))⁻¹ ≤ r ^ (-K.tau α) * (1 / 100000) :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = _ := by ring

end IsotropicDrift.Construction
