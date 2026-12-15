/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The installation error is absorbed (Section 5, `l.entrance`(b))

For every constant `C` chosen before the dimensional constants, `C r_n^{-.17τ} ≤ c_eff 2^{-(n+5)}`
at every stage once the base exponent is large.
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem install_scale_bound {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α) (C : ℝ) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n : ℕ,
      C * S.r n ^ (-(0.17 * K.tau α)) ≤ K.cEff * 2 ^ (-((n : ℝ) + 5)) := by
  have hs : 0 < 0.17 * K.tau α := by have := K.tau_pos hα; positivity
  have hc := K.cEff_pos
  have hB : 0 < max 1 (|C| / K.cEff) := lt_max_of_lt_left one_pos
  let B0 := Real.logb 2 (max 1 (|C| / K.cEff))
  obtain ⟨M, H⟩ := ScaleParameters.eventually_two_rpow_stage_le_r_rpow K hα (B0 + 1) hs
  refine ⟨M, fun S hS n => ?_⟩
  have hr : 0 < S.r n ^ (0.17 * K.tau α) :=
    Real.rpow_pos_of_pos (by unfold ScaleParameters.r; positivity) _
  have h2 := H S hS n
  have hB0 : 0 ≤ B0 := Real.logb_nonneg (by norm_num) (le_max_left _ _)
  have hpow : (2 : ℝ) ^ B0 = max 1 (|C| / K.cEff) :=
    Real.rpow_logb (by norm_num) (by norm_num) hB
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp : B0 + ((n : ℝ) + 5) ≤ (B0 + 1) * ((n : ℝ) + 10) ^ 2 := by nlinarith only [hB0, hn, mul_nonneg hB0 (by nlinarith only [hn] : (0 : ℝ) ≤ ((n : ℝ) + 10) ^ 2 - 1)]
  have h3 : (2 : ℝ) ^ B0 * 2 ^ ((n : ℝ) + 5) ≤ S.r n ^ (0.17 * K.tau α) := by
    rw [← Real.rpow_add (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans h2
  rw [hpow] at h3
  have hP : (0 : ℝ) < 2 ^ ((n : ℝ) + 5) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : |C| / K.cEff * 2 ^ ((n : ℝ) + 5) ≤ S.r n ^ (0.17 * K.tau α) :=
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le)).trans h3
  have h5 : |C| * 2 ^ ((n : ℝ) + 5) ≤ K.cEff * S.r n ^ (0.17 * K.tau α) := by
    calc |C| * 2 ^ ((n : ℝ) + 5) = K.cEff * (|C| / K.cEff * 2 ^ ((n : ℝ) + 5)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc.le
  rw [Real.rpow_neg (by unfold ScaleParameters.r; positivity), Real.rpow_neg (by norm_num),
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hr hP]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) hP.le).trans h5

/-- The installation error is absorbed at every stage (Section 5). -/
theorem forConstructionsK_install_scale (C : ℝ) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ =>
      ∀ n : ℕ, C * p.S.r n ^ (-(0.17 * p.K.tau p.α)) ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 5)) :=
  forConstructionsK_of_hierarchyScales
    (forHierarchyScales_of_threshold (Ψ := fun K α S => ∀ n : ℕ,
      C * S.r n ^ (-(0.17 * K.tau α)) ≤ K.cEff * 2 ^ (-((n : ℝ) + 5))) 0
      (fun K _ α hα _ => by
        obtain ⟨M, hM⟩ := install_scale_bound (K := K) hα C
        exact ⟨M, hM⟩)) _ (fun _ h => h)

end IsotropicDrift.Construction

end
