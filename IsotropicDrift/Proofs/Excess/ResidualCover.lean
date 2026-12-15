/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Summing the (d)-th powers of residual bounds on a finite cover -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem lintegral_rpow_eq_eLpNorm_dim {ν : Measure (Vec d)} (hd : 0 < d)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫⁻ x, ‖f x‖ₑ ^ (d : ℝ) ∂ν) = eLpNorm f (d : ℕ) ν ^ (d : ℝ) := by
  have hd0 : ((d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [eLpNorm_eq_eLpNorm' hd0 (ENNReal.natCast_ne_top _) hf, ENNReal.toReal_natCast]
  exact lintegral_rpow_enorm_eq_rpow_eLpNorm' (by exact_mod_cast hd)

/-- A finite cover up to null sets costs the (d)-th root of its size. This is the
summation used for the grid in Section 12 and the stage-`n` tiles in Section 12. -/
theorem eLpNorm_dim_le_of_finite_cover {ι : Type*} [Fintype ι]
    (hd : 0 < d) {f : Vec d → ℝ} {μ : Measure (Vec d)} (hf : AEStronglyMeasurable f μ)
    {D : Set (Vec d)} {U : ι → Set (Vec d)} (hcover : D ≤ᵐ[μ] ⋃ i, U i)
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm f (d : ℕ) (μ.restrict (U i)) ≤ B) :
    eLpNorm f (d : ℕ) (μ.restrict D) ≤ ((Fintype.card ι : ℕ) : ℝ≥0∞) ^ (d : ℝ)⁻¹ * B := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := calc
    (∫⁻ x in D, ‖f x‖ₑ ^ (d : ℝ) ∂μ) ≤
        ∫⁻ x in ⋃ i, U i, ‖f x‖ₑ ^ (d : ℝ) ∂μ :=
      lintegral_mono' (Measure.restrict_mono_ae hcover) le_rfl
    _ ≤ ∑' i, ∫⁻ x in U i, ‖f x‖ₑ ^ (d : ℝ) ∂μ := lintegral_iUnion_le U _
    _ ≤ ∑' _ : ι, B ^ (d : ℝ) := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [lintegral_rpow_eq_eLpNorm_dim hd hf.restrict]
      exact ENNReal.rpow_le_rpow (hB i) hd'.le
    _ = ((Fintype.card ι : ℕ) : ℝ≥0∞) * B ^ (d : ℝ) := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [lintegral_rpow_eq_eLpNorm_dim hd hf.restrict] at h
  have h' := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hd'.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hd'.le),
    ENNReal.rpow_rpow_inv hd'.ne', ENNReal.rpow_rpow_inv hd'.ne'] at h'
  exact h'

end IsotropicDrift.Construction

end
