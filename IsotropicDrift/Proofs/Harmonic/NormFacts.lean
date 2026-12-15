/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Proofs.Harmonic.L2Calculus
import IsotropicDrift.Proofs.Harmonic.FieldFacts
import PDEFoundation.Sobolev.H1.Basic

/-!
# Unnormalized and normalized norms of vector fields

The relation between `vecAvgLpNorm` and `vecLpNorm`, the norm of a field cut off to the
complement of an obstacle, and the comparison of two fields by a pointwise bound.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem vecLpNorm_toReal_eq (U : Set (Vec d)) (F : Vec d → Vec d) :
    (vecLpNorm 2 U F).toReal = l2n (volumeOn U) (fun y => vecEuclideanNorm (F y)) := rfl

/-- The normalized norm is the unnormalized one over the square root of the volume. -/
theorem vecAvgLpNorm_toReal (U : Set (Vec d)) {F : Vec d → Vec d}
    (hF : AEMeasurable F (volumeOn U)) :
    (vecAvgLpNorm 2 U F).toReal = (vecLpNorm 2 U F).toReal / Real.sqrt (volume U).toReal := by
  unfold vecAvgLpNorm avgLpNorm vecLpNorm
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ (aem_norm hF).aestronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_inv, Real.sqrt_eq_rpow,
    Real.inv_rpow ENNReal.toReal_nonneg]
  have h2 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [h2]
  ring

/-- The norm of a field cut to the complement of `K` is the norm of the field there. -/
theorem vecLpNorm_vecIndicator_compl {K : Set (Vec d)} (hK : MeasurableSet K) (U : Set (Vec d))
    (F : Vec d → Vec d) :
    vecLpNorm 2 U (vecIndicator Kᶜ F) = vecLpNorm 2 (U \ K) F := by
  have hpt : (fun y => vecEuclideanNorm (vecIndicator Kᶜ F y)) =
      Kᶜ.indicator (fun y => vecEuclideanNorm (F y)) := by
    funext y
    unfold vecIndicator
    by_cases hy : y ∈ Kᶜ
    · simp [hy]
    · simp [hy, vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)]
  unfold vecLpNorm
  rw [hpt, eLpNorm_indicator_eq_eLpNorm_restrict hK.compl, Measure.restrict_restrict hK.compl,
    sdiff_eq, inter_comm]

/-- Comparison of two fields by a pointwise bound. -/
theorem vecLpNorm_toReal_le_mul {U : Set (Vec d)} {F G : Vec d → Vec d} {c : ℝ} (hc : 0 ≤ c)
    (hF : AEMeasurable F (volumeOn U)) (hG : GradMemL2On U G)
    (h : ∀ᵐ y ∂volumeOn U, vecEuclideanNorm (F y) ≤ c * vecEuclideanNorm (G y)) :
    (vecLpNorm 2 U F).toReal ≤ c * (vecLpNorm 2 U G).toReal := by
  rw [vecLpNorm_toReal_eq, vecLpNorm_toReal_eq]
  have hGm := hG.memLp_vecEuclideanNorm
  have h1 := l2n_mono (f := fun y => vecEuclideanNorm (F y)) (aem_norm hF).aestronglyMeasurable
    (hGm.const_mul c) (h.mono fun y hy => by rwa [abs_of_nonneg (vecEuclideanNorm_nonneg _)])
  exact h1.trans (le_of_eq (l2n_const_mul hc _))

end IsotropicDrift.Construction

end
