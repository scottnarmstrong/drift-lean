/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.LocalDirichlet
import PDEFoundation.Sobolev.H1.ZeroExtension

/-! # Restriction to the balls in the comparison argument -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

/-- Restrict the bounded and coercive coefficient and the off-obstacle contrast. -/
theorem nearIdentityOn_subset {U V K : Set (Vec d)} {cEff : ℝ}
    {a : Vec d → Mat d} (ha : IsNearIdentityOff cEff U K a) (hVU : V ⊆ U) :
    IsNearIdentityOff cEff V K a := by
  obtain ⟨hm, ⟨B, hB⟩, ⟨c, hc, hcoer⟩, hclose⟩ := ha
  have hμ := Measure.restrict_mono hVU (le_rfl (a := (volume : Measure (Vec d))))
  have hdiff : V \ K ⊆ U \ K := fun _ h => ⟨hVU h.1, h.2⟩
  exact ⟨hm.mono_measure hμ, ⟨B, hB.filter_mono (ae_mono hμ)⟩,
    ⟨c, hc, hcoer.filter_mono (ae_mono hμ)⟩,
    hclose.filter_mono (ae_mono (Measure.restrict_mono hdiff le_rfl))⟩

/-- The homogeneous equation on a smaller ball, as used at
Section 8. A zero-trace test is extended by zero. -/
theorem homogeneous_restrict {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (a : Vec d → Mat d) (h : H1Function U)
    (he : ∀ φ : H10Function U, ∫ y in U,
      vecDot (matVecMul (a y) (h.grad y)) (φ.grad y) = 0) :
    ∀ φ : H10Function V, ∫ y in V,
      vecDot (matVecMul (a y) ((h.restrict hV hVU).grad y)) (φ.grad y) = 0 := by
  intro φ
  let J := fun y => matVecMul (a y) (h.grad y)
  change (∫ y in V, vecDot (J y) (φ.grad y)) = 0
  have htest := he (φ.zeroExtend hU hV hVU)
  rw [H10Function.zeroExtend_grad] at htest
  have hp (y : Vec d) : vecDot (J y) (V.indicator φ.grad y) =
      V.indicator (fun x => vecDot (J x) (φ.grad x)) y := by
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  change (∫ y in U, vecDot (J y) (V.indicator φ.grad y)) = 0 at htest
  simp only [hp] at htest
  rwa [integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at htest

/-- A bounded, measurable comparison field on a ball yields an integrable
squared error, with its normalized mean interpreted as ballEnergy. This
is the passage from Section 8 to the witness bounds. -/
theorem comparison_error_ballEnergy {x : Vec d} {r M : ℝ} (hr : 0 < r)
    {f L : Vec d → Vec d} (hf : MemVectorL2On (eBall x r) f)
    (hL : AEStronglyMeasurable L (volume.restrict (eBall x r)))
    (hbound : ∀ y ∈ eBall x r, vecEuclideanNorm (L y) ≤ M) :
    IntegrableOn (fun y => vecNormSq (f y - L y)) (eBall x r) ∧
      Real.sqrt (ballEnergy (fun y => f y - L y) x r).toReal =
        Real.sqrt (integralAverage (eBall x r) (fun y => vecNormSq (f y - L y))) := by
  let U := eBall x r
  have hLp : MemVectorL2On U L := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x hr).lt_top⟩
    intro i
    apply MemLp.of_bound ((continuous_apply i).comp_aestronglyMeasurable hL) M
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_eBall x r).measurableSet] with y hy
    exact (abs_apply_le_vecEuclideanNorm (L y) i).trans (hbound y hy)
  have hdiff : MemVectorL2On U (fun y => f y - L y) := fun i => (hf i).sub (hLp i)
  have hi : IntegrableOn (fun y => vecNormSq (f y - L y)) U := by
    simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using
      hdiff.memLp_vecEuclideanNorm.integrable_sq
  refine ⟨hi, ?_⟩
  rw [ballEnergy_eq_ofReal_average hr hi, ENNReal.toReal_ofReal, integralAverage]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ => vecNormSq_nonneg _)

end IsotropicDrift.Foundations.GradientCore

end
