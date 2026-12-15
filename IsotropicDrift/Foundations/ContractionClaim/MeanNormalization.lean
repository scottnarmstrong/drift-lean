/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.VectorMeanRestriction
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith

/-! # Normalized spatial means in expectation

The paper, Section 10.
The coordinate and Bochner means agree, and a measurable spatial mean is
integrable in probability when the spatial squared energy is integrable.
-/

public section

open MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ContractionClaim

variable {d : ℕ} {U : Set (Vec d)}

/-- Coordinatewise normalized spatial averages agree with the Bochner
integral for the normalized measure. -/
theorem integral_normalized_eq_vector_mean (hU : 0 < volume U) (hUf : volume U < ⊤)
    {Y : Vec d → Vec d} (hY : MemVectorL2On U Y) :
    (∫ x, Y x ∂normalizedVolumeOn U) = vectorIntegralAverage U Y := by
  let : IsProbabilityMeasure (normalizedVolumeOn U) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hU hUf
  have hI (i : Fin d) : Integrable (fun x => Y x i) (normalizedVolumeOn U) :=
    (memLp_normalizedVolumeOn_of_memLpOn (hY i) hU).integrable (by norm_num)
  ext i
  rw [eval_integral hI, vectorIntegralAverage_apply, integral_normalizedVolumeOn_eq_integralAverage]

/-- The spatial mean depends only on the spatial almost-everywhere class. -/
theorem vector_mean_congr {Y Z : Vec d → Vec d} (h : Y =ᵐ[volume.restrict U] Z) :
    vectorIntegralAverage U Y = vectorIntegralAverage U Z := by
  ext i
  rw [vectorIntegralAverage_apply, vectorIntegralAverage_apply]
  exact integralAverage_congr_ae (h.mono fun _ hx => congrFun hx i)

/-- The squared spatial energy controls the norm of the spatial mean. -/
theorem integrable_vector_mean_of_energy {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hU : IsOpen U) (hUp : 0 < volume U)
    (hUf : volume U < ⊤) {Y : Ω → Vec d → Vec d}
    (hY : ∀ w, MemVectorL2On U (Y w))
    (hm : AEMeasurable (fun w => vectorIntegralAverage U (Y w)) ν)
    (hE : Integrable (fun w => integralAverage U (fun x => vecEuclideanNorm (Y w x) ^ 2)) ν) :
    Integrable (fun w => vectorIntegralAverage U (Y w)) ν := by
  let E := fun w => integralAverage U (fun x => vecEuclideanNorm (Y w x) ^ 2)
  refine (hE.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  have he : 0 ≤ E w :=
    integralAverage_nonneg hU.measurableSet (fun _ _ => sq_nonneg _)
  have hs : Real.sqrt (E w) ≤ E w + 1 := by
    have hn := Real.sqrt_nonneg (E w)
    have hsq := Real.sq_sqrt he
    nlinarith only [hsq, sq_nonneg (Real.sqrt (E w) - 1)]
  have h := vecEuclideanNorm_vectorIntegralAverage_le_sqrt_integralAverage_vecNormSq (hY w) hUp hUf
  simp only [← vecEuclideanNorm_sq] at h
  exact (norm_le_vecEuclideanNorm _).trans (h.trans hs)

end IsotropicDrift.Foundations.ContractionClaim

end
