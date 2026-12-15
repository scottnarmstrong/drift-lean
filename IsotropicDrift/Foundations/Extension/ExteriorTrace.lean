/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorAverage

/-!
# Continuous boundary values of the exterior fill

Section 4 of an earlier version. For continuous ambient data the shrinking
nonnegative weighted averages converge to the prescribed value at every
wall point. This is the continuous-data trace needed before Sobolev gluing.
-/

public section

open MeasureTheory Set Metric PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} {η : Vec d → ℝ}

/-- The fill of a continuous ambient function converges to the ambient value
at each point in the closure of the exterior. -/
theorem continuousAt_exteriorFill_of_mem_closure {u : Vec d → ℝ} {x : Vec d}
    (hx : x ∈ closure E) (hne : E.Nonempty) (hE : MeasurableSet E) (hu : Continuous u)
    (hη : Continuous η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal) : ContinuousAt (exteriorFill E η u) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.continuousAt_iff.mp hu.continuousAt (ε / 2) (by positivity)
  let C := 4 * (Real.sqrt (d : ℝ) + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCd : 1 ≤ C := by
    dsimp [C]
    linarith [Real.sqrt_nonneg (d : ℝ)]
  refine ⟨δ / C, div_pos hδ hC, fun z hz => ?_⟩
  have hz₁ : dist z x < δ := hz.trans_le (div_le_self hδ.le hCd)
  have hxval : exteriorFill E η u x = u x := by rw [exteriorFill, ite_eq_left hx]
  rw [hxval]
  by_cases hzE : z ∈ closure E
  · rw [exteriorFill, ite_eq_left hzE]
    exact (huc hz₁).trans (by linarith)
  · let t := exteriorDepth E z
    have ht : 0 < t := exteriorDepth_pos hne hzE
    have htk : t ≤ Real.sqrt (d : ℝ) * dist z x := by
      rw [dist_eq_norm]
      exact (exteriorDepth_le_of_mem_closure hne z hx).trans
        (vecEuclideanNorm_le_sqrt_natCast_mul_norm _)
    have hsmall : ∀ y ∈ euclideanBall z (3 * t), dist y x < δ := by
      intro y hy
      have hdist : dist y z < 3 * t := by
        rw [dist_eq_norm]
        exact (norm_le_vecEuclideanNorm _).trans_lt
          ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy)
      calc
        dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < 3 * t + dist z x := add_lt_add_left hdist _
        _ ≤ C * dist z x := by
          have hnonneg : 0 ≤ dist z x := dist_nonneg
          have hprod := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hnonneg
          dsimp [C]
          nlinarith only [htk, hprod, hnonneg]
        _ < δ := by simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hz
    have hmass := exteriorMass_lower_bound hne hE ht hη hbounds hone hzero hdens
    have hmasspos : 0 < exteriorMass E η z :=
      (mul_pos (div_pos hθ (by positivity))
        (volume_euclideanBall_toReal_pos _ (show 0 < 3 * t by positivity))).trans_le hmass
    have hint : IntegrableOn u (euclideanBall z (3 * t) ∩ E) :=
      (hu.continuousOn.integrableOn_compact (isCompact_euclideanClosedBall z (by positivity))).mono_set
        (inter_subset_left.trans (euclideanBall_subset_euclideanClosedBall _ _))
    have hosc := abs_exteriorFill_sub_le_of_oscillation hE hzE ht hη hbounds hzero hmasspos
      hint (a := u x) (ε := ε / 2) (fun y hy => by
        rw [← Real.dist_eq]
        exact (huc (hsmall y hy.1)).le)
    rw [Real.dist_eq]
    exact hosc.trans_lt (by linarith)

end IsotropicDrift.Foundations.Extension
