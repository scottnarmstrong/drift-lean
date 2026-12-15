/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Affine
public import Ch1Statements.PoincareAdjustMean

/-! # Poincaré with the mean on a positive-density subset

This is the sharp EllipticRegularityLean estimate at general centre and radius for data in
H¹ of the full ball. The estimate bounds the oscillation on the entire ball,
hence also on the subset where the mean is taken.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private noncomputable def densityFactor (d : ℕ) (θ : ℝ) : ℝ :=
  if d = 2 then Real.sqrt (1 + |Real.log θ|) else θ ^ (((2 : ℝ) - d) / (2 * d))

/-- On a ball of radius `R`, the subtracted mean may be taken on any
measurable subset of relative volume at least `θ`. The exact dimensional
dependence on density is retained and the length factor is `R`. -/
theorem exists_poincare_ball_subset_mean (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R θ : ℝ), 0 < R → 0 < θ → θ < 1 →
      ∀ (u : H1Function (euclideanBall c R)) (E : Set (Vec d)),
        MeasurableSet E → E ⊆ euclideanBall c R →
        ENNReal.ofReal θ * volume (euclideanBall c R) ≤ volume E →
        eLpNorm (fun x => u.toFun x - integralAverage E u.toFun) 2
          (volumeOn (euclideanBall c R)) ≤
          ENNReal.ofReal (C * (if d = 2 then Real.sqrt (1 + |Real.log θ|)
            else θ ^ (((2 : ℝ) - d) / (2 * d))) * R) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2
              (volumeOn (euclideanBall c R)) := by
  obtain ⟨C, hC, hunit⟩ := exists_poincare_adjustmean_constant d hd
  refine ⟨C, hC, ?_⟩
  intro c R θ hR hθ hθ₁ u E hE hEB hvol
  let B := euclideanBall c R
  let q := R⁻¹
  let b := -(q • c)
  have hq : 0 < q := inv_pos.mpr hR
  have hB : affineDomain b q B = euclideanBall (0 : Vec d) 1 := by
    dsimp only [B, b, q]
    rw [← translateSet_smul_unitBall c hR]
    exact affineDomain_inverse _ c hR
  let v := castH1 hB (affineH1 u b hq)
  let E₀ := affineDomain b q E
  have hE₀ : MeasurableSet E₀ := by
    have he : E₀ = (fun x : Vec d => q⁻¹ • (x - b)) ⁻¹' E :=
      Set.ext fun _ => mem_affineDomain_iff hq.ne'
    rw [he]
    have hm : Continuous (fun x : Vec d => q⁻¹ • (x - b)) := by fun_prop
    exact hE.preimage hm.measurable
  have hE₀B : E₀ ⊆ euclideanBall (0 : Vec d) 1 := by
    rw [← hB]
    exact fun _ hx => (mem_affineDomain_iff hq.ne').mpr
      (hEB ((mem_affineDomain_iff hq.ne').mp hx))
  have hvol₀ : ENNReal.ofReal θ * volume (euclideanBall (0 : Vec d) 1) ≤ volume E₀ := by
    rw [← hB, volume_affineDomain b hq B, volume_affineDomain b hq E, mul_left_comm]
    gcongr
  have hp := (hunit θ hθ hθ₁ v E₀ hE₀ hE₀B hvol₀).1
  have hval : v.toFun = fun x => q * u.toFun (q⁻¹ • (x - b)) := by
    funext x
    simp only [v, castH1_toFun, affineH1_toFun]
  have havg : integralAverage E₀ v.toFun = q * integralAverage E u.toFun := by
    rw [hval]
    exact integralAverage_comp_affineInv b hq E (fun x => q * u.toFun x) |>.trans (by
      rw [integralAverage, integralAverage, integral_const_mul, mul_left_comm])
  have hsub : (fun x => v.toFun x - integralAverage E₀ v.toFun) =
      q • (fun x => u.toFun (q⁻¹ • (x - b)) - integralAverage E u.toFun) := by
    funext x
    rw [havg, hval, Pi.smul_apply, smul_eq_mul, mul_sub]
  let J := ENNReal.ofReal (q ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hJ₀ : J ≠ 0 := by
    dsimp [J]
    exact (ENNReal.rpow_pos (by positivity) ENNReal.ofReal_ne_top).ne'
  have hJt : J ≠ ∞ := by
    dsimp [J]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun x => u.toFun x - integralAverage E u.toFun)
      (volumeOn B) := u.memL2.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hgmeas : AEStronglyMeasurable (fun x => vecEuclideanNorm (u.grad x)) (volumeOn B) :=
    (PDE.measurable_vecEuclideanNorm.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => (u.gradMemL2 i).aestronglyMeasurable.aemeasurable)
        ).aestronglyMeasurable
  have hL := eLpNormOn_comp_affineInv b hq 2 hmeas
  have hG := eLpNormOn_comp_affineInv b hq 2 hgmeas
  change eLpNorm _ 2 _ = J * eLpNorm _ 2 _ at hL hG
  simp only [hsub, eLpNorm_const_smul, v, castH1_grad, affineH1_grad] at hp
  rw [← hB, hL, hG] at hp
  have hcancel : ‖q‖ₑ * eLpNorm (fun x => u.toFun x - integralAverage E u.toFun) 2
      (volumeOn B) ≤ ENNReal.ofReal (C * densityFactor d θ) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn B) := by
    apply (ENNReal.mul_le_mul_iff_right hJ₀ hJt).mp
    unfold densityFactor
    exact (mul_left_comm _ _ _).symm.le.trans (hp.trans_eq (mul_left_comm _ _ _))
  have hqen : ‖q‖ₑ = ENNReal.ofReal q := by
    rw [← ofReal_norm, Real.norm_of_nonneg hq.le]
  have hh : ENNReal.ofReal R * ‖q‖ₑ = 1 := by
    rw [hqen, ← ENNReal.ofReal_mul hR.le, show R * q = 1 by
      exact mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one]
  have hs :
      ENNReal.ofReal R * (‖q‖ₑ * eLpNorm (fun x => u.toFun x - integralAverage E u.toFun)
        2 (volumeOn B)) ≤
      ENNReal.ofReal R * (ENNReal.ofReal (C * densityFactor d θ) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn B)) := by
    gcongr
  rw [← mul_assoc, hh, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul hR.le,
    mul_comm R] at hs
  exact hs

/-- Restrict the oscillation norm to the exterior portion of the ball
and take the mean on that portion. The gradient is that of the full-ball
Sobolev representative. -/
theorem exists_poincare_ball_inter_mean (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R θ : ℝ), 0 < R → 0 < θ → θ < 1 →
      ∀ (u : H1Function (euclideanBall c R)) (E : Set (Vec d)),
        MeasurableSet E →
        ENNReal.ofReal θ * volume (euclideanBall c R) ≤ volume (euclideanBall c R ∩ E) →
        eLpNorm (fun x => u.toFun x - integralAverage (euclideanBall c R ∩ E) u.toFun) 2
          (volumeOn (euclideanBall c R ∩ E)) ≤
          ENNReal.ofReal (C * (if d = 2 then Real.sqrt (1 + |Real.log θ|)
            else θ ^ (((2 : ℝ) - d) / (2 * d))) * R) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2
              (volumeOn (euclideanBall c R)) := by
  obtain ⟨C, hC, h⟩ := exists_poincare_ball_subset_mean hd
  refine ⟨C, hC, ?_⟩
  intro c R θ hR hθ hθ₁ u E hE hvol
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl)).trans
    (h c R θ hR hθ hθ₁ u _ ((isOpen_euclideanBall c R).measurableSet.inter hE)
      Set.inter_subset_left hvol)

end IsotropicDrift.Foundations.Scaling
