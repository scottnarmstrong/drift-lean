/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.HarmonicProjection
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.NeumannForms.HarmonicGradient
import IsotropicDrift.Foundations.PoincareForms.Wirtinger
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Measure.LpPower

/-! # Harmonic projection estimates

The distance from the fill to its harmonic projection comes from testing
against Laplacians. The gradient estimate uses Poincaré on the fill
after subtracting its mean, as in Section 8.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.NeumannForms Foundations.PoincareForms

variable {d : ℕ}

private theorem projection_eLpNorm_error {x : Vec d} {r : ℝ} (f : L2Ball x r)
    {g : Vec d → ℝ} (hg : harmonicProjection x r f =ᵐ[volumeOn (euclideanBall x r)] g)
    {H : Vec d → ℝ} (hH : f =ᵐ[volumeOn (euclideanBall x r)] H)
    {ε : ℝ}
    (htest : ∀ φ : testSpace x r, ‖lapLp x r φ‖ ≤ 1 →
      ∫ y in euclideanBall x r, H y * lap φ.1 y ≤ ε) :
    eLpNorm (fun y => H y - g y) 2 (volumeOn (euclideanBall x r)) ≤ ENNReal.ofReal ε := by
  have hn := (isLUB_norm_sub_harmonicProjection x r f).2 (show ε ∈ upperBounds _ from by
    rintro _ ⟨φ, hφ, rfl⟩
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (htest φ hφ)
    exact hH.mono fun y hy => congrArg (· * lap φ.1 y) hy)
  have he : (f - harmonicProjection x r f : L2Ball x r) =ᵐ[volumeOn (euclideanBall x r)]
      (fun y => H y - g y) := by
    filter_upwards [Lp.coeFn_sub f (harmonicProjection x r f), hg, hH] with y hy hy' hy''
    rw [hy, Pi.sub_apply, hy', hy'']
  have hnorm := Lp.norm_def (f - harmonicProjection x r f)
  rw [eLpNorm_congr_ae he] at hnorm
  have hf := (Lp.memLp (f - harmonicProjection x r f)).ae_eq he
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  rw [← hnorm]
  exact ENNReal.ofReal_le_ofReal hn

private theorem projection_input_mean_bound (x : Vec d) {r : ℝ} (hr : 0 < r)
    (H : H1Function (euclideanBall x r)) :
    let Q := euclideanBall x r
    Real.sqrt (integralAverage Q (fun y => (H y - integralAverage Q H.toFun) ^ 2)) ≤
      ((2 : ℝ) ^ d * (2 * r)) *
        ((eLpNorm (fun y => vecEuclideanNorm (H.grad y)) 2 (volumeOn Q)).toReal /
          Real.sqrt (volume Q).toReal) := by
  dsimp only
  let Q := euclideanBall x r
  let c := integralAverage Q H.toFun
  have : IsFiniteMeasure (volumeOn Q) :=
    (isOpenBoundedConvexDomain_euclideanBall x hr).isBoundedDomain.isFiniteMeasure_volumeOn
  have hgrad : MemLp (fun y => vecEuclideanNorm (H.grad y)) 2 (volumeOn Q) := by
    simpa only [toHilbertVecField, HilbertVec.norm_eq_vecEuclideanNorm,
      HilbertVec.toVec_toHilbertVec] using
      (gradMemLpOn_iff_memLp_toHilbertVecField.mp H.gradMemL2).norm
  have hmean : MemLp (fun y => H y - c) 2 (volumeOn Q) := H.memL2.sub (memLp_const c)
  have hp := poincareWirtinger_ball (p := 2) (by norm_num) x hr
  rw [ENNReal.ofReal_ofNat] at hp
  have hb := hp H.toW1pFunction
  simp only [H1Function.toW1pFunction_toFun, H1Function.toW1pFunction_grad] at hb
  have hpos : 0 < (volume Q).toReal := volume_euclideanBall_toReal_pos x hr
  have hconst : 0 ≤ (2 : ℝ) ^ d * (2 * r) := by positivity
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgrad.eLpNorm_ne_top) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst] at h
  change Real.sqrt (integralAverage Q (fun y => (H y - c) ^ 2)) ≤ _
  rw [integralAverage, ← toReal_eLpNorm_two_sq_eq_integral_sq hmean,
    Real.sqrt_mul (inv_nonneg.mpr hpos.le), Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_inv]
  calc
    _ ≤ (Real.sqrt (volume Q).toReal)⁻¹ *
        (((2 : ℝ) ^ d * (2 * r)) * (eLpNorm
          (fun y => vecEuclideanNorm (H.grad y)) 2 (volumeOn Q)).toReal) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- The harmonic projection of the fill, with its interior gradient and
the L² error controlled by the Laplacian tests. -/
theorem exists_harmonic_projection_estimates (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s →
      ∀ (H : H1Function (euclideanBall x (155 / 100 * s))) {ε : ℝ},
      (∀ φ : testSpace x (155 / 100 * s), ‖lapLp x (155 / 100 * s) φ‖ ≤ 1 →
        ∫ y in euclideanBall x (155 / 100 * s), H y * lap φ.1 y ≤ ε) →
      ∃ g : Vec d → ℝ,
        let Q := euclideanBall x (155 / 100 * s)
        ContDiffOn ℝ (⊤ : ℕ∞) g Q ∧
        (∀ y ∈ Q, euclideanCoordLaplacian g y = 0) ∧
        eLpNorm (fun y => H y - g y) 2 (volumeOn Q) ≤ ENNReal.ofReal ε ∧
        ∀ y ∈ euclideanBall x (151 / 100 * s),
          vecEuclideanNorm (fun i => euclideanCoordDeriv i g y) ≤ C *
            ((eLpNorm (fun z => vecEuclideanNorm (H.grad z)) 2 (volumeOn Q)).toReal /
              Real.sqrt (volume Q).toReal) := by
  obtain ⟨C, hC, hprojection⟩ := exists_harmonicProjection_gradient_bound hd
  refine ⟨C * ((2 : ℝ) ^ d * 3.10), by positivity, ?_⟩
  intro x s hs H ε htest
  let Q := euclideanBall x (155 / 100 * s)
  let f : L2Ball x (155 / 100 * s) := H.memL2.toLp H.toFun
  let c := integralAverage Q H.toFun
  have hR : 0 < 155 / 100 * s := by positivity
  have hF : f =ᵐ[volumeOn Q] H.toFun := MemLp.coeFn_toLp H.memL2
  obtain ⟨g, hg, hharm, hproj, hbound⟩ := hprojection x hs f c
  refine ⟨g, hg, hharm, projection_eLpNorm_error f hproj hF htest, ?_⟩
  have heq : integralAverage Q (fun z => (f z - c) ^ 2) =
      integralAverage Q (fun z => (H z - c) ^ 2) := by
    unfold integralAverage
    congr 1
    exact integral_congr_ae (hF.mono fun z hz => congrArg (fun t : ℝ => (t - c) ^ 2) hz)
  intro y hy
  refine (hbound y hy).trans ?_
  rw [heq]
  calc
    _ ≤ C / s * (((2 : ℝ) ^ d * (2 * (155 / 100 * s))) *
        ((eLpNorm (fun z => vecEuclideanNorm (H.grad z)) 2 (volumeOn Q)).toReal /
          Real.sqrt (volume Q).toReal)) :=
      mul_le_mul_of_nonneg_left (projection_input_mean_bound x hR H) (by positivity)
    _ = _ := by
      rw [← mul_assoc, show C / s * ((2 : ℝ) ^ d * (2 * (155 / 100 * s))) =
        C * (2 ^ d * 3.10) by field_simp; ring]

end IsotropicDrift.Construction

end
