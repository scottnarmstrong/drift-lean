/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The energy of the local Dirichlet correction

Testing with the correction itself gives the part of the local energy
estimate involving the source. Qualitative coercivity is used for the
weighted Cauchy–Schwarz inequality. The numerical energy bound only uses
the lower bound on the set where the gradient is sampled.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction Truncation

variable {d : ℕ}

/-- Testing the zero-boundary correction with itself gives the first
inequality of Section 8, before taking the maximal function.
The factor is exactly two because `σ ≥ ½ Id` on `Z`. -/
theorem dirichlet_correction_mean_sq_le (U Z : Set (Vec d)) (hZ : MeasurableSet Z)
    (a : Vec d → Mat d) (F : Vec d → Vec d) {K : Set (Vec d)} {cEff : ℝ}
    (ha : IsNearIdentityOff cEff U K a) (hF : VecMemLp 2 U F)
    (hz : ∀ᵐ x ∂volume.restrict U, x ∈ Z → ∀ v,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (w : H10Function U)
    (hsol : ∀ φ : H10Function U, ∫ x in U,
      vecDot (matVecMul (a x) (w.grad x) + F x) (φ.grad x) = 0) :
    integralAverage U (fun x => vecNormSq (vecIndicator Z w.grad x)) ≤
      2 * integralAverage U (fun x => sourceSize a F x ^ 2) := by
  obtain ⟨ha, ⟨B, hB⟩, ⟨c, hc, hell⟩, _⟩ := ha
  let μ := volume.restrict U
  let W := fun x => formMagnitude (symmPart (a x)) (w.grad x)
  let H := sourceSize a F
  let J := fun x => -(vecDot (F x) (w.grad x))
  let Q := fun x => vecDot (matVecMul (a x) (w.grad x)) (w.grad x)
  have hg : MemVectorL2On U w.grad := w.toH1Function.gradMemL2
  have hFg : MemVectorL2On U F := hF
  have hgmeas : AEStronglyMeasurable w.grad μ :=
    (aemeasurable_pi_iff.2 fun i => (hg i).aemeasurable).aestronglyMeasurable
  have hFmeas : AEStronglyMeasurable F μ :=
    (aemeasurable_pi_iff.2 fun i => (hFg i).aemeasurable).aestronglyMeasurable
  have hameas : AEMeasurable a μ := by
    change AEMeasurable (fun x (i j : Fin d) => a x i j) μ
    exact aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ha).aemeasurable
  have hW : MemLp W 2 μ :=
    memLp_formMagnitude (le_max_right B 0) hameas hgmeas hg.memLp_vecEuclideanNorm
      (hB.mono fun x hx => (hx _).trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
        (vecEuclideanNorm_nonneg _)))
  have hH : MemLp H 2 μ :=
    memLp_fluxMagnitude hc hameas hFmeas hFg.memLp_vecEuclideanNorm hell
  have hJ : Integrable J μ := (integrableOn_vecDot_of_memVectorL2On hFg hg).neg
  have hQ : (fun x => W x ^ 2) =ᵐ[μ] Q := by
    filter_upwards [hell] with x hx
    change formMagnitude (symmPart (a x)) (w.grad x) ^ 2 = _
    rw [formMagnitude, Real.sq_sqrt ((mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx _)),
      vecDot_matVecMul_symmPart, vecDot_comm]
  have hQi := hW.integrable_sq.congr hQ
  have hbalance : ∫ x, W x ^ 2 ∂μ = ∫ x, J x ∂μ := by
    calc
      _ = ∫ x, Q x ∂μ := integral_congr_ae hQ
      _ = _ := by
        have ht := hsol w
        have hsplit (x : Vec d) :
            vecDot (matVecMul (a x) (w.grad x) + F x) (w.grad x) =
              Q x + vecDot (F x) (w.grad x) := by
          simp only [Q, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        simp only [hsplit] at ht
        rw [integral_add hQi (integrableOn_vecDot_of_memVectorL2On hFg hg)] at ht
        rw [integral_neg]
        exact eq_neg_of_add_eq_zero_left ht
  have young (h v : ℝ) : 2 * (h * v) ≤ h ^ 2 + v ^ 2 := by
    nlinarith only [sq_nonneg (h - v)]
  have hYoung : ∀ᵐ x ∂μ, 2 * J x ≤ H x ^ 2 + W x ^ 2 := by
    filter_upwards [hell] with x hx
    have hpair : J x ≤ H x * W x :=
      (neg_le_abs _).trans (abs_vecDot_le_formMagnitude (symmPart_posDef hc hx) _ _)
    exact (mul_le_mul_of_nonneg_left hpair (by norm_num)).trans (young (H x) (W x))
  have henergy : ∫ x, W x ^ 2 ∂μ ≤ ∫ x, H x ^ 2 ∂μ := by
    have hy := integral_mono_ae (hJ.const_mul 2) (hH.integrable_sq.add hW.integrable_sq) hYoung
    simp only [Pi.add_apply] at hy
    rw [integral_const_mul, integral_add hH.integrable_sq hW.integrable_sq, ← hbalance] at hy
    linarith only [hy]
  have hf : Integrable (fun x => vecNormSq (vecIndicator Z w.grad x)) μ := by
    apply (hg.memLp_vecEuclideanNorm.integrable_sq.indicator hZ).congr
    apply Filter.Eventually.of_forall
    intro x
    classical
    by_cases hx : x ∈ Z
    · simp only [indicator_of_mem hx, vecIndicator, ite_eq_left hx, vecEuclideanNorm_sq]
    · simp only [indicator_of_notMem hx, vecIndicator, ite_eq_right hx]
      simp [vecNormSq_eq_sum_sq]
  have hfW : ∀ᵐ x ∂μ, vecNormSq (vecIndicator Z w.grad x) ≤ 2 * W x ^ 2 := by
    filter_upwards [hz, hQ] with x hzx hQx
    classical
    by_cases hx : x ∈ Z
    · rw [vecIndicator, ite_eq_left hx, hQx]
      dsimp only [Q]
      rw [vecDot_comm, ← vecDot_matVecMul_symmPart]
      linarith only [hzx hx (w.grad x)]
    · rw [vecIndicator, ite_eq_right hx]
      convert mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (W x)) using 1
      simp [vecNormSq_eq_sum_sq]
  have hfin : ∫ x, vecNormSq (vecIndicator Z w.grad x) ∂μ ≤ 2 * ∫ x, H x ^ 2 ∂μ := by
    calc
      _ ≤ ∫ x, 2 * W x ^ 2 ∂μ := integral_mono_ae hf (hW.integrable_sq.const_mul 2) hfW
      _ = 2 * ∫ x, W x ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by norm_num)
  rw [integralAverage, integralAverage]
  calc
    _ ≤ (volume U).toReal⁻¹ * (2 * ∫ x, H x ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end IsotropicDrift.Foundations.GradientCore

end
