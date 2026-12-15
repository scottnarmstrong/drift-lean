/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.WeakDerivative
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceCutoff
import PDEFoundation.Sobolev.ClassicalGradient
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Euclidean Lipschitz bounds from weak gradients

Mollification preserves the directional bounds and converges uniformly
for the compactly supported continuous cutoffs.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Convolution BigOperators

namespace IsotropicDrift.Proofs.KitMisc

variable {d : ℕ}

private theorem smooth_abs_sub_le {u : Vec d → ℝ} (hu : Differentiable ℝ u)
    {M : ℝ} (hM : ∀ x v, |fderiv ℝ u x v| ≤ M * vecEuclideanNorm v)
    (x y : Vec d) : |u x - u y| ≤ M * vecEuclideanNorm (x - y) := by
  let v := x - y
  let g := fun t : ℝ => u (y + t • v)
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ u (y + t • v) v) t := by
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    exact (hu _).hasFDerivAt.comp_hasDerivAt t hline
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hM (y + t • v) v)
  simpa only [g, zero_smul, add_zero, one_smul, v, add_sub_cancel, add_comm y, sub_add_cancel, zero_add,
    Real.norm_eq_abs] using h

private theorem abs_fderiv_wholeSpaceMollify_le {u : Vec d → ℝ} {D : Vec d → Vec d}
    (hu : Continuous u) (hD : ∀ i, LocallyIntegrable (fun x => D x i) volume)
    (hw : HasWeakGradientOn univ u D) {M : ℝ}
    (hM : ∀ᵐ x ∂volume, vecEuclideanNorm (D x) ≤ M) {a : ℝ} (ha : 0 < a)
    (x v : Vec d) : |fderiv ℝ (wholeSpaceMollify a u) x v| ≤ M * vecEuclideanNorm v := by
  let K := scaledConvexApproxKernel (unitConvexApproxKernel (d := d)) a
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hKc := hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha
  have hKs := contDiff_scaledConvexApproxKernel hρ a
  have hKi := integrable_scaledConvexApproxKernel hρ ha
  have hKn := scaledConvexApproxKernel_nonneg hρ ha
  have hK1 := integral_scaledConvexApproxKernel hρ ha
  have hmp := (volume : Measure (Vec d)).measurePreserving_sub_left x
  have hcoord (i : Fin d) : fderiv ℝ (wholeSpaceMollify a u) x (basisVec i) =
      ∫ t, K t * D (x - t) i := by
    have h := congrFun (euclideanCoordDeriv_convolution_eq_of_hasWeakPartialDerivOn
      hKc hKs (hu.locallyIntegrable (μ := volume)) (hw i)) x
    simpa only [wholeSpaceMollify, K, euclideanCoordDeriv, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hint (i : Fin d) : Integrable (fun t => K t * (D (x - t) i * v i)) volume := by
    have h := hKc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hKs.continuous (hD i) x
    simpa only [mul_assoc] using (show Integrable (fun t => K t * D (x - t) i) volume from h).mul_const (v i)
  have hdir : fderiv ℝ (wholeSpaceMollify a u) x v = ∫ t, K t * vecDot (D (x - t)) v := by
    rw [fderiv_apply_eq_vecDot_classicalGradient]
    simp only [vecDot, classicalGradient_apply, hcoord, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun t => (mul_assoc (K t) (D (x - t) i) (v i))
  rw [hdir]
  have hbound : ∀ᵐ t ∂volume, ‖K t * vecDot (D (x - t)) v‖ ≤
      K t * (M * vecEuclideanNorm v) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hM] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKn t)]
    exact mul_le_mul_of_nonneg_left ((abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ht (vecEuclideanNorm_nonneg _))) (hKn t)
  have h := norm_integral_le_of_norm_le (hKi.mul_const (M * vecEuclideanNorm v)) hbound
  rwa [Real.norm_eq_abs, integral_mul_const, hK1, one_mul] at h

/-- An almost-everywhere bound for a weak gradient controls increments of
a continuous compactly supported representative in Euclidean distance. -/
theorem abs_sub_le_of_weakGradient {u : Vec d → ℝ} {D : Vec d → Vec d}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hD : ∀ i, LocallyIntegrable (fun x => D x i) volume) (hw : HasWeakGradientOn univ u D)
    {M : ℝ} (hM : ∀ᵐ x ∂volume, vecEuclideanNorm (D x) ≤ M)
    (x y : Vec d) : |u x - u y| ≤ M * vecEuclideanNorm (x - y) := by
  by_contra! h
  let δ := (|u x - u y| - M * vecEuclideanNorm (x - y)) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨a, ha, happ⟩ := exists_forall_dist_wholeSpaceMollify_le hu hs hδ
  let w := wholeSpaceMollify a u
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) w :=
    (contDiff_memLp_convolution_scaledConvexApproxKernel (p := 2) hρ ha (by norm_num) (by norm_num)
      (hu.memLp_of_hasCompactSupport hs)).1
  have hwxy := smooth_abs_sub_le (hsmooth.differentiable (by simp))
    (abs_fderiv_wholeSpaceMollify_le hu hD hw hM ha) x y
  have hdist : dist (u x) (u y) ≤ δ + M * vecEuclideanNorm (x - y) + δ := by
    calc
      _ ≤ dist (u x) (w x) + dist (w x) (u y) := dist_triangle _ _ _
      _ ≤ dist (u x) (w x) + (dist (w x) (w y) + dist (w y) (u y)) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ ≤ δ + (M * vecEuclideanNorm (x - y) + δ) := by
        apply add_le_add
        · rw [dist_comm]; exact happ a ha le_rfl x
        · exact add_le_add (by simpa only [Real.dist_eq] using hwxy) (happ a ha le_rfl y)
      _ = _ := by ring
  rw [Real.dist_eq] at hdist
  dsimp only [δ] at hdist
  linarith only [h, hdist]

end IsotropicDrift.Proofs.KitMisc
