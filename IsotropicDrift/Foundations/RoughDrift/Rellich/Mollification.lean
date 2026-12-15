/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Rellich.Translation
public import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceMollify
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mollification estimates for Rellich compactness

The smooth approximations used in the compactness argument.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal ENat NNReal Convolution

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

variable {d : ℕ}

private noncomputable abbrev kernel (d : ℕ) (a : ℝ) :=
  scaledConvexApproxKernel (unitConvexApproxKernel (d := d)) a

private theorem mollify_apply {a : ℝ} (f : Vec d → ℝ) (x : Vec d) :
    wholeSpaceMollify a f x = ∫ t, kernel d a t * f (x - t) := by
  simp only [wholeSpaceMollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- Mollification at scale `a` changes a smooth compactly supported test in
`L²` by at most `a` times the `L²` norm of its derivative. -/
theorem lpNorm_mollify_sub_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    lpNorm (wholeSpaceMollify a f - f) 2 volume ≤
      a * lpNorm (fderiv ℝ f) 2 volume := by
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  let K := kernel d a
  have hKn := scaledConvexApproxKernel_nonneg hρ ha
  have hKc := continuous_scaledConvexApproxKernel hρ.continuous a
  have hKi := integrable_scaledConvexApproxKernel hρ ha
  have hK1 := integral_scaledConvexApproxKernel hρ ha
  have hfLp := hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  obtain ⟨hs, hgLp, -⟩ := contDiff_memLp_convolution_scaledConvexApproxKernel hρ ha
    (by norm_num) (by simp) hfLp
  let g := wholeSpaceMollify a f - f
  let F := fun t x => K t * (f (x - t) - f x)
  let B := a * lpNorm (fderiv ℝ f) 2 (volume : Measure (Vec d))
  have hg : MemLp g 2 volume := hgLp.sub hfLp
  have hgC : Continuous g := hs.continuous.sub hf.continuous
  have hgK : HasCompactSupport g := ((hasCompactSupport_scaledConvexApproxKernel
    hρ.compactSupport ha).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc).sub hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  have hFprod : Integrable (fun z : Vec d × Vec d => g z.2 * F z.1 z.2)
      (volume.prod volume) := by
    have hC : Continuous (fun z : Vec d × Vec d => g z.2 * F z.1 z.2) :=
      (hgC.comp continuous_snd).mul ((hKc.comp continuous_fst).mul
        ((hf.continuous.comp (continuous_snd.sub continuous_fst)).sub
          (hf.continuous.comp continuous_snd)))
    have hmajor := hKi.norm.mul_prod
      ((hgC.integrable_of_hasCompactSupport (μ := volume) hgK).norm.mul_const (2 * M))
    refine hmajor.mono' hC.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖g z.2 * (K z.1 * (f (z.2 - z.1) - f z.2))‖ ≤
      ‖K z.1‖ * (‖g z.2‖ * (2 * M))
    simp only [norm_mul]
    rw [← mul_left_comm]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hM (z.2 - z.1), hM z.2])
  have hFg (x : Vec d) : g x = ∫ t, F t x := by
    have hfirst : Integrable (fun t => K t * f (x - t)) volume := by
      refine (hKi.norm.mul_const M).mono' (hKc.mul
        (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
      exact ae_of_all _ fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    change wholeSpaceMollify a f x - f x = ∫ t, K t * (f (x - t) - f x)
    simp_rw [mul_sub]
    rw [integral_sub hfirst (hKi.mul_const _), mollify_apply, integral_mul_const, hK1, one_mul]
  have hF (t : Vec d) : MemLp (F t) 2 volume := by
    simp only [F, sub_eq_add_neg]
    exact
      (((hfLp.comp_measurePreserving (measurePreserving_add_right volume (-t))).sub
        hfLp).const_smul (K t) :
          MemLp (K t • ((fun x => f (x + -t)) - f)) 2 volume)
  have hbound (t : Vec d) : lpNorm (F t) 2 volume ≤ K t * B := by
    change lpNorm (K t • (fun x => f (x - t) - f x)) 2 volume ≤ K t * B
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (hKn t)]
    by_cases ht : a < ‖t‖
    · have ht0 := scaledUnitKernel_eq_zero_of_lt_norm ha ht
      change scaledConvexApproxKernel unitConvexApproxKernel a t * _ ≤ _
      rw [ht0]
      simp [K, ht0]
    · refine mul_le_mul_of_nonneg_left ?_ (hKn t)
      calc
        lpNorm (fun x => f (x - t) - f x) 2 volume ≤
            ‖t‖ * lpNorm (fderiv ℝ f) 2 volume := by
          simpa only [sub_eq_add_neg, norm_neg] using lpNorm_translate_sub_le hf hc (-t)
        _ ≤ B := mul_le_mul_of_nonneg_right (not_lt.mp ht) lpNorm_nonneg
  exact (lpNorm_integral_le hg hF hFprod hFg (hKi.mul_const B) hbound).trans_eq
    (by rw [integral_mul_const, hK1, one_mul])

/-- Fixed-scale mollification has uniform pointwise and Lipschitz bounds on
families bounded in `L¹`. -/
theorem exists_mollify_bounds (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Vec d → ℝ}, Integrable f volume →
      (∀ x, ‖wholeSpaceMollify a f x‖ ≤ C * ∫ t, ‖f t‖) ∧
      (∀ x y, dist (wholeSpaceMollify a f x) (wholeSpaceMollify a f y) ≤
        (C * ∫ t, ‖f t‖) * dist x y) := by
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  let K := kernel d a
  have hKc : HasCompactSupport K :=
    hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_scaledConvexApproxKernel hρ a
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuous hKs.continuous
  obtain ⟨L, hL⟩ := (hKc.fderiv ℝ).exists_bound_of_continuous
    (hKs.continuous_fderiv (by simp))
  let C : ℝ≥0 := Real.toNNReal (max M L)
  have hMC : M ≤ C := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hLC : L ≤ C := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hLip : LipschitzWith C K := lipschitzWith_of_nnnorm_fderiv_le
    (hKs.differentiable (by simp)) fun x => by exact_mod_cast (hL x).trans hLC
  refine ⟨C, C.coe_nonneg, fun {f} hf => ?_⟩
  have hform (x : Vec d) : wholeSpaceMollify a f x = ∫ t, K (x - t) * f t := by
    rw [wholeSpaceMollify, convolution_lsmul_swap]
    rfl
  have hi (x : Vec d) : Integrable (fun t => K (x - t) * f t) volume :=
    hf.bdd_mul (hKs.continuous.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun t => (hM (x - t)).trans hMC)
  constructor
  · intro x
    rw [hform, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _).trans hMC) (norm_nonneg _)
  · intro x y
    rw [dist_eq_norm, hform x, hform y, ← integral_sub (hi x) (hi y)]
    calc
      ‖∫ t, K (x - t) * f t - K (y - t) * f t‖ ≤ ∫ t, ((C : ℝ) * dist x y) * ‖f t‖ := by
        refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun t => ?_)
        rw [← sub_mul, norm_mul, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right
          ((hLip.dist_le_mul (x - t) (y - t)).trans_eq (by rw [dist_sub_right]))
          (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; ring

end IsotropicDrift.Foundations.RoughDrift.Rellich
