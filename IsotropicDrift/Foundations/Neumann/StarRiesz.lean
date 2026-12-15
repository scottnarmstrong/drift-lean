/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ConvexRieszSmooth

/-!
# Core-centered Riesz representation estimate

The cap construction in Section 7 of an earlier version only needs segments
between a cap and its core. The bounds below adapt the imported
`PDE.ofReal_abs_sub_integralAverage_le_lintegral_riesz` to those segments.
-/

@[expose] public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem segmentBlend_one_sub_eq (x y : Vec d) (s : ℝ) :
    segmentBlend x (1 - s) y = x + s • (y - x) := by
  ext i
  simp [segmentBlend, AffineMap.lineMap_apply_module]
  ring

private theorem ofReal_abs_sub_le_lintegral_segment {V : Set (Vec d)}
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x y : Vec d} (hsegV : ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t y ∈ V) :
    ENNReal.ofReal |u x - u y| ≤
      ∫⁻ s in Ioc (0 : ℝ) 1,
        V.indicator (fun z => ENNReal.ofReal (vecEuclideanNorm (classicalGradient u z)))
            (x + s • (y - x)) * ENNReal.ofReal (vecEuclideanNorm (x - y)) := by
  have hgrad : Continuous fun z => vecEuclideanNorm (classicalGradient u z) :=
    continuous_vecEuclideanNorm.comp
      (PDE.ContDiff.continuous_classicalGradient (hu.of_le (by norm_num) : ContDiff ℝ 1 u))
  have hseg : Continuous fun s : ℝ => x + s • (y - x) := by fun_prop
  have hF : Continuous fun s : ℝ =>
      vecEuclideanNorm (classicalGradient u (x + s • (y - x))) * vecEuclideanNorm (x - y) :=
    (hgrad.comp hseg).mul continuous_const
  have h1 := abs_sub_le_integral_euclideanGradient_mul_distance hu x y
  have h2 : ∫ t in (0 : ℝ)..1, vecEuclideanNorm (classicalGradient u (segmentBlend x t y)) *
        vecEuclideanNorm (x - y) =
      ∫ s in (0 : ℝ)..1, vecEuclideanNorm (classicalGradient u (x + s • (y - x))) *
        vecEuclideanNorm (x - y) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => vecEuclideanNorm (classicalGradient u (segmentBlend x t y)) *
        vecEuclideanNorm (x - y)) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at this
    rw [← this]
    simp only [segmentBlend_one_sub_eq]
  rw [h2, intervalIntegral.integral_of_le zero_le_one] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal
    (hF.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun s => mul_nonneg (vecEuclideanNorm_nonneg _)
      (vecEuclideanNorm_nonneg _))]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  have hmem : x + s • (y - x) ∈ V := by
    rw [← segmentBlend_one_sub_eq]
    exact hsegV _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [indicator_of_mem hmem, ENNReal.ofReal_mul (vecEuclideanNorm_nonneg _)]

/-- A smooth function oscillates from its core mean by at most a Riesz potential
of its gradient on the piece, when all segments from the evaluation point to the core stay inside. -/
theorem ofReal_abs_sub_coreAverage_le_lintegral_riesz (hd : 0 < d) {V S : Set (Vec d)}
    {D : ℝ} (hDpos : 0 < D) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVD : HasEuclideanDiameterLE V D)
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hS : MeasurableSet S) (hSV : S ⊆ V)
    (hSpos : 0 < volume S) {x : Vec d} (hx : x ∈ V)
    (hsegV : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t y ∈ V) :
    ENNReal.ofReal |u x - integralAverage S u| ≤
      ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
        ∫⁻ y in V, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) *
          ENNReal.ofReal (vecEuclideanNorm (classicalGradient u y)) := by
  have hSfin : volume S < ∞ := (hVb.subset hSV).measure_lt_top
  have hSreal : 0 < (volume S).toReal := ENNReal.toReal_pos hSpos.ne' hSfin.ne
  have hSD : ∀ y ∈ S, vecEuclideanNorm (x - y) ≤ D := fun y hy => hVD hx (hSV hy)
  have hcompact : IsCompact (closure V) := hVb.isCompact_closure
  have hucont : Continuous u := hu.continuous
  have huS : IntegrableOn u S volume :=
    (hucont.continuousOn.integrableOn_compact hcompact).mono_set
      (hSV.trans subset_closure)
  have hint : IntegrableOn (fun y => u x - u y) S volume :=
    (integrableOn_const (C := u x) hSfin.ne).sub huS
  -- the real estimate
  have hreal : (volume S).toReal * |u x - integralAverage S u| ≤
      ∫ y in S, |u x - u y| := by
    have : (volume S).toReal * (u x - integralAverage S u) = ∫ y in S, (u x - u y) := by
      rw [integral_sub (integrableOn_const (C := u x) hSfin.ne) huS, setIntegral_const, integralAverage,
        smul_eq_mul, Measure.real, mul_sub, ← mul_assoc, mul_inv_cancel₀ hSreal.ne', one_mul]
    calc _ = |(volume S).toReal * (u x - integralAverage S u)| := by
          rw [abs_mul, abs_of_pos hSreal]
      _ = ‖∫ y in S, (u x - u y)‖ := by rw [this, Real.norm_eq_abs]
      _ ≤ _ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict S) (fun y => u x - u y)
  have hgm : Measurable fun z => V.indicator
      (fun z => ENNReal.ofReal (vecEuclideanNorm (classicalGradient u z))) z :=
    (ENNReal.measurable_ofReal.comp (continuous_vecEuclideanNorm.comp
      (PDE.ContDiff.continuous_classicalGradient
        (hu.of_le (by norm_num) : ContDiff ℝ 1 u))).measurable).indicator hV.measurableSet
  have hlin : ENNReal.ofReal (∫ y in S, |u x - u y|) =
      ∫⁻ y in S, ENNReal.ofReal |u x - u y| :=
    ofReal_integral_eq_lintegral_ofReal hint.abs
      (Filter.Eventually.of_forall fun y => abs_nonneg _)
  have hkernel := lintegral_lintegral_segment_le_riesz hd hgm x hDpos hS hSD
  have hRHS : ∫⁻ z, ENNReal.ofReal (vecEuclideanNorm (x - z) ^ ((1 : ℝ) - d)) *
      V.indicator (fun z => ENNReal.ofReal (vecEuclideanNorm (classicalGradient u z))) z =
      ∫⁻ y in V, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) *
        ENNReal.ofReal (vecEuclideanNorm (classicalGradient u y)) := by
    rw [← lintegral_indicator hV.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ V <;> simp [Set.indicator, hz]
  have hmain : ENNReal.ofReal ((volume S).toReal * |u x - integralAverage S u|) ≤
      ENNReal.ofReal (D ^ d / d) *
        ∫⁻ y in V, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) *
          ENNReal.ofReal (vecEuclideanNorm (classicalGradient u y)) := by
    rw [← hRHS]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [hlin]
    refine le_trans (lintegral_mono_ae ?_) hkernel
    exact (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun y hy =>
      ofReal_abs_sub_le_lintegral_segment hu (hsegV y hy))
  have hfac : ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
      ENNReal.ofReal ((volume S).toReal) = ENNReal.ofReal (D ^ d / d) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [ENNReal.ofReal_mul hSreal.le, ← hfac, mul_assoc, mul_left_comm] at hmain
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hSreal) ENNReal.ofReal_ne_top).1 hmain

end IsotropicDrift.Foundations.Neumann
