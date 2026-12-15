/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.SmoothPoincare

/-!
# Smooth Poincaré on an open set with an interior star-shapedness core

The round annulus cap argument in Section 7 of an earlier version,
uses a positive-volume core whose segments to the cap stay in the cap.
The split at the midpoint of each segment follows the argument of
`SuperdiffusionCLT.Section7.a10_star_average_le` in https://github.com/scottnarmstrong/SuperdiffusionCLT,
with the native Euclidean energy and the affine integral change from EllipticRegularityLean.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {W B : Set (Vec d)}

private theorem blend_integral_le {f : Vec d → ℝ} {x : Vec d} {t : ℝ}
    (ht : t ≤ 1 / 2) (hf : IntegrableOn f W volume) (hf₀ : ∀ y, 0 ≤ f y)
    (hseg : ∀ y ∈ B, segmentBlend x t y ∈ W) :
    ∫ y in B, f (segmentBlend x t y) ≤ (2 : ℝ) ^ d * ∫ y in W, f y := by
  have ht' : t < 1 := by linarith
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  let I := translateSet x ((1 - t) • translateSet (-x) B)
  have hIW : I ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hw
    obtain ⟨y, hy, rfl⟩ := hv
    have he : (1 - t) • (y + -x) + x = segmentBlend x t y := by
      rw [segmentBlend_eq_smul_add]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact he ▸ hseg y hy
  rw [setIntegral_comp_segmentBlend_of_lt_one x ht' B f, smul_eq_mul]
  have hInv : (1 - t)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀' hs]
    linarith
  have hFactor : ((1 - t) ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hInv _
  exact mul_le_mul hFactor
    (setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀)
      hIW.eventuallyLE) (integral_nonneg hf₀) (by positivity)

private theorem integrableOn_of_continuous_of_isBounded {E : Type*}
    [NormedAddCommGroup E] {α : Type*} [MetricSpace α] [ProperSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {s : Set α} {f : α → E} (hs : Bornology.IsBounded s) (hf : Continuous f) :
    IntegrableOn f s μ :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

private theorem continuous_blend :
    Continuous (fun z : ℝ × (Vec d × Vec d) => segmentBlend z.2.1 z.1 z.2.2) := by
  simp only [segmentBlend_eq_smul_add]
  fun_prop

private theorem integrable_blend_pair (hWb : Bornology.IsBounded W) (hBb : Bornology.IsBounded B)
    {g : Vec d → ℝ} (hg : Continuous g) (t : ℝ) :
    Integrable (fun z : Vec d × Vec d => g (segmentBlend z.1 t z.2))
      ((volumeOn W).prod (volumeOn B)) := by
  change Integrable _ ((volume.restrict W).prod (volume.restrict B))
  rw [Measure.prod_restrict]
  exact integrableOn_of_continuous_of_isBounded (hWb.prod hBb)
    (hg.comp (continuous_blend.comp (continuous_const.prodMk continuous_id)))

private theorem integral_blend_pair_le
    (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {g : Vec d → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x)
    (t : ℝ)
    (hseg : ∀ x ∈ W, ∀ b ∈ B, segmentBlend x t b ∈ W) :
    (∫ z : Vec d × Vec d, g (segmentBlend z.1 t z.2) ∂((volumeOn W).prod (volumeOn B))) ≤
      (2 : ℝ) ^ d * ((volume W).toReal + (volume B).toReal) * ∫ x in W, g x := by
  have hA := integrable_blend_pair hWb hBb hg t
  have hgI := integrableOn_of_continuous_of_isBounded (μ := volume) hWb hg
  rcases le_total t (1 / 2 : ℝ) with ht' | ht'
  · rw [integral_prod _ hA]
    have h := setIntegral_mono_on hA.integral_prod_left
      (integrableOn_const (C := (2 : ℝ) ^ d * ∫ x in W, g x) hWb.measure_lt_top.ne) hW.measurableSet
      (fun x hx => blend_integral_le ht' hgI hg₀ (hseg x hx))
    apply h.trans
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    calc
      _ = (2 : ℝ) ^ d * (volume W).toReal * ∫ x in W, g x := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg)
            (by positivity)) (integral_nonneg hg₀)
  · rw [integral_prod_symm _ hA]
    have hswap (x b : Vec d) : segmentBlend x t b = segmentBlend b (1 - t) x := by
      simpa only [segmentBlend] using (AffineMap.lineMap_apply_one_sub x b t).symm
    have h := setIntegral_mono_on hA.integral_prod_right
      (integrableOn_const (C := (2 : ℝ) ^ d * ∫ x in W, g x) hBb.measure_lt_top.ne) hB (fun b hb => by
        simp only [hswap]
        exact blend_integral_le (show 1 - t ≤ 1 / 2 by linarith) hgI hg₀
          (fun x hx => hswap x b ▸ hseg x hx b hb))
    apply h.trans
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    calc
      _ = (2 : ℝ) ^ d * (volume B).toReal * ∫ x in W, g x := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ENNReal.toReal_nonneg)
            (by positivity)) (integral_nonneg hg₀)

private theorem integrable_sq_diff_pair
    (hWb : Bornology.IsBounded W) (hBb : Bornology.IsBounded B)
    {u : Vec d → ℝ} (hu : Continuous u) :
    Integrable (fun z : Vec d × Vec d => (u z.1 - u z.2) ^ 2)
      ((volumeOn W).prod (volumeOn B)) := by
  change Integrable _ ((volume.restrict W).prod (volume.restrict B))
  rw [Measure.prod_restrict]
  exact integrableOn_of_continuous_of_isBounded (hWb.prod hBb)
    (((hu.comp continuous_fst).sub (hu.comp continuous_snd)).pow 2)

private theorem integral_sq_diff_pair_le
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hB : MeasurableSet B) (hBW : B ⊆ W)
    {D : ℝ} (hD : HasEuclideanDiameterLE W D)
    (hseg : ∀ x ∈ W, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t b ∈ W)
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    (∫ z : Vec d × Vec d, (u z.1 - u z.2) ^ 2 ∂((volumeOn W).prod (volumeOn B))) ≤
      D ^ 2 * ((2 : ℝ) ^ d * ((volume W).toReal + (volume B).toReal) *
        ∫ x in W, vecNormSq (classicalGradient u x)) := by
  let μ := (volumeOn W).prod (volumeOn B)
  let g := fun x => vecNormSq (classicalGradient u x)
  let A : ℝ → Vec d × Vec d → ℝ := fun t z => g (segmentBlend z.1 t z.2)
  have hBb := hWb.subset hBW
  have hg : Continuous g := continuous_vecNormSq.comp
    (PDE.ContDiff.continuous_classicalGradient (hu.of_le (by simp)))
  have hg₀ : ∀ x, 0 ≤ g x := fun _ => vecNormSq_nonneg _
  have hTriple : Integrable (Function.uncurry A)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
    change Integrable (Function.uncurry A)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ((volume.restrict W).prod (volume.restrict B)))
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact integrableOn_of_continuous_of_isBounded
      ((isCompact_Icc (α := ℝ) (a := 0) (b := 1)).isBounded.subset Ioc_subset_Icc_self |>.prod (hWb.prod hBb)) (hg.comp continuous_blend)
  have hJ : Integrable (fun z => ∫ t in (0 : ℝ)..1, A t z) μ := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, Function.uncurry_apply_pair] using hTriple.integral_prod_right
  calc
    _ ≤ ∫ z, D ^ 2 * (∫ t in (0 : ℝ)..1, A t z) ∂μ := by
      apply integral_mono_ae (integrable_sq_diff_pair hWb hBb hu.continuous) (hJ.const_mul _)
      change _ ≤ᵐ[(volume.restrict W).prod (volume.restrict B)] _
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hW.measurableSet.prod hB)] with z hz
      have h := abs_sub_rpow_le_diameter_rpow_mul_integral_euclideanGradient_rpow
        (p := 2) (by norm_num) hD hu hz.1 (hBW hz.2)
      simpa only [A, g, Real.rpow_two, sq_abs, vecEuclideanNorm_sq] using h
    _ = D ^ 2 * ∫ t in (0 : ℝ)..1, ∫ z, A t z ∂μ := by
      rw [integral_const_mul, intervalIntegral_integral_swap]
      simpa only [uIoc_of_le zero_le_one] using hTriple
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hI : IntervalIntegrable (fun t => ∫ z, A t z ∂μ) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hTriple.integral_prod_left
      simpa using intervalIntegral.integral_mono_on zero_le_one hI intervalIntegrable_const
        (fun t ht => integral_blend_pair_le hW hWb hB hBb hg hg₀ t
          (fun x hx y hy => hseg x hx y hy t ht))

/-- For a smooth function the squared oscillation around the core mean is bounded
by its Euclidean gradient energy on the entire set. -/
theorem setIntegral_sq_sub_coreAverage_le
    (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hB : MeasurableSet B) (hBW : B ⊆ W) (hBpos : 0 < volume B)
    {D : ℝ} (hD : HasEuclideanDiameterLE W D)
    (hseg : ∀ x ∈ W, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t b ∈ W)
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∫ x in W, (u x - integralAverage B u) ^ 2 ≤
      (D ^ 2 * (2 : ℝ) ^ d * ((volume W).toReal + (volume B).toReal) /
        (volume B).toReal) * ∫ x in W, vecNormSq (classicalGradient u x) := by
  let μ := (volumeOn W).prod (volumeOn B)
  let P : Vec d × Vec d → ℝ := fun z => (u z.1 - u z.2) ^ 2
  have hBb := hWb.subset hBW
  have hBtop : volume B < ∞ := hBb.measure_lt_top
  have hP : Integrable P μ := integrable_sq_diff_pair hWb hBb hu.continuous
  have hMean :
      (∫ x in W, (u x - integralAverage B u) ^ 2) ≤
      (volume B).toReal⁻¹ * ∫ z, P z ∂μ := by
    rw [integral_prod _ hP, ← integral_const_mul]
    apply setIntegral_mono_on
      (integrableOn_of_continuous_of_isBounded hWb
        ((hu.continuous.sub continuous_const).pow 2))
      (hP.integral_prod_left.const_mul _) hW.measurableSet
    intro x _
    change (u x - integralAverage B u) ^ 2 ≤ _
    have h := abs_sub_integralAverage_rpow_le_integral_abs_sub_rpow (p := 2)
      (by norm_num) (integrableOn_of_continuous_of_isBounded hBb hu.continuous)
      hBpos hBtop x (by
        simpa only [Real.rpow_two, sq_abs] using
          integrableOn_of_continuous_of_isBounded (μ := volume) hBb
            (show Continuous (fun y => (u x - u y) ^ 2) by fun_prop))
    simpa only [P, Real.rpow_two, sq_abs, normalizedVolumeOn, volumeOn,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] using h
  refine hMean.trans ((mul_le_mul_of_nonneg_left
    (integral_sq_diff_pair_le hW hWb hB hBW hD hseg hu) (by positivity)).trans_eq ?_)
  rw [div_eq_mul_inv]
  ring

end IsotropicDrift.Foundations.Neumann
