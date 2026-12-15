/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.ConvexL2Inverse
public import IsotropicDrift.Foundations.Bogovskii.AnnularSplit
public import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryAdd
import IsotropicDrift.Foundations.Bogovskii.H10GraphBound
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative

/-!
# (L^2) inversion on adjoining patches

Transfer the first patch's mass to the second through a smooth
unit-integral density in their overlap. Then extend the two local
solutions by zero and add them.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The divergence estimate on a patch, to be propagated across the
finite annular cover. The field is a zero-boundary representative. -/
@[expose] def hasL2DivergenceEstimate {d : ℕ} (U : Set (Vec d)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {f : Vec d → ℝ}, MemLp f 2 (volumeOn U) → (∫ x in U, f x) = 0 →
      ∃ w : Fin d → H10Function U,
        (∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x) ∧
        ∀ i j, eLpNorm (fun x => (w i).grad x j) 2 (volumeOn U) ≤ C * eLpNorm f 2 (volumeOn U)

/-- The local estimate on a star-shaped patch follows from the affine
operator on the complete zero-boundary graph. -/
theorem hasL2DivergenceEstimate_starShaped {d : ℕ} (hd : 0 < d)
    {U V B : Set (Vec d)} {D : ℝ} (hU : IsOpen U)
    (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V) (hVn : V.Nonempty)
    (hdiam : HasEuclideanDiameterLE V D) (hD : 0 ≤ D)
    (hB : IsOpen B) (hBn : B.Nonempty) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U) :
    hasL2DivergenceEstimate U := by
  obtain ⟨θ, _, C, T, hC, hT⟩ :=
    exists_bogovskiiCLM_starShaped_L2 hd hU hV hUV hVn hdiam hD hB hBn hBU hseg
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro f hf hm
  let F := hf.toLp f
  have hFm : (∫ x in U, F x) = 0 := (integral_congr_ae hf.coeFn_toLp).trans hm
  have hDiv : w10pDivergenceCLM 2 hU (T F) = F := by
    rw [(hT F).1, hFm, zero_smul, sub_zero]
  choose w hw using fun i => (T F i).exists_toH10Function hU
  have hw' : (fun i => (w i).toH10Graph hU) = T F := funext hw
  refine ⟨w, ?_, ?_⟩
  · have he := coeFn_w10pDivergenceCLM_h10 hU w
    rw [hw', hDiv] at he
    exact he.symm.trans hf.coeFn_toLp
  · intro i j
    have hf' : ‖F‖ = (eLpNorm f 2 (volumeOn U)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
    have H := (grad_coord_eLpNorm_toReal_le_h10Graph hU (w i) j).trans
      ((hw i).symm ▸ (norm_le_pi_norm (T F) i).trans (hT F).2)
    rw [hf'] at H
    have hfinite := ((w i).gradMemL2 j).eLpNorm_ne_top
    apply (ENNReal.toReal_le_toReal hfinite (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)).mp
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using H

private theorem indicator_coe_grad_zeroExtend {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (w : H10Function U) (i : Fin d) :
    (fun x => (w.zeroExtend hV hU hUV).grad x i) = U.indicator (fun x => w.grad x i) := by
  rw [H10Function.zeroExtend_grad]
  funext x
  by_cases hx : x ∈ U <;> simp [hx]

private theorem eLpNorm_indicator_eq_of_support {d : ℕ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {f : Vec d → ℝ} (hf : ∀ x ∉ U, f x = 0) :
    eLpNorm f 2 (volumeOn U) = eLpNorm f 2 volume := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hf x hx]

/-- The (L^2) divergence estimate survives a union across a nonempty
open overlap. -/
theorem hasL2DivergenceEstimate_union {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : (U ∩ V).Nonempty)
    (hUfin : volume U ≠ ⊤) (hVfin : volume V ≠ ⊤)
    (hsolveU : hasL2DivergenceEstimate U) (hsolveV : hasL2DivergenceEstimate V) :
    hasL2DivergenceEstimate (U ∪ V) := by
  obtain ⟨C₁, hC₁, hsolve₁⟩ := hsolveU
  obtain ⟨C₂, hC₂, hsolve₂⟩ := hsolveV
  obtain ⟨θ, hθ, hθc, hθs, _, hθm⟩ :=
    exists_contDiff_integral_eq_one_tsupport_subset (hU.inter hV) hUV
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθ₂ : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
  let W := U ∪ V
  have hW := hU.union hV
  have hWfin : volume W ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hUfin, hVfin⟩) (measure_union_le _ _)
  let C := 1 + volume U ^ (1 - 1 / (2 : ℝ≥0∞).toReal) * eLpNorm θ 2 volume
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hUfin) hθ₂.eLpNorm_ne_top⟩
  refine ⟨(C₁ + C₂) * C, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩) hC, ?_⟩
  intro f hf hfm
  let F := W.indicator f
  have hF (x : Vec d) (hx : x ∉ W) : F x = 0 := indicator_of_notMem hx f
  have hF₂ : MemLp F 2 volume := (memLp_indicator_iff_restrict hW.measurableSet).mpr hf
  let : IsFiniteMeasure (volumeOn W) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hWfin⟩
  have hfI : IntegrableOn f W := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hFi : Integrable F := hfI.integrable_indicator hW.measurableSet
  have hFm : (∫ x, F x) = 0 := by
    change (∫ x, W.indicator f x) = 0
    rw [integral_indicator hW.measurableSet]
    exact hfm
  let f₁ := overlapSplitLeft U θ F
  let f₂ := overlapSplitRight U V θ F
  obtain ⟨hs₁, hs₂, hs, hm₁, hm₂⟩ :=
    overlapSplit_properties hU.measurableSet hV.measurableSet hθi hFi hθm
      (fun _ hx => image_eq_zero_of_notMem_tsupport fun hy => hx (hθs hy)) hF hFm
  have hL₁ : MemLp f₁ 2 volume := (hF₂.indicator hU.measurableSet).sub (hθ₂.const_smul _)
  have hL₂ : MemLp f₂ 2 volume := (hF₂.indicator (hV.measurableSet.diff hU.measurableSet)).add
    (hθ₂.const_smul _)
  obtain ⟨u, hu, hbound₁⟩ := hsolve₁ (hL₁.restrict U)
    ((setIntegral_eq_integral_of_forall_compl_eq_zero hs₁).trans hm₁)
  obtain ⟨v, hv, hbound₂⟩ := hsolve₂ (hL₂.restrict V)
    ((setIntegral_eq_integral_of_forall_compl_eq_zero hs₂).trans hm₂)
  let u₀ (i : Fin d) := (u i).zeroExtend hW hU subset_union_left
  let v₀ (i : Fin d) := (v i).zeroExtend hW hV subset_union_right
  let w (i : Fin d) := addH10 (u₀ i) (v₀ i)
  have hgu (i j : Fin d) : (fun x => (u₀ i).grad x j) = U.indicator (fun x => (u i).grad x j) :=
    indicator_coe_grad_zeroExtend hU hW subset_union_left (u i) j
  have hgv (i j : Fin d) : (fun x => (v₀ i).grad x j) = V.indicator (fun x => (v i).grad x j) :=
    indicator_coe_grad_zeroExtend hV hW subset_union_right (v i) j
  refine ⟨w, ?_, ?_⟩
  · have hu' := (ae_restrict_iff' hU.measurableSet).mp hu
    have hv' := (ae_restrict_iff' hV.measurableSet).mp hv
    apply (ae_restrict_iff' hW.measurableSet).mpr
    filter_upwards [hu', hv'] with x hxu hxv hx
    have heU : ∑ i, (u₀ i).grad x i = f₁ x := by
      have he (i : Fin d) : (u₀ i).grad x i = U.indicator (fun y => (u i).grad y i) x :=
        congrFun (hgu i i) x
      simp_rw [he]
      by_cases hh : x ∈ U
      · simpa only [indicator_of_mem hh] using hxu hh
      · simp only [indicator_of_notMem hh, Finset.sum_const_zero]
        exact (hs₁ x hh).symm
    have heV : ∑ i, (v₀ i).grad x i = f₂ x := by
      have he (i : Fin d) : (v₀ i).grad x i = V.indicator (fun y => (v i).grad y i) x :=
        congrFun (hgv i i) x
      simp_rw [he]
      by_cases hh : x ∈ V
      · simpa only [indicator_of_mem hh] using hxv hh
      · simp only [indicator_of_notMem hh, Finset.sum_const_zero]
        exact (hs₂ x hh).symm
    calc
      ∑ i, (w i).grad x i = f₁ x + f₂ x := by simp only [w, addH10_grad, Finset.sum_add_distrib, heU, heV]
      _ = f x := (congrFun hs x).trans (indicator_of_mem hx f)
  · intro i j
    have hgu' : eLpNorm (fun x => (u₀ i).grad x j) 2 (volumeOn W) =
        eLpNorm (fun x => (u i).grad x j) 2 (volumeOn U) := by
      rw [hgu, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, volumeOn,
        Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr subset_union_left]
    have hgv' : eLpNorm (fun x => (v₀ i).grad x j) 2 (volumeOn W) =
        eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V) := by
      rw [hgv, eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet, volumeOn,
        Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr subset_union_right]
    have hSplit := eLpNorm_overlapSplit_le hU.measurableSet hV.measurableSet
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hFi hF₂ (θ := θ)
    have hFscale : eLpNorm F 2 volume = eLpNorm f 2 (volumeOn W) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet
    simp only [w, addH10_grad]
    calc
      _ ≤ eLpNorm (fun x => (u₀ i).grad x j) 2 (volumeOn W) +
          eLpNorm (fun x => (v₀ i).grad x j) 2 (volumeOn W) :=
        eLpNorm_add_le (by norm_num)
      _ ≤ C₁ * eLpNorm f₁ 2 (volumeOn U) + C₂ * eLpNorm f₂ 2 (volumeOn V) := by
        rw [hgu', hgv']
        exact add_le_add (hbound₁ i j) (hbound₂ i j)
      _ ≤ (C₁ + C₂) * C * eLpNorm f 2 (volumeOn W) := by
        rw [eLpNorm_indicator_eq_of_support hU.measurableSet hs₁,
          eLpNorm_indicator_eq_of_support hV.measurableSet hs₂, ← hFscale, add_mul, add_mul]
        exact add_le_add ((mul_le_mul_right hSplit.1 C₁).trans_eq (by ring))
          ((mul_le_mul_right hSplit.2 C₂).trans_eq (by ring))

end IsotropicDrift.Foundations.Bogovskii
