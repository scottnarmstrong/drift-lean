/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayPairing
public import IsotropicDrift.Foundations.DeRham.WeakDivergence
public import IsotropicDrift.Foundations.DeRham.BoundedKernel
import IsotropicDrift.Foundations.Bogovskii.SegmentDivergence

/-!
# Divergence of the Bogovskii corrective current

For the overlap correction, the top-degree kernel is imported from the Bogovskii module. The
interpolation instead of source-point coordinates makes its test
pairing absolutely integrable all the way to the endpoints.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Ambient row-vector divergence, tested against smooth compactly
supported scalar functions. -/
@[expose] def has_divergence {d : ℕ} (V : Vec d → Vec d) (f : Vec d → ℝ) : Prop :=
  ∀ φ : WeakTestFunction (univ : Set (Vec d)),
    (∫ x, ∑ i, V x i * φ.partialDeriv i x) = -(∫ x, f x * φ x)

/-- The corrective current using the top-degree kernel from Bogovskii. -/
@[expose] noncomputable def bogovskiiCurrent {d : ℕ} (θ f : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => kernelIntegral (fun x z => Bogovskii.bogovskiiKernel θ x z i) f x

private theorem unit_weight_bound : ∀ s ∈ Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ ≤ 1 := by
  simp only [norm_one, le_refl, implies_true]

private theorem integral_sum_unit_weight_of_gradient {d : ℕ} (θ f : Vec d → ℝ)
    (φ : WeakTestFunction (univ : Set (Vec d))) (z y : Vec d) :
    (∑ i, ∫ s in Ioo (0 : ℝ) 1,
      weightedInwardPair (fun _ => (1 : ℝ)) θ f (φ.partialDeriv i) i z y s) =
      (θ y * f z) * (φ y - φ z) := by
  let F (i : Fin d) (s : ℝ) := weightedInwardPair (fun _ => (1 : ℝ)) θ f (φ.partialDeriv i) i z y s
  have hF (i : Fin d) : Continuous (F i) := by
    have hφ : Continuous (φ.partialDeriv i) :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    unfold F weightedInwardPair dilationRay
    fun_prop
  have hFint (i : Fin d) : IntegrableOn (F i) (Ioo (0 : ℝ) 1) :=
    (hF i).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∑ i, ∫ s in Ioo (0 : ℝ) 1, F i s) = _
  rw [← integral_finsetSum _ (fun i _ => hFint i)]
  have he (s : ℝ) : (∑ i, F i s) =
      -(θ y * f z) * vecDot (classicalGradient φ.toFun (segmentBlend z s y)) (z - y) := by
    have hseg : segmentBlend z s y = dilationRay y z s := by
      rw [segmentBlend_eq_lineMap, AffineMap.lineMap_apply]
      ext j
      simp only [dilationRay, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [F, weightedInwardPair, hseg, one_mul, vecDot, classicalGradient_apply,
      Pi.sub_apply, Finset.mul_sum, WeakTestFunction.partialDeriv]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [← sub_eq_integral_vecDot_classicalGradient_along_segment φ.contDiff]
  ring

/-- The supported top-degree kernel has divergence equal to the datum
when the density has mass one and the scalar datum has mean zero. -/
theorem has_divergence_bogovskiiCurrent {d : ℕ} (hd : 1 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθone : ∫ y, θ y = 1) (hf : Integrable f) (hfm : Measurable f)
    (hfc : HasCompactSupport f) (hfzero : ∫ z, f z = 0) :
    has_divergence (bogovskiiCurrent θ f) f := by
  intro φ
  let q (i : Fin d) := φ.partialDeriv i
  have hq (i : Fin d) : Continuous (q i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqc (i : Fin d) : HasCompactSupport (q i) :=
    φ.hasCompactSupport.fderiv_apply ℝ (basisVec i)
  have hθi : Integrable θ := hθ.integrable_of_hasCompactSupport hθc
  choose B hB using fun i => (hq i).bounded_above_of_compact_support (hqc i)
  let w := fun _ : ℝ => (1 : ℝ)
  let F (i : Fin d) (z y : Vec d) (s : ℝ) := weightedInwardPair w θ f (q i) i z y s
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hK (i : Fin d) (x z : Vec d) : Bogovskii.bogovskiiKernel θ x z i =
      (∫ s in Ioo (0 : ℝ) 1, (w s * ((1 - s) ^ (d + 1))⁻¹) * θ (interpolationCentre x z s)) * (x i - z i) := by
    simpa only [w, one_mul] using bogovskiiKernel_apply_eq_interpolation hd θ x z i
  have hpair (i : Fin d) := integrable_kernel_pair_and_integral_eq measurable_const unit_weight_bound
    hθi hf hθ.measurable hfm (hq i).measurable hθc hfc ((norm_nonneg _).trans (hB i 0)) (hB i) i (hK i)
  have hG (i : Fin d) : Integrable (fun p : (Vec d × ℝ) × Vec d => F i p.1.1 p.2 p.1.2)
      ((volume.prod μ).prod volume) :=
    integrable_weightedInwardPair measurable_const unit_weight_bound hθi hf hθ.measurable hfm (hq i).measurable
      hθc hfc ((norm_nonneg _).trans (hB i 0)) (hB i) i
  have hG' (i : Fin d) : Integrable (fun p : Vec d × (ℝ × Vec d) => F i p.1 p.2.2 p.2.1)
      (volume.prod (μ.prod volume)) :=
    ((measurePreserving_prodAssoc volume μ volume).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1
      (hG i)
  have hGi (i : Fin d) : Integrable (fun z => ∫ y, ∫ s, F i z y s ∂μ) := by
    apply (hG' i).integral_prod_left.congr
    filter_upwards [(hG' i).prod_right_ae] with z hz
    exact (integral_prod_symm _ hz)
  have hr (i : Fin d) : (∫ x, bogovskiiCurrent θ f x i * q i x) =
      ∫ z, ∫ y, ∫ s, F i z y s ∂μ := by
    refine (hpair i).2.2.trans (integral_congr_ae ?_)
    filter_upwards [(hG' i).prod_right_ae] with z hz
    exact integral_integral_swap hz
  change (∫ x, ∑ i, bogovskiiCurrent θ f x i * q i x) = _
  have hInt (i : Fin d) : Integrable (fun x => bogovskiiCurrent θ f x i * q i x) := (hpair i).2.1
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [hr]
  rw [← integral_finsetSum _ (fun i _ => hGi i)]
  have hpoint : (∫ z, ∑ i, ∫ y, ∫ s, F i z y s ∂μ) =
      ∫ z, ∫ y, (θ y * f z) * (φ y - φ z) := by
    apply integral_congr_ae
    have hz : ∀ᵐ z : Vec d ∂volume, ∀ i : Fin d, Integrable (fun p : ℝ × Vec d => F i z p.2 p.1)
        (μ.prod volume) := ae_all_iff.mpr fun i => (hG' i).prod_right_ae
    filter_upwards [hz] with z hz
    rw [← integral_finsetSum _ (fun i _ => (hz i).integral_prod_right)]
    exact integral_congr_ae (ae_of_all _ fun y => integral_sum_unit_weight_of_gradient θ f φ z y)
  rw [hpoint]
  have hφ (u : Vec d → ℝ) (hu : Integrable u) : Integrable (fun x => u x * φ x) :=
    hu.locallyIntegrable.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hy (z : Vec d) : (∫ y, (θ y * f z) * (φ y - φ z)) =
      f z * (∫ y, θ y * φ y) - f z * φ z := by
    have he (y : Vec d) : (θ y * f z) * (φ y - φ z) =
        f z * (θ y * φ y) - (f z * φ z) * θ y := by ring
    simp_rw [he]
    rw [integral_sub ((hφ θ hθi).const_mul _) (hθi.const_mul _), integral_const_mul,
      integral_const_mul, hθone, mul_one]
  simp_rw [hy]
  rw [integral_sub (hf.mul_const _) (hφ f hf), integral_mul_const, hfzero, zero_mul, zero_sub]

end IsotropicDrift.Foundations.DeRham
