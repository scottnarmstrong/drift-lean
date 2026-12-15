/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.WeakDivergence
public import IsotropicDrift.Foundations.DeRham.RayPairing
import PDEFoundation.Sobolev.Trace.Density.Glue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Testing the supported homotopy along inward rays

The dual calculation for the column divergence in (e.homotopy.kernel) and
(e.homotopy), uses only distributional solenoidality.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- A compactly supported solenoidal current also annihilates gradients of
smooth functions without a support restriction. -/
theorem integral_grad_eq_zero_of_is_solenoidal {d : ℕ} {J : Vec d → Vec d}
    (hJ : HasCompactSupport J) (hdiv : is_solenoidal J)
    {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    (∫ z, ∑ i, J z i * fderiv ℝ u z (basisVec i)) = 0 := by
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ :=
    TraceLane.exists_cutoff_near_compact hJ isOpen_univ (subset_univ _)
  let ψ : WeakTestFunction (univ : Set (Vec d)) :=
    ⟨fun z => χ z * u z, hχ.mul hu, hχc.mul_right, subset_univ _⟩
  rw [← hdiv ψ]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ tsupport J
  · have heq : ψ.toFun =ᶠ[𝓝 z] u := by
      filter_upwards [hχ1 z hz] with w hw
      change χ w * u w = u w
      rw [hw, one_mul]
    simp only [WeakTestFunction.partialDeriv, heq.fderiv_eq]
  · simp only [image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]

private theorem fderiv_centeredCoord_mul_test {d : ℕ}
    (φ : WeakTestFunction (univ : Set (Vec d))) (y z : Vec d)
    (s : ℝ) (i j : Fin d) :
    fderiv ℝ (fun w => (w j - y j) * φ (dilationRay y w s)) z (basisVec i) =
      (if j = i then 1 else 0) * φ (dilationRay y z s) +
        (z j - y j) * (s * φ.partialDeriv i (dilationRay y z s)) := by
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have hcoord : HasFDerivAt (fun w : Vec d => w j - y j) L z := by
    have h := L.hasFDerivAt.sub (hasFDerivAt_const (x := z) (c := y j))
    rw [sub_zero] at h
    exact h
  have hray : HasFDerivAt (fun w => dilationRay y w s)
      (s • ContinuousLinearMap.id ℝ (Vec d)) z := by
    have hsub : HasFDerivAt (fun w : Vec d => w - y) (ContinuousLinearMap.id ℝ (Vec d)) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const (x := z) (c := y))
      rw [sub_zero] at h
      exact h
    have h := (hasFDerivAt_const (x := z) (c := y)).add (hsub.const_smul s)
    rw [zero_add] at h
    exact h
  have htest := (φ.contDiff.differentiable (by simp) (dilationRay y z s)).hasFDerivAt.comp z hray
  have h := (hcoord.mul htest).fderiv
  change fderiv ℝ (fun w => (w j - y j) * φ (dilationRay y w s)) z = _ at h
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, L,
    ContinuousLinearMap.proj_apply, basisVec_apply, WeakTestFunction.partialDeriv, Function.comp_apply]
  ring

/-- The dual ray integrand in the weak pairing, with the reciprocal time
factor included. -/
noncomputable def dualRayIntegrand {d : ℕ}
    (φ : WeakTestFunction (univ : Set (Vec d))) (J : Vec d → Vec d)
    (y z : Vec d) (s : ℝ) (i j : Fin d) : ℝ :=
  s * ((z i - y i) * J z j - (z j - y j) * J z i) * φ.partialDeriv i (dilationRay y z s)

private theorem deriv_time_mul_test {d : ℕ}
    (φ : WeakTestFunction (univ : Set (Vec d))) (y z : Vec d) (s : ℝ) :
      deriv (fun t => t * φ (dilationRay y z t)) s =
        φ (dilationRay y z s) +
          s * ∑ i, (z i - y i) * φ.partialDeriv i (dilationRay y z s) := by
  have hray : HasDerivAt (fun t : ℝ => dilationRay y z t) (z - y) s := by
    have h := (hasDerivAt_const (x := s) y).add ((hasDerivAt_id s).smul_const (z - y))
    rw [zero_add, one_smul] at h
    exact h
  have hcomp := (φ.contDiff.differentiable (by simp) (dilationRay y z s)).hasFDerivAt.comp_hasDerivAt s hray
  have h := ((hasDerivAt_id s).mul hcomp).deriv
  change deriv (fun t => t * φ (dilationRay y z t)) s = _ at h
  rw [h]
  change 1 * φ (dilationRay y z s) + s * (fderiv ℝ φ.toFun (dilationRay y z s)) (z - y) = _
  have hsum : (fderiv ℝ φ.toFun (dilationRay y z s)) (z - y) =
      ∑ i, (z i - y i) * φ.partialDeriv i (dilationRay y z s) := by
    conv_lhs => rw [← sum_smul_basisVec (z - y), map_sum]
    simp only [map_smul, smul_eq_mul, Pi.sub_apply, WeakTestFunction.partialDeriv]
  rw [hsum, one_mul]

/-- At each reciprocal ray time, the dual skew integrand and the derivative
of the endpoint pairing differ by a gradient annihilated by the current. -/
theorem integral_sum_dualRayIntegrand_eq {d : ℕ}
    {J : Vec d → Vec d} (hJ : HasCompactSupport J)
    (hJi : ∀ i, Integrable (fun z => J z i)) (hdiv : is_solenoidal J)
    (φ : WeakTestFunction (univ : Set (Vec d))) (y : Vec d) (s : ℝ) (j : Fin d) :
    (∫ z, ∑ i, dualRayIntegrand φ J y z s i j) =
      ∫ z, J z j * deriv (fun t => t * φ (dilationRay y z t)) s := by
  let u : Vec d → ℝ := fun z => (z j - y j) * φ (dilationRay y z s)
  have hφ := φ.contDiff
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec d => (z j - y j) * φ.toFun (y + s • (z - y)))
    fun_prop
  have hpoint (z : Vec d) :
      (∑ i, dualRayIntegrand φ J y z s i j) =
        J z j * deriv (fun t => t * φ (dilationRay y z t)) s -
          ∑ i, J z i * fderiv ℝ u z (basisVec i) := by
    rw [deriv_time_mul_test]
    simp only [u, fderiv_centeredCoord_mul_test, dualRayIntegrand]
    simp only [show ∀ a b c e : ℝ, a * (b - c) * e = a * b * e - a * c * e by
      intros; ring, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
    have hdiag :
        (∑ i : Fin d, J z i * ((if j = i then 1 else 0) * φ (dilationRay y z s))) =
          J z j * φ (dilationRay y z s) := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul]
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [hdiag]
    have hleft :
        (∑ i : Fin d, s * ((z i - y i) * J z j) * φ.partialDeriv i (dilationRay y z s)) =
          J z j * (s * ∑ i, (z i - y i) * φ.partialDeriv i (dilationRay y z s)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hright :
        (∑ i : Fin d, s * ((z j - y j) * J z i) * φ.partialDeriv i (dilationRay y z s)) =
          ∑ i, J z i * ((z j - y j) * (s * φ.partialDeriv i (dilationRay y z s))) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hleft, hright]
    ring
  have hmul (i : Fin d) {f : Vec d → ℝ} (hf : Continuous f) :
      Integrable (fun z => J z i * f z) := by
    have heq : (tsupport J).indicator (fun z => J z i * f z) = fun z => J z i * f z := by
      funext z
      by_cases hz : z ∈ tsupport J
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply, zero_mul]
    rw [← heq, integrable_indicator_iff hJ.isClosed.measurableSet]
    exact (hJi i).integrableOn.mul_continuousOn hf.continuousOn hJ
  have hgrad (i : Fin d) : Continuous fun z => fderiv ℝ u z (basisVec i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hend : Continuous fun z => deriv (fun t => t * φ (dilationRay y z t)) s := by
    simp_rw [deriv_time_mul_test]
    have hpart (i : Fin d) : Continuous (φ.partialDeriv i) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    change Continuous (fun z : Vec d => φ.toFun (y + s • (z - y)) +
      s * ∑ i, (z i - y i) * φ.partialDeriv i (y + s • (z - y)))
    fun_prop
  simp_rw [hpoint]
  rw [integral_sub (hmul j hend) (integrable_finsetSum _ fun i _ => hmul i (hgrad i)),
    integral_grad_eq_zero_of_is_solenoidal hJ hdiv hu, sub_zero]

private theorem continuous_time_deriv {d : ℕ}
    (φ : WeakTestFunction (univ : Set (Vec d))) (y : Vec d) :
    Continuous (fun p : ℝ × Vec d => deriv (fun t => t * φ (dilationRay y p.2 t)) p.1) := by
  have hφ := φ.contDiff.continuous
  have hpart (i : Fin d) : Continuous (φ.partialDeriv i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  simp_rw [deriv_time_mul_test]
  change Continuous (fun p : ℝ × Vec d => φ.toFun (y + p.1 • (p.2 - y)) +
    p.1 * ∑ i, (p.2 i - y i) * φ.partialDeriv i (y + p.1 • (p.2 - y)))
  fun_prop

private theorem integrable_time_deriv {d : ℕ} {f : Vec d → ℝ}
    (hf : Integrable f) (hfc : HasCompactSupport f)
    (φ : WeakTestFunction (univ : Set (Vec d))) (y : Vec d) :
    Integrable (fun p : ℝ × Vec d => f p.2 *
      deriv (fun t => t * φ (dilationRay y p.2 t)) p.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  let g := fun p : ℝ × Vec d => deriv (fun t => t * φ (dilationRay y p.2 t)) p.1
  have hg : Continuous g := continuous_time_deriv φ y
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hfc).exists_bound_of_continuousOn
    hg.continuousOn
  have hdom : Integrable (fun p : ℝ × Vec d => (max B 0) * (1 * ‖f p.2‖)) (μ.prod volume) :=
    ((integrable_const (μ := μ) (1 : ℝ)).mul_prod hf.norm).const_mul _
  apply hdom.mono' ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd).mul hg.aestronglyMeasurable)
  have ht : ∀ᵐ p : ℝ × Vec d ∂(μ.prod volume), p.1 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ae_of_all _ fun _ => ht)
  filter_upwards [ht] with p hp
  change ‖f p.2 * g p‖ ≤ max B 0 * (1 * ‖f p.2‖)
  by_cases hz : p.2 ∈ tsupport f
  · rw [norm_mul, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB p ⟨Ioo_subset_Icc_self hp, hz⟩).trans
      (le_max_left _ _)) (norm_nonneg _)
  · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul, norm_zero, mul_zero, le_refl]

/-- Integration of the weak dual ray pairing gives the value pairing at time
one. The time-zero term vanishes through the explicit time factor. -/
theorem integral_time_sum_dualRayIntegrand_eq {d : ℕ}
    {J : Vec d → Vec d} (hJ : HasCompactSupport J)
    (hJi : ∀ i, Integrable (fun z => J z i)) (hdiv : is_solenoidal J)
    (φ : WeakTestFunction (univ : Set (Vec d))) (y : Vec d) (j : Fin d) :
    (∫ s in Ioo (0 : ℝ) 1, ∫ z, ∑ i, dualRayIntegrand φ J y z s i j) =
      ∫ z, J z j * φ z := by
  simp_rw [integral_sum_dualRayIntegrand_eq hJ hJi hdiv]
  have hJc : HasCompactSupport (fun z => J z j) :=
    hJ.comp_left (g := fun v : Vec d => v j) rfl
  rw [integral_integral_swap (integrable_time_deriv (hJi j) hJc φ y)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let g := fun t : ℝ => t * φ (dilationRay y z t)
  have hφ : ContDiff ℝ 1 φ.toFun := φ.contDiff.of_le (by simp)
  have hg : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 (fun t : ℝ => t * φ.toFun (y + t • (z - y)))
    fun_prop
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hg.differentiable one_ne_zero t)
    ((hg.continuous_deriv (by simp)).intervalIntegrable 0 1)]
  simp only [g, one_mul, zero_mul, sub_zero, dilationRay, one_smul, add_sub_cancel]

end IsotropicDrift.Foundations.DeRham
