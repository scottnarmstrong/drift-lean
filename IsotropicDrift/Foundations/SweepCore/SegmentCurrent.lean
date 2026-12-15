/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiValues
import IsotropicDrift.Foundations.Bogovskii.CurrentKernel

/-!
# Segment currents for rough densities

The current (v_\gamma) in Section 8 uses a bounded indicator density,
so the value estimate and divergence identity must apply to measurable
densities. The support follows from the existing segment-region theorem.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii DeRham

variable {d : ℕ}

/-- An order-one bound for the top-degree kernel with bounded density
supported on a ball. -/
theorem norm_bogovskiiKernel_le_of_bounded
    {θ : Vec d → ℝ} {c x z : Vec d} {R M : ℝ} (hR : 0 < R)
    (hθ : ∀ y, |θ y| ≤ M) (hθzero : ∀ y ∉ euclideanBall c R, θ y = 0)
    (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) (hne : x ≠ z) :
    vecEuclideanNorm (bogovskiiKernel θ x z) ≤
      (2 * R * (4 * R) ^ (d - 1) * M) / vecEuclideanNorm (x - z) ^ (d - 1) := by
  let q := vecEuclideanNorm (x - z)
  have hq : 0 < q := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hxR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
  have hzR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hz
  have hqR : q ≤ 2 * R := by
    have h := vecEuclideanNorm_add_le (x - c) (c - z)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c z] at h
    exact h.trans (by linarith only [hxR, hzR])
  let L := 2 * R / q
  have hL : 1 ≤ L := (le_div_iff₀ hq).2 (by simpa only [one_mul] using hqR)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let f : ℝ → ℝ := fun v => (1 + v) ^ (d - 1) * θ (x + v • (x - z))
  have hout (v : ℝ) (hv : L < v) : f v = 0 := by
    have hv₀ : 0 ≤ v := hL₀.trans hv.le
    have hfar : 2 * R < v * q := (div_lt_iff₀ hq).mp hv
    have hnot : x + v • (x - z) ∉ euclideanBall c R := by
      intro hy
      have hyR := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
      have h := vecEuclideanNorm_add_le (x + v • (x - z) - c) (-(x - c))
      rw [show x + v • (x - z) - c + -(x - c) = v • (x - z) by abel,
        vecEuclideanNorm_smul, abs_of_nonneg hv₀, vecEuclideanNorm_neg] at h
      change v * q ≤ _ at h
      linarith only [h, hfar, hyR, hxR]
    simp only [f, hθzero _ hnot, mul_zero]
  have hcut : (∫ v in Ioi (0 : ℝ), f v) = ∫ v in Ioc 0 L, f v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
    exact fun v hv => hout v (lt_of_not_ge (fun hv' => hv.2 ⟨hv.1, hv'⟩))
  let K := (2 * L) ^ (d - 1) * M
  have hfinite : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 L)) := by
    apply isFiniteMeasure_restrict.mpr
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hInt : |∫ v in Ioc (0 : ℝ) L, f v| ≤ K * L := by
    have h := norm_integral_le_of_norm_le_const
      (μ := (volume : Measure ℝ).restrict (Ioc 0 L)) (f := f) (C := K) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        dsimp [f, K]
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith only [hv.1]) _)]
        have h' : 1 + v ≤ 2 * L := by linarith only [hL, hv.2]
        exact mul_le_mul (pow_le_pow_left₀ (by linarith only [hv.1]) h' _) (hθ _)
          (abs_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hL₀] at h
    exact h
  have hLq : L * q = 2 * R := div_mul_cancel₀ _ hq.ne'
  have hK : K = (4 * R) ^ (d - 1) * M / q ^ (d - 1) := by
    dsimp [K, L]
    rw [show 2 * (2 * R / q) = 4 * R / q by ring, div_pow, div_mul_eq_mul_div]
  rw [bogovskiiKernel, vecEuclideanNorm_smul, hcut]
  calc
    _ ≤ K * L * q := mul_le_mul_of_nonneg_right hInt hq.le
    _ = _ := by rw [mul_assoc, hLq, hK]; ring

/-- The segment current kernel is jointly measurable for a Borel density. -/
theorem measurable_bogovskiiKernel_coordinate {θ : Vec d → ℝ}
    (hθ : Measurable θ) (i : Fin d) :
    Measurable (Function.uncurry (fun x z => bogovskiiKernel θ x z i)) := by
  have hw : Measurable (fun p : (Vec d × Vec d) × ℝ =>
      (1 + p.2) ^ (d - 1) * θ (p.1.1 + p.2 • (p.1.1 - p.1.2))) := by fun_prop
  have h := (hw.stronglyMeasurable.integral_prod_right' (ν :=
      volume.restrict (Ioi (0 : ℝ)))).measurable
  have hd : Measurable (fun p : Vec d × Vec d => p.1 i - p.2 i) := by fun_prop
  exact h.mul hd

/-- The segment current is a measurable field for measurable input functions. -/
theorem measurable_sweepSegmentCurrent {θ f : Vec d → ℝ}
    (hθ : Measurable θ) (hf : Measurable f) : Measurable (bogovskiiCurrent θ f) := by
  exact Measurable.of_eval fun i => measurable_kernelIntegral
      (measurable_bogovskiiKernel_coordinate hθ i) hf

/-- The segment correction is (L^p) for bounded measurable centre
densities, including the indicator density in Section 8. -/
theorem memLp_bogovskiiCurrent_of_bounded_density (hd : 2 ≤ d) {θ f : Vec d → ℝ}
    {c : Vec d} {R M p : ℝ} (hR : 0 < R) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, |θ y| ≤ M)
    (hθc : HasCompactSupport θ) (hθB : tsupport θ ⊆ euclideanBall c R)
    (hf : Integrable f) (hfc : HasCompactSupport f) (hfB : tsupport f ⊆ euclideanBall c R)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    ∀ i : Fin d, MemLp (fun x => bogovskiiCurrent θ f x i) (ENNReal.ofReal p) volume := by
  intro i
  let U := euclideanBall c R
  let A := 2 * R * (4 * R) ^ (d - 1) * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZero : ∀ y ∉ U, θ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport (fun ht => hy (hθB ht))
  have hm : Measurable (fun x => bogovskiiCurrent θ f x i) :=
    measurable_kernelIntegral_of_integrable (measurable_bogovskiiKernel_coordinate hθm i) hf
  have hG : Function.support (fun x => bogovskiiCurrent θ f x i) ⊆ U := by
    intro x hx
    have hx' : x ∈ Function.support (bogovskiiCurrent θ f) :=
      fun h => hx (congrFun h i)
    obtain ⟨y, hy, z, hz, hs⟩ :=
      tsupport_bogovskiiCurrent_subset hθc hfc.isCompact subset_rfl (subset_tsupport _ hx')
    exact (convex_euclideanBall c R).segment_subset (hθB hy) (hfB hz) hs
  have hsize (x : Vec d) (hx : x ∈ U) (z : Vec d) (hz : z ∈ U) (hne : x ≠ z) :
      |bogovskiiKernel θ x z i| ≤ A / vecEuclideanNorm (x - z) ^ (d - 1) :=
    (abs_apply_le_vecEuclideanNorm _ _).trans
      (norm_bogovskiiKernel_le_of_bounded hR hθ hZero hx hz hne)
  have hb := eLpNorm_kernelIntegral_le_of_order_one hd hR hA hp
    (measurable_bogovskiiKernel_coordinate hθm i) hsize hf ((subset_tsupport _).trans hfB)
  have hK : MemLp (truncatedRayMajorant (d := d) (3 * R)) 1 volume := by
    simpa only [ENNReal.ofReal_one] using memLp_truncatedRayMajorant (by omega : 0 < d)
      (r := 3 * R) (q := 1) (by positivity) zero_lt_one (by rw [mul_one]; linarith)
  rw [memLp_iff]
  rw [← eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hG]
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hK.eLpNorm_lt_top hfp.eLpNorm_lt_top))

private theorem integrable_mul_coordinate_of_compact {f : Vec d → ℝ}
    (hf : Integrable f) (hfc : HasCompactSupport f) (i : Fin d) :
    Integrable (fun x => f x * x i) := by
  obtain ⟨M, hM⟩ := hfc.isCompact.exists_bound_of_continuousOn (continuous_apply i).continuousOn
  have hfin : IntegrableOn (fun x => f x * x i) (tsupport f) :=
    hf.integrableOn.mul_bdd (continuous_apply i).aestronglyMeasurable
      ((ae_restrict_mem (isClosed_tsupport f).measurableSet).mono fun x hx => hM x hx)
  have he : (tsupport f).indicator (fun x => f x * x i) = fun x => f x * x i := by
    funext x
    by_cases hx : x ∈ tsupport f
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [← he]
  exact hfin.integrable_indicator (isClosed_tsupport f).measurableSet

/-- The ambient divergence identity for the segment current with a
measurable centre density (Section 8). -/
theorem has_divergence_bogovskiiCurrent_of_measurable_density (hd : 1 ≤ d)
    {θ f : Vec d → ℝ} (hθm : Measurable θ) (hθ : Integrable θ) (hθc : HasCompactSupport θ)
    (hθone : ∫ y, θ y = 1) (hfm : Measurable f) (hf : Integrable f)
    (hfc : HasCompactSupport f) (hfzero : ∫ z, f z = 0) :
    has_divergence (bogovskiiCurrent θ f) f := by
  intro φ
  change (∫ x, vecDot (bogovskiiCurrent θ f x) (classicalGradient φ x)) = _
  have h := integral_vecDot_bogovskiiKernel_classicalGradient_of_mean_zero hd hfm hf hθm hθ
    (integrable_mul_coordinate_of_compact hf hfc) (integrable_mul_coordinate_of_compact hθ hθc)
    hfzero hθone φ.contDiff φ.hasCompactSupport
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans h
  apply congrArg (fun v => vecDot v (classicalGradient φ x))
  funext i
  change (∫ z, bogovskiiKernel θ x z i * f z) = ∫ z, f z * bogovskiiKernel θ x z i
  simp only [mul_comm]

end IsotropicDrift.Foundations.SweepCore
