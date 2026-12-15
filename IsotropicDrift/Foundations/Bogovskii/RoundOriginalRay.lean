/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundSkewOperator
public import IsotropicDrift.Foundations.Bogovskii.RaySpatialIntegrability
import IsotropicDrift.Foundations.Bogovskii.RayEvaluation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The centre-first expression for the round skew homotopy

Section 2 of an earlier version and Section 4 of an earlier version.
Absolute integrability permits both exchanges of the centre, source,
and time integrals.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The spatial source integrand integrated in the original time
variable is exactly the kernel entry. -/
theorem integral_skewSourceIntegrand {d : ℕ} (hd : 2 ≤ d) (θ : Vec d → ℝ) (J : Vec d → Vec d)
    (x z : Vec d) (i j : Fin d) :
    (∫ t in Ioi (1 : ℝ), skewSourceIntegrand θ J x z i j t) =
      roundHomotopyKernel θ x z i * J z j - roundHomotopyKernel θ x z j * J z i := by
  simp only [skewSourceIntegrand, integral_mul_const]
  have h : (∫ t in Ioi (1 : ℝ), skewTimeDensity θ x z t) = DeRham.rayWeight θ x z :=
    (DeRham.rayWeight_eq_integral_ray_time hd θ x z).symm
  rw [h]
  change DeRham.rayWeight θ x z * _ =
    (DeRham.rayWeight θ x z • (x - z)) i * J z j - (DeRham.rayWeight θ x z • (x - z)) j * J z i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The exact centre-first ray formula holds for measurable input
and a nonnegative smooth interior density. The rough Sobolev
representative is the same pointwise kernel. -/
theorem roundHomotopy_eq_integral_originalRay {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c x : Vec d} {R : ℝ} (hR : 0 < R) (hx : x ∈ euclideanBall c R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) (hθ₀ : ∀ y, 0 ≤ θ y)
    {J : Vec d → Vec d} (hJ : Measurable J)
    (hJp : ∀ k : Fin d, MemLp (fun z => J z k) (ENNReal.ofReal q) (volumeOn (euclideanBall c R)))
    (i j : Fin d) :
    roundHomotopy c R θ J x i j =
      -∫ y, θ y * ∫ t in Ioi (1 : ℝ),
        DeRham.skewRayIntegrand ((euclideanBall c R).indicator J) y t x i j := by
  let U := euclideanBall c R
  let F := U.indicator J
  let μ := volume.restrict (Ioi (1 : ℝ))
  let A (w : ℝ × Vec d) := skewCentreIntegrand θ F x w.2 i j w.1
  let B (w : ℝ × Vec d) := skewSourceIntegrand θ F x w.2 i j w.1
  let e (z : Vec d) := roundHomotopyKernel θ x z i * F z j - roundHomotopyKernel θ x z j * F z i
  have hF : Measurable F := hJ.indicator (measurableSet_euclideanBall c R)
  have hθm : Measurable θ := hθ.continuous.measurable
  have hAm : Measurable A := by unfold A skewCentreIntegrand DeRham.skewRayIntegrand DeRham.dilationRay; fun_prop
  have hBm : Measurable B := by unfold B skewSourceIntegrand skewTimeDensity; fun_prop
  have hθz (y : Vec d) (hy : y ∉ U) : θ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hθs h))
  have hIe : Integrable e := by
    obtain ⟨_, _, hi⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs i
    obtain ⟨_, _, hj⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs j
    have h : e = U.indicator (fun z => roundHomotopyKernel θ x z i * J z j -
        roundHomotopyKernel θ x z j * J z i) := by
      funext z
      by_cases hz : z ∈ U <;> simp [F, e, hz]
    rw [h]
    exact ((hi x hx (hJp j)).1.sub (hj x hx (hJp i)).1).integrable_indicator
      (measurableSet_euclideanBall c R)
  have hB : Integrable B (μ.prod volume) := by
    apply (integrable_prod_iff' hBm.aestronglyMeasurable).mpr
    constructor
    · let k : Fin d := ⟨0, by omega⟩
      let : Nontrivial (Vec d) := ⟨⟨0, basisVec k, fun h => by
        have he := congrFun h k
        simp only [Pi.zero_apply, basisVec_apply, eq_self, ite_true, zero_ne_one] at he⟩⟩
      have hn : ∀ᵐ z : Vec d ∂volume, z ≠ x := by
        rw [ae_iff]
        have hn' : {z : Vec d | ¬z ≠ x} = {x} := by ext z; simp
        rw [hn', measure_singleton]
      filter_upwards [hn] with z hz
      change Integrable (fun t => skewTimeDensity θ x z t *
        ((x i - z i) * F z j - (x j - z j) * F z i)) μ
      exact (integrableOn_skewTimeDensity hd hθ.continuous hR hθz hz.symm).mul_const _
    · apply hIe.norm.congr
      filter_upwards with z
      have hnon : ∀ᵐ t ∂μ, 0 ≤ skewTimeDensity θ x z t := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans ht.le) _)
          (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr ht.le) _))) (hθ₀ _)
      let a := (x i - z i) * F z j - (x j - z j) * F z i
      have hS : (∫ t in Ioi (1 : ℝ), skewTimeDensity θ x z t) * a = e z := by
        rw [← integral_mul_const]
        exact integral_skewSourceIntegrand hd θ F x z i j
      change ‖e z‖ = ∫ t, ‖skewTimeDensity θ x z t * a‖ ∂μ
      rw [← hS, norm_mul, Real.norm_of_nonneg (integral_nonneg_of_ae hnon), ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hnon] with t ht
      rw [norm_mul, Real.norm_of_nonneg ht]
  have hA : Integrable A (μ.prod volume) := by
    apply (integrable_prod_iff hAm.aestronglyMeasurable).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [hB.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioi] with t h ht
      exact integrable_skewCentreIntegrand θ F x i j ht h
    · apply ((integrable_prod_iff hBm.aestronglyMeasurable).mp hB).2.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      simpa only [A, B, Real.norm_eq_abs] using (integral_abs_skewCentreIntegrand θ F x i j ht).symm
  have he : roundHomotopy c R θ J x i j = ∫ z, e z := by
    rw [roundHomotopy_eq_skewHomotopy_indicator]
    rfl
  calc
    _ = ∫ z, e z := he
    _ = ∫ z, ∫ t, B (t, z) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => (integral_skewSourceIntegrand hd θ F x z i j).symm
    _ = ∫ t, (∫ z, B (t, z)) ∂μ := (integral_integral_swap hB).symm
    _ = ∫ t, (∫ y, A (t, y)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      simpa only [A, B, skewCentreIntegrand, skewSourceIntegrand, skewTimeDensity, mul_assoc, integral_const_mul] using
        (DeRham.integral_skewRayIntegrand_centre_change θ F x ht i j).symm
    _ = ∫ y, ∫ t, A (t, y) ∂μ := integral_integral_swap hA
    _ = _ := by simp only [A, skewCentreIntegrand, integral_neg, integral_const_mul, μ, F, U]


/-- With literal zero extension the centre-first formula agrees
with the pointwise kernel also at boundary and exterior points. -/
theorem roundHomotopy_eq_integral_originalRay_ambient {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) (hθ₀ : ∀ y, 0 ≤ θ y)
    {J : Vec d → Vec d} (hJ : Measurable J)
    (hJp : ∀ k : Fin d, MemLp (fun z => J z k) (ENNReal.ofReal q) (volumeOn (euclideanBall c R)))
    (x : Vec d) (i j : Fin d) :
    roundHomotopy c R θ J x i j =
      -∫ y, θ y * ∫ t in Ioi (1 : ℝ),
        DeRham.skewRayIntegrand ((euclideanBall c R).indicator J) y t x i j := by
  by_cases hx : x ∈ euclideanBall c R
  · exact roundHomotopy_eq_integral_originalRay hd hq hR hx hθ hθc hθs hθ₀ hJ hJp i j
  have hθz (y : Vec d) (hy : y ∉ euclideanBall c R) : θ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hθs h))
  rw [roundHomotopy_eq_zero_of_notMem_ball hR hθz hx]
  have h (y : Vec d) (hy : y ∈ euclideanBall c R) (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      DeRham.dilationRay y x t ∉ euclideanBall c R := by
    intro hz
    have hr : 0 < t - 1 := sub_pos.mpr ht
    have he : x + (t - 1)⁻¹ • (x - DeRham.dilationRay y x t) = y := by
      ext k
      simp only [DeRham.dilationRay, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hr.ne']
      ring
    have hs := DeRham.mem_segment_ray x (DeRham.dilationRay y x t) (inv_nonneg.mpr hr.le)
    rw [he] at hs
    exact hx ((convex_euclideanBall c R).segment_subset hy hz hs)
  have hz : (∫ y, θ y * ∫ t in Ioi (1 : ℝ),
      DeRham.skewRayIntegrand ((euclideanBall c R).indicator J) y t x i j) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with y
    by_cases hy : y ∈ euclideanBall c R
    · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
      · simp only [integral_zero, mul_zero, Pi.zero_apply]
      · intro t ht
        simp only [DeRham.skewRayIntegrand, indicator_of_notMem (h y hy t ht), Pi.zero_apply,
          mul_zero, sub_zero]
    · simp only [hθz y hy, zero_mul, Pi.zero_apply]
  simp only [hz, neg_zero, Matrix.zero_apply]

end IsotropicDrift.Foundations.Bogovskii
