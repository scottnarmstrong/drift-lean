/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayValueLimit
import Mathlib.MeasureTheory.Group.Integral

/-!
# A pointwise tail estimate for the finite-ray approximation

For the continuous representative in Section 4 of an earlier version, a large source-ray
time forces small observation-source separation. Its tail is therefore
controlled by a shrinking part of the order-one kernel.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem rayValueIntegrand_eq_zero_of_notMem_enclosing_ball {d : ℕ}
    {θ f : Vec d → ℝ} {c x z : Vec d} {R : ℝ}
    (hθB : Function.support θ ⊆ euclideanBall c R)
    (hfB : Function.support f ⊆ euclideanBall c R)
    (hxz : x ∉ euclideanBall c R ∨ z ∉ euclideanBall c R)
    (i : Fin d) {v : ℝ} (hv : 0 ≤ v) :
    rayValueIntegrand θ f i x z v = 0 := by
  by_cases hz : z ∈ Function.support f
  · have hx : x ∉ euclideanBall c R := hxz.resolve_right (by simpa only [not_not] using hfB hz)
    have hy : x + v • (x - z) ∉ Function.support θ := fun hy =>
      hx ((convex_euclideanBall c R).segment_subset (hθB hy) (hfB hz) (mem_segment_ray x z hv))
    simp only [rayValueIntegrand, Function.notMem_support.mp hy, mul_zero, zero_mul]
  · simp only [rayValueIntegrand, Function.notMem_support.mp hz, mul_zero]

/-- A tail integral is controlled by the order-one majorant on the
ball of radius proportional to the reciprocal cutoff time. -/
theorem integral_abs_rayValueTail_le {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) {c : Vec d} {R M V : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hV : 0 < V)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ x, |θ x| ≤ M)
    (hfB : Function.support f ⊆ euclideanBall c R) (x z : Vec d) (i : Fin d) :
    (∫ v in Ioi V, |rayValueIntegrand θ f i x z v|) ≤
      (M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)) *
        ((euclideanBall 0 (4 * R / V)).indicator (truncatedRayMajorant (3 * R))) (x - z) *
        |f z| := by
  by_cases hsmall : x - z ∈ euclideanBall 0 (4 * R / V)
  · rw [indicator_of_mem hsmall]
    have hI := (integrableOn_rayValueIntegrand (f := f) hθ hR hθB (x := x) (z := z) i).abs
    exact (setIntegral_mono_set hI (ae_of_all _ fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hv => hV.trans hv : Ioi V ≤ᵐ[volume] Ioi (0 : ℝ))).trans
      (integral_abs_rayValueIntegrand_le hd hR hM hθB hθM hfB x z i)
  · have hz : (∫ v in Ioi V, |rayValueIntegrand θ f i x z v|) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      have hv₀ : 0 ≤ v := (hV.trans hv).le
      by_cases hxz : x ∈ euclideanBall c R ∧ z ∈ euclideanBall c R
      · have hrad : 0 < 4 * R / V := by positivity
        have hρ : 4 * R / V ≤ vecEuclideanNorm (x - z) :=
          le_of_not_gt fun h => hsmall ((mem_euclideanBall_iff_vecEuclideanNorm_lt hrad).2
            (by simpa only [sub_zero] using h))
        have hρpos : 0 < vecEuclideanNorm (x - z) := hrad.trans_le hρ
        have hne : x ≠ z := sub_ne_zero.mp (vecEuclideanNorm_pos_iff.mp hρpos)
        have hl : 2 * R / vecEuclideanNorm (x - z) < V := by
          apply (div_lt_iff₀ hρpos).2
          have hh := (div_le_iff₀ hV).mp hρ
          linarith only [hh, hR]
        rw [rayValueIntegrand, ray_density_zero_of_lt hR hxz.1 hθB hne (hl.trans hv),
          mul_zero, zero_mul, zero_mul, abs_zero]
      · exact congrArg abs (rayValueIntegrand_eq_zero_of_notMem_enclosing_ball hθB hfB
          (not_and_or.mp hxz) i hv₀) |>.trans abs_zero
    rw [hz, indicator_of_notMem hsmall, mul_zero, zero_mul]


/-- The full scalar kernel section is integrable whenever the order-one
convolution majorant is integrable at the observation point. -/
theorem integrable_rayComponent_section_of_majorant {d : ℕ} (hd : 2 ≤ d)
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hf : Integrable f) {c : Vec d} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ x, |θ x| ≤ M)
    (hfB : Function.support f ⊆ euclideanBall c R) (i : Fin d) (x : Vec d)
    (hDom : Integrable (fun z => truncatedRayMajorant (3 * R) (x - z) * |f z|)) :
    Integrable (fun z => rayKernel θ x z i * f z) := by
  let A := M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)
  apply (hDom.const_mul A).mono'
  · exact (((measurable_rayKernel_apply hθ.measurable i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, ← integral_rayValueIntegrand]
      exact abs_integral_le_integral_abs.trans
        ((integral_abs_rayValueIntegrand_le hd hR hM hθB hθM hfB x z i).trans_eq (mul_assoc _ _ _))

/-- With both sections absolutely integrable, the error of finite
truncation is the integral of the time tail. -/
theorem rayComponent_sub_truncatedRayComponent_eq_tail {d : ℕ}
    {θ f : Vec d → ℝ} (hθ : Continuous θ) (hf : Integrable f)
    {K : Set (Vec d)} (hK : IsCompact K) (hf₀ : ∀ z ∉ K, f z = 0)
    {c : Vec d} {R M V : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hV : 0 < V) (hd : 2 ≤ d)
    (hθB : Function.support θ ⊆ euclideanBall c R) (hθM : ∀ x, |θ x| ≤ M)
    (hfB : Function.support f ⊆ euclideanBall c R) (i : Fin d) (x : Vec d)
    (hDom : Integrable (fun z => truncatedRayMajorant (3 * R) (x - z) * |f z|)) :
    rayComponent θ f i x - truncatedRayComponent θ f K V i x =
      ∫ z, ∫ v in Ioi V, rayValueIntegrand θ f i x z v := by
  let A := M * (2 * R) ^ 2 * (4 * R) ^ (d - 2)
  let F (z : Vec d) := ∫ v in Ioi (0 : ℝ), rayValueIntegrand θ f i x z v
  let G (z : Vec d) := ∫ v in Ioc 0 V, rayValueIntegrand θ f i x z v
  have hInt (z : Vec d) := integrableOn_rayValueIntegrand (f := f) hθ hR hθB (x := x) (z := z) i
  have hfF : Integrable F := by
    simpa only [F, integral_rayValueIntegrand] using
      integrable_rayComponent_section_of_majorant hd hθ hf hR hM hθB hθM hfB i x hDom
  have hfG : Integrable G := by
    apply (hDom.const_mul A).mono'
    · have hm : Measurable (fun p : Vec d × ℝ => rayValueIntegrand θ (fun _ => 1) i x p.1 p.2) := by
        unfold rayValueIntegrand
        fun_prop
      have hI : AEStronglyMeasurable (fun z => ∫ v in Ioc 0 V,
          rayValueIntegrand θ (fun _ => 1) i x z v) volume :=
        (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 V))).aestronglyMeasurable
      have h := hI.mul hf.aestronglyMeasurable
      change AEStronglyMeasurable (fun z => (∫ v in Ioc 0 V,
        rayValueIntegrand θ (fun _ => 1) i x z v) * f z) volume at h
      simpa only [G, rayValueIntegrand, mul_one, integral_mul_const] using h
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        refine abs_integral_le_integral_abs.trans ?_
        exact (setIntegral_mono_set (hInt z).abs (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall fun _ hv => hv.1 : Ioc (0 : ℝ) V ≤ᵐ[volume] Ioi 0)).trans
          ((integral_abs_rayValueIntegrand_le hd hR hM hθB hθM hfB x z i).trans_eq (mul_assoc _ _ _))
  have he : rayComponent θ f i x = ∫ z, F z := by simp only [F, integral_rayValueIntegrand, rayComponent, kernelIntegral]
  have hg : truncatedRayComponent θ f K V i x = ∫ z, G z := by
    rw [finite_eq_kernelIntegral hθ hf hK hf₀]
    simp only [G, kernelIntegral, finiteRayKernel, rayValueIntegrand, mul_one, integral_mul_const]
  rw [he, hg, ← integral_sub hfF hfG]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change F z - G z = ∫ v in Ioi V, rayValueIntegrand θ f i x z v
    have hsub : Ioc 0 V ⊆ Ioi (0 : ℝ) := fun _ hv => hv.1
    have hset : Ioi (0 : ℝ) \ Ioc 0 V = Ioi V := by
      ext t
      change (0 < t ∧ ¬(0 < t ∧ t ≤ V)) ↔ V < t
      constructor
      · exact fun h => lt_of_not_ge fun ht => h.2 ⟨h.1, ht⟩
      · exact fun h => ⟨hV.trans h, fun ht => h.not_ge ht.2⟩
    rw [← hset, setIntegral_sdiff measurableSet_Ioc (hInt z) hsub]

end IsotropicDrift.Foundations.DeRham
