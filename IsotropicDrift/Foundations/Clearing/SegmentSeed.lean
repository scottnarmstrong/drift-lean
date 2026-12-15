/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import PDEFoundation.Sobolev.W1p.Basic
import IsotropicDrift.Foundations.Clearing.SegmentYoung
import IsotropicDrift.Foundations.Bogovskii.RoundKernel
import PDEFoundation.PDE.DirichletGradientConvergence
import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The segment current before removal in clearing, part (ii) -/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open PDE Bogovskii DeRham

variable {d : ℕ}

private theorem ray_mem_segment {x y : Vec d} {v : ℝ} (hv : 0 < v) :
    x ∈ segment ℝ y (x + v • (x - y)) := by
  rw [segment_eq_image]
  have hv₁ : 0 < 1 + v := by positivity
  refine ⟨(1 + v)⁻¹, ⟨inv_nonneg.mpr hv₁.le, (inv_le_one₀ hv₁).mpr (by linarith)⟩, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem kernel_eq_zero_of_no_segment {ψ : Vec d → ℝ} {x y : Vec d}
    (hx : ∀ a ∈ Function.support ψ, x ∉ segment ℝ y a) :
    bogovskiiKernel ψ x y = 0 := by
  unfold bogovskiiKernel
  have he : (∫ v in Ioi (0 : ℝ), (1 + v) ^ (d - 1) * ψ (x + v • (x - y))) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
    · exact integral_zero _ _
    intro v hv
    have ha := Function.notMem_support.mp fun h => hx _ h (ray_mem_segment hv)
    simp only [ha, mul_zero]
  rw [he, zero_smul]

private theorem measurable_seed_kernel {ψ : Vec d → ℝ} (hψ : Continuous ψ) :
    Measurable (fun w : Vec d × Vec d => bogovskiiKernel ψ w.1 w.2) := by
  let F : (Vec d × Vec d) × ℝ → ℝ := fun w =>
    (1 + w.2) ^ (d - 1) * ψ (w.1.1 + w.2 • (w.1.1 - w.1.2))
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.smul (measurable_fst.sub measurable_snd)

private theorem seed_kernel_bound {k : ℕ} {ψ : Vec (k + 2) → ℝ} (hψ : Continuous ψ)
    {c x y : Vec (k + 2)} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hψB : Function.support ψ ⊆ euclideanBall c R)
    (hψBound : ∀ a, |ψ a| ≤ M / R ^ (k + 2)) (hy : y ∈ euclideanBall c R)
    (hsep : ∀ a ∈ Function.support ψ, vecEuclideanNorm (a - y) < R) :
    vecEuclideanNorm (bogovskiiKernel ψ x y) ≤ 2 * 4 ^ (k + 1) * M *
      (euclideanBall (0 : Vec (k + 2)) R).indicator (rieszKernelOne (k + 2)) (x - y) := by
  have hψzero : ∀ a ∉ euclideanBall c R, ψ a = 0 :=
    fun a ha => Function.notMem_support.mp fun hm => ha (hψB hm)
  by_cases hxz : x = y
  · subst x
    rw [show bogovskiiKernel ψ y y = 0 by simp [bogovskiiKernel]]
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (show 0 ≤ (2 : ℝ) * 4 ^ (k + 1) * M by positivity)
        (indicator_nonneg (fun a _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg a) _) _)
  by_cases hxB : x ∈ euclideanBall c R
  · by_cases hxR : x - y ∈ euclideanBall (0 : Vec (k + 2)) R
    · rw [indicator_of_mem hxR]
      have h := vecEuclideanNorm_bogovskiiKernel_le hψ hR hψzero hψBound hxB hy hxz
      refine h.trans_eq ?_
      rw [div_eq_mul_inv, rieszKernelOne,
        show 1 - ((k + 2 : ℕ) : ℝ) = -(↑(k + 1) : ℝ) by push_cast; ring,
        Real.rpow_neg (vecEuclideanNorm_nonneg _), Real.rpow_natCast]
    · have hz : bogovskiiKernel ψ x y = 0 := kernel_eq_zero_of_no_segment fun a ha hseg =>
        hxR ((isOpenBoundedConvexDomain_euclideanBall (0 : Vec (k + 2)) hR).convex.segment_subset
          (center_mem_euclideanBall _ hR)
          ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr (by simpa only [sub_zero] using hsep a ha))
          (by
            rw [segment_eq_image] at hseg ⊢
            obtain ⟨t, ht, rfl⟩ := hseg
            refine ⟨t, ht, ?_⟩
            ext i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
            ring))
      simp [hz, indicator_of_notMem hxR, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  · have hz : bogovskiiKernel ψ x y = 0 := kernel_eq_zero_of_no_segment fun a ha hs =>
      hxB ((isOpenBoundedConvexDomain_euclideanBall c hR).convex.segment_subset hy (hψB ha) hs)
    rw [hz, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (by positivity) (indicator_nonneg
      (fun a _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg a) _) _)

/-- The analytic seed in Section 8. The pointwise geometry
of the two supports specifies an enclosing ball, the distance between the
supports, and the set missed by their joining segments. In the application
the radius here is 8√d times the radius of the source ball, and the density
bound M is dimensional. The joining-segment support also gives the
smaller initial set in Section 8. The current has the sign of the paper's pairing. -/
theorem exists_clearing_segment_seed (hd : 3 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (c : Vec d) {R : ℝ}, 0 < R →
      ∀ (A F : Set (Vec d)), MeasurableSet A → A ⊆ euclideanBall c R →
      ∀ (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Function.support ψ ⊆ euclideanBall c R → (∫ a, ψ a) = 1 →
        (∀ a, |ψ a| ≤ M / R ^ d) →
        (∀ y ∈ A, ∀ a ∈ Function.support ψ, vecEuclideanNorm (a - y) < R) →
        (∀ y ∈ A, ∀ a ∈ Function.support ψ, Disjoint (segment ℝ y a) F) →
      ∀ f : Vec d → ℝ, MemLp f 3 volume → (∫ y, f y) = 0 → Function.support f ⊆ A →
        ∃ G : Vec d → Vec d, Function.support G ⊆ euclideanBall c R \ F ∧
          (∀ x ∈ Function.support G, ∃ y ∈ A, ∃ a ∈ Function.support ψ, x ∈ segment ℝ y a) ∧
          has_divergence G (-f) ∧
          GradMemLpOn univ (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) G ∧
          eLpNorm (fun x => vecEuclideanNorm (G x))
            (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) volume ≤
            C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) * eLpNorm f 3 volume := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨C, hC, hYoung⟩ := exists_segment_seed_young (d := k + 2) (by omega)
    (2 * 4 ^ (k + 1) * M) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro c R hR A F hAm hAB ψ hψ hψc hψB hψ₁ hψBound hsep havoid f hf hf₀ hfA
  let B := euclideanBall c R
  let f' := A.indicator (hf.aemeasurable.mk f)
  have hfm : Measurable f' := hf.aemeasurable.measurable_mk.indicator hAm
  have he : f =ᵐ[volume] f' := by
    filter_upwards [hf.aemeasurable.ae_eq_mk] with y hy
    by_cases hyA : y ∈ A
    · exact hy.trans (indicator_of_mem hyA _).symm
    · rw [show f' y = 0 from indicator_of_notMem hyA _, Function.notMem_support.mp (fun hs => hyA (hfA hs))]
  have hf' : MemLp f' 3 volume := hf.ae_eq he
  have hfs : Function.support f' ⊆ A := support_indicator_subset
  have hfc : HasCompactSupport f' :=
    (Metric.isBounded_ball.subset (euclideanBall_subset_supBall hR)).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport f') (closure_mono (hfs.trans hAB))
  have hfi : Integrable f' := by
    let _ : IsFiniteMeasure (volumeOn B) :=
      isFiniteMeasure_restrict.mpr (volume_euclideanBall_ne_top c hR.le)
    have hi := (hf'.restrict B).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    have hh := (integrable_indicator_iff (measurableSet_euclideanBall c R)).mpr hi
    have hEq : B.indicator f' = f' := indicator_eq_self.mpr (hfs.trans hAB)
    rwa [hEq] at hh
  have hf₀' : ∫ y, f' y = 0 := (integral_congr_ae he.symm).trans hf₀
  let K (x y : Vec (k + 2)) := A.indicator (bogovskiiKernel ψ x) y
  have hKm : Measurable (fun w : Vec (k + 2) × Vec (k + 2) => K w.1 w.2) :=
    (measurable_seed_kernel hψ.continuous).indicator (measurable_snd hAm)
  have hKbd (x y : Vec (k + 2)) : vecEuclideanNorm (K x y) ≤ 2 * 4 ^ (k + 1) * M *
      (euclideanBall 0 R).indicator (rieszKernelOne (k + 2)) (x - y) := by
    by_cases hy : y ∈ A
    · rw [show K x y = bogovskiiKernel ψ x y from indicator_of_mem hy _]
      exact seed_kernel_bound hψ.continuous hR hM hψB hψBound (hAB hy) (hsep y hy)
    · rw [show K x y = 0 from indicator_of_notMem hy _, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (by positivity) (indicator_nonneg
        (fun a _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg a) _) _)
  obtain ⟨hInt, hLp, hNorm⟩ := hYoung R hR K hKm hKbd f' hfm hf'
  let G := -bogovskiiCurrent ψ f'
  have hmul (x y : Vec (k + 2)) (i : Fin (k + 2)) :
      f' y * K x y i = bogovskiiKernel ψ x y i * f' y := by
    by_cases hy : y ∈ A
    · rw [show K x y = bogovskiiKernel ψ x y from indicator_of_mem hy _, mul_comm]
    · rw [Function.notMem_support.mp (fun hs => hy (hfs hs)), zero_mul, mul_zero]
  have hRep : ∀ᵐ x ∂volume, (∫ y, f' y • (K x y).toHilbertVec).toVec = -G x := by
    filter_upwards [hInt] with x hx
    ext i
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (k + 2) => ℝ) i)
        (∫ y, f' y • (K x y).toHilbertVec) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hx]
    change (∫ y, f' y * K x y i) = - -(bogovskiiCurrent ψ f' x i)
    rw [neg_neg]
    exact integral_congr_ae (ae_of_all _ fun y => hmul x y i)
  have hNormEq : (fun x => vecEuclideanNorm ((∫ y, f' y • (K x y).toHilbertVec).toVec))
      =ᵐ[volume] fun x => vecEuclideanNorm (G x) := by
    filter_upwards [hRep] with x hx
    rw [hx, vecEuclideanNorm_neg]
  have hGt := hLp.ae_eq hNormEq
  have hSegments (x : Vec (k + 2)) (hx : x ∈ Function.support G) :
      ∃ y ∈ A, ∃ a ∈ Function.support ψ, x ∈ segment ℝ y a := by
    by_contra! hOutside
    apply Function.mem_support.mp hx
    ext i
    change -(∫ y, bogovskiiKernel ψ x y i * f' y) = 0
    rw [integral_congr_ae (g := fun _ => 0) (ae_of_all _ fun y => ?_), integral_zero, neg_zero]
    by_cases hy : y ∈ A
    · rw [kernel_eq_zero_of_no_segment (hOutside y hy), Pi.zero_apply, zero_mul]
    · rw [Function.notMem_support.mp (fun hs => hy (hfs hs)), mul_zero]
  refine ⟨G, ?_, hSegments, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, a, ha, hseg⟩ := hSegments x hx
    exact ⟨(isOpenBoundedConvexDomain_euclideanBall c hR).convex.segment_subset (hAB hy) (hψB ha) hseg,
      fun hxF => (Set.disjoint_left.mp (havoid y hy a ha)) hseg hxF⟩
  · have hdiv := has_divergence_bogovskiiCurrent (by omega) hψ.continuous hψc hψ₁ hfi hfm hfc hf₀'
    intro φ
    have h := hdiv φ
    simp only [G, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, integral_neg, neg_neg]
    rw [h, neg_neg]
    exact integral_congr_ae (he.symm.mul Filter.EventuallyEq.rfl)
  · intro i
    have hm : Measurable (fun x => G x i) := by
      have h : Measurable (fun w : Vec (k + 2) × Vec (k + 2) =>
          bogovskiiKernel ψ w.1 w.2 i * f' w.2) :=
        ((measurable_pi_apply i).comp (measurable_seed_kernel hψ.continuous)).mul (hfm.comp measurable_snd)
      exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg
    change MemLp (fun x => G x i) _ (volume.restrict univ)
    rw [Measure.restrict_univ]
    exact hGt.of_le hm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact abs_apply_le_vecEuclideanNorm _ _)
  · rwa [← eLpNorm_congr_ae hNormEq, eLpNorm_congr_ae he]

end IsotropicDrift.Foundations.Clearing
