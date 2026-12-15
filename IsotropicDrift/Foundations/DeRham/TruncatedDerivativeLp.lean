/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayRemainderLp
public import IsotropicDrift.Foundations.DeRham.ScaleKernelLp

/-!
# Uniform derivative bounds for the truncated homotopy

This is the uniform finite-ray estimate needed for the skew-potential construction.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE BoxIntegral

/-- The two fixed profiles of the principal part are smooth, compactly
supported, and have integral zero. -/
theorem rayDerivative_profiles {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i k : Fin d) :
    (ContDiff ℝ (⊤ : ℕ∞) (fun y => displacementDerivativeProfile θ 0 y i k) ∧
      HasCompactSupport (fun y => displacementDerivativeProfile θ 0 y i k) ∧
      (∫ y, displacementDerivativeProfile θ 0 y i k) = 0) ∧
    (ContDiff ℝ (⊤ : ℕ∞) (rayDensityDerivative θ k) ∧
      HasCompactSupport (rayDensityDerivative θ k) ∧
      (∫ y, rayDensityDerivative θ k y) = 0) := by
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hcoord (F : Vec d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
      ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ F y (basisVec k)) :=
    (hF.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  let F : Vec d → ℝ := fun y => (y i - (0 : Vec d) i) * θ y
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by dsimp only [F]; fun_prop
  refine ⟨⟨?_, ?_, integral_displacementDerivativeProfile_eq_zero hθ₁ hθc 0 i k⟩,
    ⟨hcoord θ hθ, hθc.fderiv_apply ℝ (basisVec k), integral_fderiv_basisVec_eq_zero hθ₁ hθc k⟩⟩
  · simp_rw [displacementDerivativeProfile_eq_fderiv (hθ₁.differentiable one_ne_zero)]
    exact hcoord F hF
  · simp_rw [displacementDerivativeProfile_eq_fderiv (hθ₁.differentiable one_ne_zero)]
    exact (show HasCompactSupport F from hθc.mul_left).fderiv_apply ℝ (basisVec k)

private theorem exists_enclosing_box {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 < R) :
    ∃ (I : Box (Fin d)) (L : ℝ), 0 < L ∧ euclideanBall c R ⊆ (I : Set (Vec d)) ∧
      (∀ i, I.upper i - I.lower i = 2 * R) ∧
      ∀ x ∈ (I : Set (Vec d)), vecEuclideanNorm x ≤ L := by
  let I : Box (Fin d) := ⟨fun i => c i - R, fun i => c i + R, fun i => by linarith⟩
  obtain ⟨L, hL⟩ := I.isCompact_Icc.exists_bound_of_continuousOn continuous_vecEuclideanNorm.continuousOn
  refine ⟨I, max L 1, zero_lt_one.trans_le (le_max_right _ _), ?_, ?_, ?_⟩
  · intro x hx i
    have h := (abs_apply_le_vecEuclideanNorm (x - c) i).trans_lt
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx)
    change |x i - c i| < R at h
    change c i - R < x i ∧ x i ≤ c i + R
    have h' := abs_lt.mp h
    exact ⟨by linarith, by linarith⟩
  · intro i
    change c i + R - (c i - R) = 2 * R
    ring
  · intro x hx
    have h := hL x (Box.coe_subset_Icc hx)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)] at h
    exact h.trans (le_max_left _ _)

/-- The finite-ray derivative is uniformly bounded in (L^p) on the enclosing
ball for all finite (p ge 2). Its constant is independent of the
truncation, source support, and source function. -/
theorem exists_uniform_eLpNorm_fderiv_truncatedRayComponent_le {d : ℕ} (hd : 2 ≤ d)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hθB : tsupport θ ⊆ euclideanBall c R)
    {p : ℝ} (hp : 2 ≤ p) (i k : Fin d) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Vec d → ℝ}, Measurable f → Integrable f → MemLp f (ENNReal.ofReal p) volume →
      ∀ {K : Set (Vec d)}, IsCompact K → (∀ z ∉ K, f z = 0) →
        Function.support f ⊆ euclideanBall c R → ∀ {V : ℝ}, 1 ≤ V →
        eLpNorm (fun x => fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k))
            (ENNReal.ofReal p) (volume.restrict (euclideanBall c R)) ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  obtain ⟨I, L, hL, hBI, hwidth, hI⟩ := exists_enclosing_box c hR
  obtain ⟨⟨hg, hgc, hg₀⟩, hk, hkc, hk₀⟩ := rayDerivative_profiles hθ hθc i k
  obtain ⟨A, hA, hpA⟩ := exists_uniform_eLpNorm_affineScaleKernel_le (by omega) _
    hwidth hL hI hg hgc hg₀ hp
  obtain ⟨D, hD, hpD⟩ := exists_uniform_eLpNorm_affineScaleKernel_le (by omega) _
    hwidth hL hI hk hkc hk₀ hp
  obtain ⟨C₁, C₂, hC₁, hC₂, hrem⟩ := exists_uniform_eLpNorm_rayRemainders_le hd hθ₁ hθc hR hθB i k
  let S : ℝ := |c i| + R
  let μ := (volume : Measure (Vec d)).restrict (euclideanBall c R)
  let q := ENNReal.ofReal p
  have hp₁ : 1 ≤ p := by linarith
  have hq : 1 ≤ q := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁
  refine ⟨C₁ + C₂ + (A + ENNReal.ofReal S * D), by finiteness, ?_⟩
  intro f hfm hfI hfP K hK hf0 hfB V hV
  let b₁ := kernelIntegral (lowerDisplacementRayKernel θ V i k) f
  let b₂ := kernelIntegral (basePointRayKernel θ V i k) f
  let g := kernelIntegral (affineScaleKernel V⁻¹ (fun y => displacementDerivativeProfile θ 0 y i k)) f
  let w := kernelIntegral (affineScaleKernel V⁻¹ (rayDensityDerivative θ k)) f
  have hfI₀ (x : Vec d) (hx : x ∉ (I : Set (Vec d))) : f x = 0 :=
    Function.notMem_support.mp (fun h => hx (hBI (hfB h)))
  have hμI : μ ≤ volume.restrict (I : Set (Vec d)) := Measure.restrict_mono hBI le_rfl
  have hε : 0 < V⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hV)
  have hwm := (measurable_kernelIntegral_of_integrable
    (K := affineScaleKernel V⁻¹ (rayDensityDerivative θ k))
    (measurable_affineScaleKernel hk.continuous.measurable) hfI)
  have hmulm : Measurable (fun x => x i * w x) := (measurable_pi_apply i).mul hwm
  have hb := hrem hp₁ hfI hfB V
  have hgLp := (eLpNorm_mono_measure g hμI).trans (hpA hε hfI hfI₀ hfP)
  have hwLp := (eLpNorm_mono_measure w hμI).trans (hpD hε hfI hfI₀ hfP)
  have hmul : eLpNorm (fun x => x i * w x) q μ ≤
      ENNReal.ofReal S * (D * eLpNorm f q volume) := by
    apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmulm.aestronglyMeasurable ?_ q).trans
      (mul_le_mul_right hwLp _)
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
    have hcoord := (abs_apply_le_vecEuclideanNorm (x - c) i).trans_lt
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx)
    change |x i - c i| < R at hcoord
    have hxi : |x i| ≤ S := by
      calc
        |x i| = |c i + (x i - c i)| := by congr 1; ring
        _ ≤ |c i| + |x i - c i| := abs_add_le _ _
        _ ≤ S := add_le_add_right hcoord.le _
    simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hxi (abs_nonneg (w x))
  have he : (fun x => fderiv ℝ (truncatedRayComponent θ f K V i) x (basisVec k)) =
      (b₁ + b₂) + (g - fun x => x i * w x) := by
    funext x
    exact fderiv_truncatedRayComponent_split hd hθ hθc hfm hfI hK hf0 hV i k x
  rw [he]
  calc
    _ ≤ eLpNorm (b₁ + b₂) q μ + eLpNorm (g - fun x => x i * w x) q μ :=
      eLpNorm_add_le hq
    _ ≤ (C₁ * eLpNorm f q volume + C₂ * eLpNorm f q volume) +
        (A * eLpNorm f q volume + ENNReal.ofReal S * (D * eLpNorm f q volume)) :=
      add_le_add ((eLpNorm_add_le hq).trans
        (add_le_add hb.1 hb.2)) ((eLpNorm_sub_le hq).trans
        (add_le_add hgLp hmul))
    _ = _ := by simp only [q, add_mul, mul_assoc]

end IsotropicDrift.Foundations.DeRham
