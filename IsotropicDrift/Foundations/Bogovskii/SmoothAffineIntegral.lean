/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.ClassicalGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth affine integrals

For the derivative bounds of the Bogovskiĭ operators. When the affine path stays away
from its singular endpoint, the integrand is an affine change of a
compact smooth density with uniformly bounded linear part. The
coordinate derivative formula extends to all finite derivatives.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem norm_affine_fderiv_le {d : ℕ} (L : Vec d →L[ℝ] ℝ) (c : ℝ) :
    ‖L.comp (c • ContinuousLinearMap.id ℝ (Vec d))‖ ≤ ‖L‖ * ‖c‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    ContinuousLinearMap.norm_id_le) (norm_nonneg _)

private theorem integrable_affine_fderiv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {w c : α → ℝ} {b : α → Vec d} {θ : Vec d → ℝ}
    (hw : Measurable w) (hwi : Integrable w μ) (hc : Measurable c) (hb : Measurable b)
    {M : ℝ} (hcM : ∀ᵐ a ∂μ, ‖c a‖ ≤ M)
    (hθ : ContDiff ℝ 1 θ) (hsupp : HasCompactSupport θ) (x : Vec d) :
    Integrable (fun a => w a • (fderiv ℝ θ (c a • x + b a)).comp
      (c a • ContinuousLinearMap.id ℝ (Vec d))) μ := by
  obtain ⟨B, hB⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv (𝕜 := ℝ))
  have hB₀ := (norm_nonneg _).trans (hB 0)
  apply Integrable.mono' (hwi.norm.mul_const (B * M))
  · let : MeasurableSpace (Vec d →L[ℝ] ℝ) := borel _
    let : BorelSpace (Vec d →L[ℝ] ℝ) := ⟨rfl⟩
    have hm : Measurable (fun a => w a • (fderiv ℝ θ (c a • x + b a)).comp
        (c a • ContinuousLinearMap.id ℝ (Vec d))) := by
      have hfd := hθ.continuous_fderiv (by simp)
      have he (L : Vec d →L[ℝ] ℝ) (r : ℝ) :
          L.comp (r • ContinuousLinearMap.id ℝ (Vec d)) = r • L := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          map_smul]
      simp_rw [he]
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [hcM] with a ha
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_affine_fderiv_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul (hB _) ha (norm_nonneg _) hB₀

private theorem hasFDerivAt_affineIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {w c : α → ℝ} {b : α → Vec d} {θ : Vec d → ℝ}
    (hw : Measurable w) (hwi : Integrable w μ) (hc : Measurable c) (hb : Measurable b)
    {M : ℝ} (hcM : ∀ᵐ a ∂μ, ‖c a‖ ≤ M)
    (hθ : ContDiff ℝ 1 θ) (hsupp : HasCompactSupport θ) (x : Vec d) :
    HasFDerivAt (fun y => ∫ a, w a * θ (c a • y + b a) ∂μ)
      (∫ a, w a • (fderiv ℝ θ (c a • x + b a)).comp
        (c a • ContinuousLinearMap.id ℝ (Vec d)) ∂μ) x := by
  let D (y : Vec d) (a : α) :=
    w a • (fderiv ℝ θ (c a • y + b a)).comp (c a • ContinuousLinearMap.id ℝ (Vec d))
  have hmeas (y : Vec d) : Measurable (fun a => w a * θ (c a • y + b a)) := by
    have hcont := hθ.continuous
    fun_prop
  obtain ⟨B, hB⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv (𝕜 := ℝ))
  have hB₀ := (norm_nonneg _).trans (hB 0)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (F' := D)
    (bound := fun a => ‖w a‖ * (B * M)) Filter.univ_mem
    (Eventually.of_forall fun y => (hmeas y).aestronglyMeasurable) ?_
    (integrable_affine_fderiv hw hwi hc hb hcM hθ hsupp x).aestronglyMeasurable
    ?_ (hwi.norm.mul_const _) ?_
  · obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hsupp
    exact hwi.mul_bdd (by have hcont := hθ.continuous; fun_prop) (ae_of_all _ fun a => hC _)
  · filter_upwards [hcM] with a ha y _
    dsimp only [D]
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_affine_fderiv_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul (hB _) ha (norm_nonneg _) hB₀
  · exact ae_of_all _ fun a y _ => by
      have ha : HasFDerivAt (fun v : Vec d => c a • v + b a)
          (c a • ContinuousLinearMap.id ℝ (Vec d)) y :=
        (((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt (x := y)).const_smul (c a)).add_const (b a)
      have he : w a • (θ ∘ fun v : Vec d => c a • v + b a) =
          (fun v => w a * θ (c a • v + b a)) := rfl
      have hderiv := (((hθ.differentiable_one _).hasFDerivAt.comp y ha).const_smul (w a))
      rw [he] at hderiv
      exact hderiv

/-- Differentiation of a weighted family of bounded affine maps, along any
direction, multiplies the directional derivative by the scalar dilation. -/
theorem fderiv_integral_affine_apply {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {w c : α → ℝ} {b : α → Vec d} {θ : Vec d → ℝ}
    (hw : Measurable w) (hwi : Integrable w μ) (hc : Measurable c) (hb : Measurable b)
    {M : ℝ} (hcM : ∀ᵐ a ∂μ, ‖c a‖ ≤ M)
    (hθ : ContDiff ℝ 1 θ) (hsupp : HasCompactSupport θ) (x v : Vec d) :
    fderiv ℝ (fun y => ∫ a, w a * θ (c a • y + b a) ∂μ) x v =
      ∫ a, (w a * c a) * fderiv ℝ θ (c a • x + b a) v ∂μ := by
  rw [(hasFDerivAt_affineIntegral hw hwi hc hb hcM hθ hsupp x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_affine_fderiv hw hwi hc hb hcM hθ hsupp x)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, mul_assoc]

/-- A weighted family of affine copies of a smooth compactly supported
function is smooth when the dilation is essentially bounded. -/
theorem contDiff_integral_affine {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {w c : α → ℝ} {b : α → Vec d} {θ : Vec d → ℝ}
    (hw : Measurable w) (hwi : Integrable w μ) (hc : Measurable c) (hb : Measurable b)
    {M : ℝ} (hcM : ∀ᵐ a ∂μ, ‖c a‖ ≤ M)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hsupp : HasCompactSupport θ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∫ a, w a * θ (c a • y + b a) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing w θ with
  | zero =>
    apply contDiff_zero.mpr
    apply Differentiable.continuous (𝕜 := ℝ)
    intro y
    exact (hasFDerivAt_affineIntegral hw hwi hc hb hcM (hθ.of_le (by simp)) hsupp y).differentiableAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨?_, by simp, fun v => ?_⟩
    · intro y
      exact (hasFDerivAt_affineIntegral hw hwi hc hb hcM (hθ.of_le (by simp)) hsupp y).differentiableAt
    · simp_rw [fderiv_integral_affine_apply hw hwi hc hb hcM (hθ.of_le (by simp)) hsupp]
      exact ih (hw.mul hc) (hwi.mul_bdd hc.aestronglyMeasurable hcM)
        ((hθ.fderiv_right (by simp)).clm_apply (contDiff_const (c := v)))
        (hsupp.fderiv_apply (𝕜 := ℝ) v)

end IsotropicDrift.Foundations.Bogovskii
