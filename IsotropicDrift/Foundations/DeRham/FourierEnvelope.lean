/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.ScaleMoment
public import PDEFoundation.Analysis.HilbertDictionary
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fourier envelope of a smooth mean-zero ray profile

The Fourier transform is taken through EllipticRegularityLean's Hilbert realization, which
preserves Lebesgue measure. A mean-zero Schwartz profile has a first-order
zero at the origin and inverse-linear decay at infinity. Both are used for
the scale estimate.
-/

public section

open MeasureTheory Set
open scoped FourierTransform SchwartzMap ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Fourier transform on the native vector carrier, with the ordinary
Lebesgue measure and Euclidean frequency normalization. -/
@[expose] noncomputable def nativeFourier {d : ℕ} (f : Vec d → ℂ) (ξ : Vec d) : ℂ :=
  𝓕 (f ∘ (Internal.toHilbert (d := d)).symm) (Internal.toHilbert ξ)

private theorem norm_schwartz_apply_le_min {d : ℕ} (g : 𝓢(HilbertVec d, ℂ))
    (hzero : g 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ, ‖g ζ‖ ≤ C * min ‖ζ‖ ‖ζ‖⁻¹ := by
  obtain ⟨L, hL, hD⟩ := g.decay 0 1
  obtain ⟨M, hM, hG⟩ := g.decay 1 0
  refine ⟨max L M, lt_of_lt_of_le hL (le_max_left _ _), fun ζ => ?_⟩
  rw [mul_min_of_nonneg _ _ (le_trans hL.le (le_max_left _ _))]
  apply le_min
  · have hdiff (x : HilbertVec d) : ‖fderiv ℝ g x‖ ≤ L := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hD x
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (x := 0) (y := ζ)
      (fun x _ => (g.smooth 1).differentiable one_ne_zero x) (fun x _ => hdiff x)
      (convex_univ : Convex ℝ (univ : Set (HilbertVec d))) (mem_univ _) (mem_univ _)
    rw [hzero, sub_zero, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · by_cases hz : ζ = 0
    · simp only [hz, hzero, norm_zero, inv_zero, mul_zero, le_refl]
    have hp : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hp).2
    have hk : ‖ζ‖ * ‖g ζ‖ ≤ M := by
      simpa only [pow_one, norm_iteratedFDeriv_zero] using hG ζ
    rw [mul_comm]
    exact hk.trans (le_max_right _ _)

/-- A compact smooth native mean-zero profile has a uniformly controlled
Fourier envelope in the Euclidean frequency norm. -/
theorem exists_nativeFourier_envelope {d : ℕ} {f : Vec d → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (hzero : ∫ x, f x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖nativeFourier f ξ‖ ≤
      C * min (vecEuclideanNorm ξ) (vecEuclideanNorm ξ)⁻¹ := by
  let L := (Internal.toHilbert (d := d)).symm
  let F : 𝓢(HilbertVec d, ℂ) :=
    (hfc.comp_homeomorph L.toHomeomorph).toSchwartzMap (hf.comp L.contDiff)
  have hF : (𝓕 F : 𝓢(HilbertVec d, ℂ)) 0 = 0 := by
    change (𝓕 (f ∘ L)) 0 = 0
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, Function.comp_apply]
    exact (Internal.measurePreserving_toHilbert_symm.integral_comp L.toHomeomorph.measurableEmbedding f).trans hzero
  obtain ⟨C, hC, h⟩ := norm_schwartz_apply_le_min _ hF
  refine ⟨C, hC, fun ξ => ?_⟩
  simpa only [Internal.toHilbert_apply, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec] using
    (show ‖nativeFourier f ξ‖ ≤ C * min ‖Internal.toHilbert ξ‖ ‖Internal.toHilbert ξ‖⁻¹ from
      h (Internal.toHilbert ξ))

/-- The Fourier transform of an integrable native function is continuous. -/
theorem continuous_nativeFourier {d : ℕ} {f : Vec d → ℂ} (hf : Integrable f) :
    Continuous (nativeFourier f) := by
  let L := Internal.toHilbert (d := d)
  have hfL : Integrable (f ∘ L.symm) :=
    Internal.measurePreserving_toHilbert_symm.integrable_comp_of_integrable hf
  have h : Continuous (𝓕 (f ∘ L.symm)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfL
  exact h.comp L.continuous

end IsotropicDrift.Foundations.DeRham
