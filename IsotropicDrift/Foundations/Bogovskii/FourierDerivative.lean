/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineFourier
public import PDEFoundation.Sobolev.ClassicalGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEFoundation.Analysis.HilbertDictionary
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier estimates for a compact smooth density

For the affine-average derivative in Section 2 of an earlier version and Section 4 of an earlier version.
The Euclidean Fourier and Plancherel APIs are used through the native-to-Hilbert
dictionary. All public fields and frequency variables use `PDE.Vec`.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace IsotropicDrift.Foundations.Bogovskii

open PDE
open PDE.Internal (toHilbert measurePreserving_toHilbert measurePreserving_toHilbert_symm hilbertBasis)

private theorem affineFourier_eq_fourier {d : ℕ} (f : Vec d → ℝ) (ξ : Vec d) :
    affineFourier f ξ = 𝓕 (fun z : HilbertVec d => (f (toHilbert.symm z) : ℂ)) (toHilbert ξ) := by
  rw [Real.fourier_eq']
  rw [← measurePreserving_toHilbert.integral_comp
    (toHilbert.toHomeomorph.toMeasurableEquiv.measurableEmbedding)]
  unfold affineFourier
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hi : ⟪toHilbert x, toHilbert ξ⟫ = vecDot x ξ := by
    rw [PiLp.inner_apply]
    change (∑ j, inner ℝ (x j) (ξ j)) = _
    simp only [RCLike.inner_apply, conj_trivial, vecDot, mul_comm]
  have ha : -(2 * Real.pi * vecDot x ξ) = -2 * Real.pi * vecDot x ξ := by ring
  rw [hi, affineFourierChar, ha, smul_eq_mul, mul_comm]

/-- The Fourier integral of an integrable density is continuous. -/
theorem continuous_affineFourier {d : ℕ} {f : Vec d → ℝ} (hf : Integrable f) :
    Continuous (affineFourier f) := by
  have hfc := measurePreserving_toHilbert_symm.integrable_comp_of_integrable
    (Complex.ofRealCLM.integrable_comp hf)
  have hfcon : Continuous (𝓕 (fun z : HilbertVec d => (f (toHilbert.symm z) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfc
  simpa only [Function.comp_def, ← affineFourier_eq_fourier] using hfcon.comp
    (toHilbert : Vec d ≃L[ℝ] HilbertVec d).continuous

/-- Compact smooth data satisfy Plancherel on the native coordinate carrier. -/
theorem eLpNorm_affineFourier_eq {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    eLpNorm (affineFourier f) 2 volume = eLpNorm f 2 volume := by
  let g : HilbertVec d → ℂ := fun x => (f (toHilbert.symm x) : ℂ)
  have hgc : HasCompactSupport g :=
    (hfc.comp_homeomorph toHilbert.symm.toHomeomorph).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp (hf.comp toHilbert.symm.contDiff)
  let S := hgc.toSchwartzMap hg
  have hPlancherel := SchwartzMap.norm_fourier_toL2_eq S
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at hPlancherel
  let SF := 𝓕 S
  have h₁ : eLpNorm (SF ∘ (toHilbert : Vec d → HilbertVec d)) 2 volume =
      eLpNorm SF 2 volume :=
    eLpNorm_comp_measurePreserving SF.continuous.aestronglyMeasurable measurePreserving_toHilbert
  have h₂ : eLpNorm (S ∘ (toHilbert : Vec d → HilbertVec d)) 2 volume = eLpNorm S 2 volume :=
    eLpNorm_comp_measurePreserving S.continuous.aestronglyMeasurable measurePreserving_toHilbert
  have hS₁ : SF ∘ (toHilbert : Vec d → HilbertVec d) = affineFourier f := by
    funext ξ
    change (𝓕 S : SchwartzMap (HilbertVec d) ℂ) (toHilbert ξ) = _
    rw [SchwartzMap.fourier_coe, affineFourier_eq_fourier]
    rfl
  have hS₂ : ∀ x : Vec d, ‖(S ∘ (toHilbert : Vec d → HilbertVec d)) x‖ₑ = ‖f x‖ₑ := by
    intro x
    change ‖((f (toHilbert.symm (toHilbert x)) : ℝ) : ℂ)‖ₑ = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hPlancherel' := congrArg ENNReal.ofReal hPlancherel
  rw [ENNReal.ofReal_toReal ((𝓕 S).memLp 2 volume).eLpNorm_ne_top,
    ENNReal.ofReal_toReal (S.memLp 2 volume).eLpNorm_ne_top] at hPlancherel'
  rw [← hS₁, h₁, hPlancherel', ← h₂]
  exact eLpNorm_congr_enorm_ae ((S.continuous.comp toHilbert.continuous).aestronglyMeasurable)
    hf.continuous.aestronglyMeasurable (ae_of_all _ hS₂)

/-- The Fourier integral of a coordinate derivative of compact smooth data
is multiplication by the matching frequency coordinate. -/
theorem affineFourier_classicalGradient {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (i : Fin d) (ξ : Vec d) :
    affineFourier (fun x => classicalGradient f x i) ξ =
      ((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I * affineFourier f ξ := by
  let g : HilbertVec d → ℂ := fun x => (f (toHilbert.symm x) : ℂ)
  let b := hilbertBasis d i
  have hgc : HasCompactSupport g :=
    (hfc.comp_homeomorph toHilbert.symm.toHomeomorph).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hg : ContDiff ℝ 1 g :=
    Complex.ofRealCLM.contDiff.comp (hf.comp toHilbert.symm.contDiff)
  have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have hfdi : Integrable (fderiv ℝ g) volume := (hg.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hgc.fderiv (𝕜 := ℝ))
  have hrow (x : HilbertVec d) : fderiv ℝ g x b = (classicalGradient f (toHilbert.symm x) i : ℂ) := by
    have h1 := (hf.differentiable_one (toHilbert.symm x)).hasFDerivAt.comp x
      (toHilbert.symm : HilbertVec d ≃L[ℝ] Vec d).hasFDerivAt
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
    have h2' : HasFDerivAt g _ x := h2
    rw [h2'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, b,
      Internal.toHilbert_symm_basis, Complex.ofRealCLM_apply, classicalGradient_apply]
  have hb : ⟪toHilbert ξ, b⟫ = ξ i := by
    have he : b = toHilbert (basisVec i) := by
      rw [← Internal.toHilbert_symm_basis i, ContinuousLinearEquiv.apply_symm_apply]
    rw [he]
    rw [PiLp.inner_apply]
    change (∑ j, inner ℝ (ξ j) (basisVec i j)) = _
    simp only [RCLike.inner_apply, conj_trivial]
    exact vecDot_basisVec_left i ξ
  have hF := congrFun (Real.fourier_fderiv hgi hg.differentiable_one hfdi) (toHilbert ξ)
  have hFb := congrArg (fun L : HilbertVec d →L[ℝ] ℂ => L b) hF
  change (VectorFourier.fourierIntegral Real.fourierChar volume (innerSL ℝ).toLinearMap₁₂
    (fderiv ℝ g) (toHilbert ξ)) b = _ at hFb
  rw [Real.fourierIntegral_continuousLinearMap_apply' hfdi] at hFb
  have hcoord : (innerSL ℝ) (toHilbert ξ) b = ξ i := hb
  simp only [hrow, VectorFourier.fourierSMulRight_apply, neg_apply, hcoord,
    Complex.real_smul, smul_eq_mul] at hFb
  rw [affineFourier_eq_fourier, affineFourier_eq_fourier]
  refine hFb.trans ?_
  dsimp only [g]
  push_cast
  ring

/-- The absolute Fourier integral is bounded by the (L^1) norm of the datum. -/
theorem norm_affineFourier_le {d : ℕ} (f : Vec d → ℝ) (ξ : Vec d) :
    ‖affineFourier f ξ‖ ≤ ∫ x, ‖f x‖ := by
  unfold affineFourier
  simpa only [norm_mul, norm_affineFourierChar, mul_one, Complex.norm_real] using
    norm_integral_le_integral_norm (fun x => (f x : ℂ) * affineFourierChar ξ x)

/-- A compact smooth density has quadratic decay in any frequency
coordinate, with a uniform bound also at zero frequency. -/
theorem norm_affineFourier_le_div_sq {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Vec d, ‖affineFourier f ξ‖ ≤ C / (1 + |ξ i|) ^ 2 := by
  let g : Vec d → ℝ := fun x => classicalGradient f x i
  let h : Vec d → ℝ := fun x => classicalGradient g x i
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg₁ : ContDiff ℝ 1 g := by
    simpa only [g, classicalGradient_apply] using
      (hf.fderiv_right (m := 1) (by simp)).clm_apply (contDiff_const (c := basisVec i))
  have hgc : HasCompactSupport g := by
    simpa only [g, classicalGradient_apply] using hfc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  let A : ℝ := ∫ x, ‖f x‖
  let B : ℝ := ∫ x, ‖h x‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 * (A + B), by positivity, fun ξ => ?_⟩
  have h₁ : ‖affineFourier f ξ‖ ≤ A := norm_affineFourier_le f ξ
  have hh := norm_affineFourier_le h ξ
  have hident : affineFourier h ξ =
      (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I) ^ 2 * affineFourier f ξ := by
    change affineFourier (fun x => classicalGradient g x i) ξ = _
    rw [affineFourier_classicalGradient hg₁ hgc]
    change _ * affineFourier (fun x => classicalGradient f x i) ξ = _
    rw [affineFourier_classicalGradient hf₁ hfc]
    simp only [pow_two, mul_assoc]
  change ‖affineFourier h ξ‖ ≤ B at hh
  rw [hident, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real] at hh
  have hxi : |ξ i| ≤ ‖2 * Real.pi * ξ i‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three])
  have h₂ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxi 2)
    (norm_nonneg (affineFourier f ξ))).trans hh
  apply (le_div_iff₀ (by positivity : 0 < (1 + |ξ i|) ^ 2)).2
  calc
    ‖affineFourier f ξ‖ * (1 + |ξ i|) ^ 2 ≤
        ‖affineFourier f ξ‖ * (2 * (1 + |ξ i| ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1 - |ξ i|)]) (norm_nonneg _)
    _ = 2 * (‖affineFourier f ξ‖ + |ξ i| ^ 2 * ‖affineFourier f ξ‖) := by ring
    _ ≤ 2 * (A + B) := by gcongr

end IsotropicDrift.Foundations.Bogovskii
