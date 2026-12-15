/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2
public import IsotropicDrift.Foundations.Bogovskii.DivergenceGraph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Divergence of the smooth affine current in the Sobolev graph

For arbitrary smooth input the divergence is the input minus
its total mass times the density. The correction vanishes on
mean-zero data and the identity passes to completion.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem setIntegral_eq_integral_of_tsupport_subset {d : ℕ} {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : tsupport f ⊆ U) (g : Vec d → ℝ) :
    (∫ x in U, f x * g x) = ∫ x, f x * g x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hf hx'))
  rw [hfx, zero_mul]

/-- The graph divergence of the smooth affine current equals the datum
with its mass removed using the averaging density. -/
theorem w10pDivergenceCLM_affineCurrent_ae_eq {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) {f θ : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U)
    (hθone : ∫ x, θ x = 1)
    (hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport f, segment ℝ y z ⊆ U)
    (w : Fin d → H10Function U)
    (hw : ∀ i x, w i x = affineCurrent f θ x i) :
    ⇑(w10pDivergenceCLM 2 hU (fun i => (w i).toH10Graph hU)) =ᵐ[volumeOn U]
      fun x => f x - (∫ z in U, f z) * θ x := by
  let C := w10pDivergenceCLM 2 hU (fun i => (w i).toH10Graph hU)
  let g : Vec d → ℝ := fun x => f x - (∫ z in U, f z) * θ x
  have hg : Continuous g := hf.continuous.sub (hθ.continuous.const_mul _)
  have hgc : HasCompactSupport g := hfc.sub hθc.mul_left
  have hgl : MemLp g 2 (volumeOn U) := (hg.memLp_of_hasCompactSupport hgc).restrict U
  have hEl : LocallyIntegrableOn (⇑C - g) U volume := by
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    exact ((Lp.memLp C).sub hgl).locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ x ∂volume, x ∈ U → (⇑C - g) x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hEl
    intro φ hφ hφc hφs
    have he : U.indicator (fun y i => w i y) = affineCurrent f θ := by
      funext x
      ext i
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, hw]
      · rw [indicator_of_notMem hx, Pi.zero_apply]
        have h :=
          (hasCompactSupport_affineCurrent_apply_of_segments hfc hθc hseg i).2
        exact (image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx'))).symm
    have hφψ := integral_vecDot_indicator_classicalGradient_eq_neg_integral_divergence hU w hφ hφc
    rw [he] at hφψ
    have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
    have hθi : Integrable θ volume := hθ.continuous.integrable_of_hasCompactSupport hθc
    have hfi' (i : Fin d) : Integrable (fun z => f z * z i) volume :=
      (hf.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hfc.mul_right
    have hθi' (i : Fin d) : Integrable (fun z => θ z * z i) volume :=
      (hθ.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hθc.mul_right
    rw [integral_vecDot_affineCurrent_classicalGradient hf.continuous.measurable hfi
      hθ.continuous.measurable hθi hfi' hθi' hφ hφc, hθone, one_mul] at hφψ
    have hm : (∫ x in U, f x) = ∫ x, f x := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h)))
    rw [← setIntegral_eq_integral_of_tsupport_subset hfs φ,
      ← setIntegral_eq_integral_of_tsupport_subset hθs φ, ← hm] at hφψ
    have hφl : MemLp φ 2 (volumeOn U) := (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict U
    have hfL : MemLp f 2 (volumeOn U) := (hf.continuous.memLp_of_hasCompactSupport hfc).restrict U
    have hθL : MemLp θ 2 (volumeOn U) := (hθ.continuous.memLp_of_hasCompactSupport hθc).restrict U
    have hF : IntegrableOn (fun x => f x * φ x) U := hfL.integrable_mul hφl
    have hΘ : IntegrableOn (fun x => θ x * φ x) U := hθL.integrable_mul hφl
    change (∫ x, φ x * ((⇑C - g) x)) = 0
    rw [← setIntegral_eq_integral_of_tsupport_subset hφs (⇑C - g)]
    simp_rw [Pi.sub_apply, mul_sub, mul_comm (φ _) _, g, sub_mul, mul_assoc]
    have hCφ : Integrable (fun x => C x * φ x) (volumeOn U) :=
      (Lp.memLp C).integrable_mul hφl
    let m : ℝ := ∫ z in U, f z
    have hΘ' : Integrable (fun x => m * (θ x * φ x)) (volumeOn U) := hΘ.const_mul m
    have hOuter := integral_sub hCφ (hF.sub hΘ')
    have hInner := integral_sub hF hΘ'
    have hConst := integral_const_mul (μ := volumeOn U) m (fun x => θ x * φ x)
    simp only [Pi.sub_apply] at hOuter hInner ⊢
    rw [hOuter, hInner, hConst]
    change m * (∫ x in U, θ x * φ x) - (∫ x in U, f x * φ x) =
      - (∫ x in U, C x * φ x) at hφψ
    linarith only [hφψ]
  have hzero' := (ae_restrict_iff' hU.measurableSet).2 hzero
  filter_upwards [hzero'] with x hx using sub_eq_zero.mp hx

end IsotropicDrift.Foundations.Bogovskii
