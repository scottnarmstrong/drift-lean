/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.KernelWeakType
public import IsotropicDrift.Foundations.Bogovskii.DistributionPower
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Strong bounds from the two cutoff estimates

Combine the weak (L^1) estimate on the part of the source larger
than the split height with the squared (L^2) estimate on its
complement, then integrate in the height.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem weakLevel_split {d : ℕ} {V : Set (Vec d)} (hV : MeasurableSet V)
    [IsFiniteMeasure (volumeOn V)] {K : Vec d → Vec d → ℝ}
    {A M : ℝ} (hK : KernelSourceDifference V K A M) {C D : ℝ≥0∞}
    (h₁ : ∀ (g : Vec d → ℝ), IntegrableOn g V → ∀ t : ℝ, 0 < t →
      (volumeOn V) {x | 2 * t < |kernelIntegral V K g x|} ≤
        C * ENNReal.ofReal t⁻¹ * ∫⁻ x in V, ‖g x‖ₑ)
    (h₂ : ∀ g : Vec d → ℝ, MemLp g 2 (volumeOn V) →
      (∫⁻ x in V, ‖kernelIntegral V K g x‖ₑ ^ 2) ≤ D * ∫⁻ x in V, ‖g x‖ₑ ^ 2)
    {f : Vec d → ℝ} (hf : Measurable f) (hfi : IntegrableOn f V)
    {t : ℝ} (ht : 0 < t) :
    (volumeOn V) {x | 2 * t < |kernelIntegral V K f x|} ≤
      (2 * C) * ENNReal.ofReal t⁻¹ * (∫⁻ x in {x | t < |f x|}, ‖f x‖ₑ ∂volumeOn V) +
      D * (ENNReal.ofReal t⁻¹) ^ 2 *
        (∫⁻ x in {x | |f x| ≤ t}, ‖f x‖ₑ ^ 2 ∂volumeOn V) := by
  let μ := volumeOn V
  let S : Set (Vec d) := {x | |f x| ≤ t}
  let f₁ := Sᶜ.indicator f
  let f₂ := S.indicator f
  let T := kernelIntegral V K
  have hS : MeasurableSet S := measurableSet_le hf.abs measurable_const
  have hS' : Sᶜ = {x | t < |f x|} := by
    ext x
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_le]
  have hf₂m : Measurable f₂ := hf.indicator hS
  have hfi₁ : IntegrableOn f₁ V := hfi.indicator hS.compl
  have hfi₂ : MemLp f₂ 2 μ := by
    apply MemLp.of_bound hf₂m.aestronglyMeasurable t
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · dsimp only [f₂]
      rw [indicator_of_mem hx, Real.norm_eq_abs]
      exact hx
    · dsimp only [f₂]
      rw [indicator_of_notMem hx, norm_zero]
      exact ht.le
  have hsum : f₁ + f₂ = f := by
    funext x
    by_cases hx : x ∈ S <;> simp [f₁, f₂, hx]
  have htadd (x : Vec d) (hx : x ∈ V) : T f x = T f₁ x + T f₂ x := by
    have he : f - f₂ = f₁ := by rw [← hsum]; abel
    have h := kernelIntegral_sub hV hK hfi (hfi₂.integrable (by norm_num)) hx
    rw [he] at h
    linarith
  have hSml : (∫⁻ x, ‖f₂ x‖ₑ ^ 2 ∂μ) =
      ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · dsimp only [f₂]
      rw [indicator_of_mem hx, indicator_of_mem hx]
    · dsimp only [f₂]
      rw [indicator_of_notMem hx, indicator_of_notMem hx, enorm_zero, zero_pow (by decide)]
  have hLrg : (∫⁻ x, ‖f₁ x‖ₑ ∂μ) =
      ∫⁻ x in Sᶜ, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_indicator hS.compl]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Sᶜ
    · dsimp only [f₁]
      rw [indicator_of_mem hx, indicator_of_mem hx]
    · dsimp only [f₁]
      rw [indicator_of_notMem hx, indicator_of_notMem hx, enorm_zero]
  have hlarge := h₁ f₁ hfi₁ (t / 2) (by positivity)
  rw [show 2 * (t / 2) = t by ring, show (t / 2)⁻¹ = 2 * t⁻¹ by ring,
    ENNReal.ofReal_mul (by norm_num), hLrg, hS'] at hlarge
  have hsmall := (ofReal_sq_mul_measure_level_le
    (measurable_kernelIntegral V hK.measurable hf₂m.aemeasurable).aemeasurable t).trans (h₂ f₂ hfi₂)
  rw [pow_two, mul_assoc] at hsmall
  have hsmall' := cancel_level ht _ _ (cancel_level ht _ _ hsmall)
  rw [hSml] at hsmall'
  let P : Set (Vec d) := {x | 2 * t < |T f x|}
  have hP : μ P = μ (P ∩ V) := by
    change (volume.restrict V) P = (volume.restrict V) (P ∩ V)
    rw [Measure.restrict_apply' (t := P) hV, Measure.restrict_apply' (t := P ∩ V) hV,
      inter_assoc, inter_self]
  have hsub : P ∩ V ⊆ {x | t < |T f₁ x|} ∪ {x | t < |T f₂ x|} := by
    intro x hx
    have h := abs_add_le (T f₁ x) (T f₂ x)
    rw [← htadd x hx.2] at h
    have hx' : 2 * t < |T f x| := hx.1
    change t < |T f₁ x| ∨ t < |T f₂ x|
    by_contra hn
    push Not at hn
    linarith only [hx', h, hn.1, hn.2]
  change μ P ≤ _
  rw [hP]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add (hlarge.trans_eq (by norm_num; ring)) (hsmall'.trans_eq (by rw [pow_two]; ring))

/-- Interpolation between weak ((1,1)) and strong ((2,2)) for
every (1<p<2), with constants independent of the pointwise bound of
the truncated kernel. -/
theorem lintegral_rpow_kernelIntegral_le {d : ℕ} {V : Set (Vec d)} (hV : MeasurableSet V)
    [IsFiniteMeasure (volumeOn V)] {K : Vec d → Vec d → ℝ}
    {A M : ℝ} (hK : KernelSourceDifference V K A M) {C D : ℝ≥0∞}
    (h₁ : ∀ (g : Vec d → ℝ), IntegrableOn g V → ∀ t : ℝ, 0 < t →
      (volumeOn V) {x | 2 * t < |kernelIntegral V K g x|} ≤
        C * ENNReal.ofReal t⁻¹ * ∫⁻ x in V, ‖g x‖ₑ)
    (h₂ : ∀ g : Vec d → ℝ, MemLp g 2 (volumeOn V) →
      (∫⁻ x in V, ‖kernelIntegral V K g x‖ₑ ^ 2) ≤ D * ∫⁻ x in V, ‖g x‖ₑ ^ 2)
    {f : Vec d → ℝ} (hf : Measurable f) (hfi : IntegrableOn f V)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
    ∫⁻ x in V, ENNReal.ofReal (|kernelIntegral V K f x| ^ p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ((2 * C) * ENNReal.ofReal ((p - 1)⁻¹) + D * ENNReal.ofReal ((2 - p)⁻¹)) *
        ∫⁻ x in V, ENNReal.ofReal (|f x| ^ p) := by
  let μ := volumeOn V
  let T := kernelIntegral V K
  let A (t : ℝ) := ENNReal.ofReal (t ^ (p - 2)) *
    ∫⁻ x in {x | t < |f x|}, ENNReal.ofReal |f x| ∂μ
  let Q (t : ℝ) := ENNReal.ofReal (t ^ (p - 3)) *
    ∫⁻ x in {x | |f x| ≤ t}, ENNReal.ofReal (|f x| ^ 2) ∂μ
  have hTf := measurable_kernelIntegral V hK.measurable hfi.aemeasurable
  rw [lintegral_rpow_eq_integral_level_two hTf.abs.aemeasurable (fun _ => abs_nonneg _)
    (by linarith : 0 < p), mul_assoc]
  apply mul_le_mul_right
  have hA : Measurable A := by
    have hm : Measurable (fun t => ∫⁻ x in {x | t < |f x|}, ENNReal.ofReal |f x| ∂μ) :=
      Antitone.measurable (fun _ _ ht => lintegral_mono_set fun _ hx => ht.trans_lt hx)
    exact (by fun_prop : Measurable fun t => ENNReal.ofReal (t ^ (p - 2))).mul hm
  have hQ : Measurable Q := by
    have hm : Measurable (fun t => ∫⁻ x in {x | |f x| ≤ t}, ENNReal.ofReal (|f x| ^ 2) ∂μ) :=
      Monotone.measurable (fun _ _ ht => lintegral_mono_set fun _ hx => hx.trans ht)
    exact (by fun_prop : Measurable fun t => ENNReal.ofReal (t ^ (p - 3))).mul hm
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (2 * C) * A t + D * Q t := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      have ht₁ : ENNReal.ofReal (t ^ (p - 1)) * ENNReal.ofReal t⁻¹ =
          ENNReal.ofReal (t ^ (p - 2)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _), ← Real.rpow_neg_one,
          ← Real.rpow_add ht', show p - 1 + -1 = p - 2 by ring]
      have ht₂ : ENNReal.ofReal (t ^ (p - 1)) * ENNReal.ofReal t⁻¹ ^ 2 =
          ENNReal.ofReal (t ^ (p - 3)) := by
        rw [← ENNReal.ofReal_pow (inv_nonneg.mpr ht'.le),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _), inv_pow,
          ← Real.rpow_natCast, ← Real.rpow_neg ht'.le, ← Real.rpow_add ht']
        norm_num
        ring_nf
      refine (mul_le_mul_right (weakLevel_split hV hK h₁ h₂ hf hfi ht') _).trans_eq ?_
      dsimp only [A, Q]
      have hF₂ (x : Vec d) : ‖f x‖ₑ ^ 2 = ENNReal.ofReal (|f x| ^ 2) := by
        rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
      have hF₁ (x : Vec d) : ‖f x‖ₑ = ENNReal.ofReal |f x| := by
        rw [← ofReal_norm, Real.norm_eq_abs]
      simp_rw [hF₂, hF₁]
      rw [mul_add]
      congr 1
      · rw [← ht₁]; ring
      · rw [← ht₂]; ring
    _ = _ := by
      have hs := lintegral_add_left (μ := volume.restrict (Ioi (0 : ℝ)))
        (show Measurable (fun t => (2 * C) * A t) from measurable_const.mul hA) (fun t => D * Q t)
      rw [hs, lintegral_const_mul _ hA, lintegral_const_mul _ hQ,
        show (∫⁻ t in Ioi (0 : ℝ), A t) = _ from lintegral_distribution_large hf.abs (fun _ => abs_nonneg _) hp₁,
        show (∫⁻ t in Ioi (0 : ℝ), Q t) = _ from lintegral_distribution_small hf.abs (fun _ => abs_nonneg _) hp₁ hp₂]
      ring

end IsotropicDrift.Foundations.Bogovskii
