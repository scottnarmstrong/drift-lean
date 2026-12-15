/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineAverage
public import IsotropicDrift.Foundations.Bogovskii.SegmentDivergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Distributional divergence of the affine current

Section 2 of an earlier version and Section 11 of an earlier version.
Averaging segments gives an actual integrable current for integrable
data and density with finite first moments.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Displacement current with a weight depending on the segment parameter. -/
@[expose] noncomputable def weightedAffineCurrent {d : ℕ}
    (a : ℝ → ℝ) (f θ : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => affineAverage (Ioc 0 1) a f (fun y => θ y * y i) x -
    affineAverage (Ioc 0 1) a (fun z => f z * z i) θ x

/-- Current obtained by pushing the displacement from source to centre
along the segment and averaging in time. -/
@[expose] noncomputable def affineCurrent {d : ℕ} (f θ : Vec d → ℝ) (x : Vec d) : Vec d :=
  weightedAffineCurrent (fun _ => 1) f θ x

private theorem integrableOn_one_Ioc :
    IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
  integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem integrable_affineAverage_one {d : ℕ} {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ) :
    Integrable (affineAverage (Ioc 0 1) (fun _ => 1) f θ) :=
  integrable_affineAverage hfm hf hθm hθ measurableSet_Ioc (fun _ hs => hs.1)
    measurable_const integrableOn_one_Ioc

private theorem integral_affineAverage_one_mul {d : ℕ} {f θ G : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, affineAverage (Ioc 0 1) (fun _ => 1) f θ x * G x) =
      ∫ z, f z * ∫ y, θ y * ∫ s in (0 : ℝ)..1, G (segmentBlend y s z) := by
  simpa only [one_smul, smul_eq_mul, one_mul, intervalIntegral.integral_of_le zero_le_one,
    segmentBlend_eq_add_smul_sub] using
      integral_affineAverage_smul_segment hfm hf hθm hθ measurableSet_Ioc (fun _ hs => hs.1)
        measurable_const integrableOn_one_Ioc hG.stronglyMeasurable hGB

private theorem continuous_integral_blend {d : ℕ} {G : Vec d → ℝ}
    (hG : Continuous G) (z : Vec d) :
    Continuous (fun y => ∫ s in (0 : ℝ)..1, G (segmentBlend y s z)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simp only [segmentBlend_eq_add_smul_sub]
  fun_prop

private theorem norm_integral_blend_le {d : ℕ} {G : Vec d → ℝ}
    {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) (z y : Vec d) :
    ‖∫ s in (0 : ℝ)..1, G (segmentBlend y s z)‖ ≤ B := by
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := 0) (b := 1)
      (f := fun s => G (segmentBlend y s z)) (fun _ _ => hGB _)

private theorem integrable_inner_blend {d : ℕ} {θ G : Vec d → ℝ}
    (hθ : Integrable θ) (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B)
    (z : Vec d) :
    Integrable (fun y => θ y * ∫ s in (0 : ℝ)..1, G (segmentBlend y s z)) :=
  hθ.mul_bdd (continuous_integral_blend hG z).aestronglyMeasurable
    (ae_of_all _ (norm_integral_blend_le hGB z))

private theorem norm_integral_inner_blend_le {d : ℕ} {θ G : Vec d → ℝ}
    (hθ : Integrable θ) (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B)
    (z : Vec d) :
    ‖∫ y, θ y * ∫ s in (0 : ℝ)..1, G (segmentBlend y s z)‖ ≤ (∫ y, ‖θ y‖) * B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  apply integral_mono (integrable_inner_blend hθ hG hGB z).norm (hθ.norm.mul_const _)
  intro y
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left
    (norm_integral_blend_le hGB z y) (norm_nonneg _))

private theorem continuous_integral_inner_blend {d : ℕ} {θ G : Vec d → ℝ}
    (hθ : Integrable θ) (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    Continuous (fun z => ∫ y, θ y * ∫ s in (0 : ℝ)..1, G (segmentBlend y s z)) := by
  apply continuous_of_dominated (bound := fun y : Vec d => ‖θ y‖ * B)
  · intro z
    exact (integrable_inner_blend hθ hG hGB z).aestronglyMeasurable
  · intro z
    exact ae_of_all _ (fun y => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (norm_integral_blend_le hGB z y) (norm_nonneg _)))
  · exact hθ.norm.mul_const B
  · exact ae_of_all _ fun y => by
      apply Continuous.const_mul
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      simp only [segmentBlend_eq_add_smul_sub]
      fun_prop

private theorem integral_affineCurrent_component {d : ℕ} {f θ G : Vec d → ℝ} (i : Fin d)
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : Integrable (fun z => f z * z i)) (hθi : Integrable (fun y => θ y * y i))
    (hG : Continuous G) {B : ℝ} (hGB : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, affineCurrent f θ x i * G x) =
      ∫ z, f z * ∫ y, θ y * ((y i - z i) * ∫ s in (0 : ℝ)..1, G (segmentBlend y s z)) := by
  have hfim : Measurable (fun z => f z * z i) := hfm.mul (measurable_pi_apply i)
  have hθim : Measurable (fun y => θ y * y i) := hθm.mul (measurable_pi_apply i)
  have hi₁ := (integrable_affineAverage_one hfm hf hθim hθi).mul_bdd
    hG.aestronglyMeasurable (ae_of_all _ hGB)
  have hi₂ := (integrable_affineAverage_one hfim hfi hθm hθ).mul_bdd
    hG.aestronglyMeasurable (ae_of_all _ hGB)
  have ho₁ := hf.mul_bdd (continuous_integral_inner_blend hθi hG hGB).aestronglyMeasurable
    (ae_of_all _ (norm_integral_inner_blend_le hθi hG hGB))
  have ho₂ := hfi.mul_bdd (continuous_integral_inner_blend hθ hG hGB).aestronglyMeasurable
    (ae_of_all _ (norm_integral_inner_blend_le hθ hG hGB))
  simp_rw [affineCurrent, weightedAffineCurrent, sub_mul]
  rw [integral_sub hi₁ hi₂, integral_affineAverage_one_mul hfm hf hθim hθi hG hGB,
    integral_affineAverage_one_mul hfim hfi hθm hθ hG hGB, ← integral_sub ho₁ ho₂]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [mul_assoc (f z) (z i), ← mul_sub, ← integral_const_mul (z i),
    ← integral_sub (integrable_inner_blend hθi hG hGB z)
      ((integrable_inner_blend hθ hG hGB z).const_mul (z i))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

/-- Pairing the affine current with a compactly supported smooth gradient
gives the difference of the source and centre masses, with the sign for
positive distributional divergence at the source. -/
theorem integral_vecDot_affineCurrent_classicalGradient {d : ℕ}
    {f θ φ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθi : ∀ i : Fin d, Integrable (fun y => θ y * y i))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, vecDot (affineCurrent f θ x) (classicalGradient φ x)) =
      (∫ z, f z) * (∫ y, θ y * φ y) - (∫ y, θ y) * (∫ z, f z * φ z) := by
  let G (i : Fin d) (x : Vec d) := classicalGradient φ x i
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hG (i : Fin d) : Continuous (G i) :=
    (continuous_apply i).comp (PDE.ContDiff.continuous_classicalGradient hφ₁)
  obtain ⟨B, hB⟩ := (hφ₁.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  have hGB (i : Fin d) (x : Vec d) : ‖G i x‖ ≤ B := by
    have hb : ‖(basisVec i : Vec d)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i <;> simp [basisVec_apply, hj]
    exact ((fderiv ℝ φ x).le_opNorm (basisVec i)).trans <|
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
        (by simpa only [mul_one] using hB x)
  let J (i : Fin d) (z y : Vec d) := ∫ s in (0 : ℝ)..1, G i (segmentBlend y s z)
  let K (i : Fin d) (z y : Vec d) := θ y * ((y i - z i) * J i z y)
  have hsplit (i : Fin d) (z y : Vec d) :
      K i z y = (θ y * y i) * J i z y - z i * (θ y * J i z y) := by
    dsimp only [K]
    ring
  have hK (i : Fin d) (z : Vec d) : Integrable (K i z) := by
    change Integrable (fun y => K i z y)
    simp_rw [hsplit]
    exact (integrable_inner_blend (hθi i) (hG i) (hGB i) z).sub
      ((integrable_inner_blend hθ (hG i) (hGB i) z).const_mul (z i))
  have hFK (i : Fin d) : Integrable (fun z => f z * ∫ y, K i z y) := by
    have hinner (z : Vec d) :
        (∫ y, K i z y) = (∫ y, (θ y * y i) * J i z y) - z i * ∫ y, θ y * J i z y := by
      simp_rw [hsplit]
      rw [integral_sub (integrable_inner_blend (hθi i) (hG i) (hGB i) z)
        ((integrable_inner_blend hθ (hG i) (hGB i) z).const_mul (z i)), integral_const_mul]
    have h := (hf.mul_bdd (continuous_integral_inner_blend (hθi i) (hG i) (hGB i)).aestronglyMeasurable
      (ae_of_all _ (norm_integral_inner_blend_le (hθi i) (hG i) (hGB i)))).sub
        ((hfi i).mul_bdd (continuous_integral_inner_blend hθ (hG i) (hGB i)).aestronglyMeasurable
          (ae_of_all _ (norm_integral_inner_blend_le hθ (hG i) (hGB i))))
    refine h.congr (ae_of_all _ fun z => ?_)
    change _ = f z * (∫ y, K i z y)
    rw [hinner, mul_sub]
    exact congrArg₂ (· - ·) rfl (mul_assoc (f z) (z i) _)
  have htemp (i : Fin d) : Integrable (fun x => affineCurrent f θ x i * G i x) := by
    unfold affineCurrent
    have h₁ := integrable_affineAverage_one hfm hf (hθm.mul (measurable_pi_apply i)) (hθi i)
    have h₂ := integrable_affineAverage_one (hfm.mul (measurable_pi_apply i)) (hfi i) hθm hθ
    exact (h₁.sub h₂).mul_bdd (hG i).aestronglyMeasurable (ae_of_all _ (hGB i))
  have hsum (z y : Vec d) :
      ∑ i, K i z y = θ y * ∫ s in (0 : ℝ)..1, vecDot (classicalGradient φ (segmentBlend y s z)) (y - z) := by
    unfold K J
    rw [← Finset.mul_sum]
    congr 1
    simp only [← intervalIntegral.integral_const_mul, vecDot]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      apply intervalIntegral.integral_congr
      intro s _
      exact mul_comm _ _
    · intro i _
      have hcont : Continuous (fun s : ℝ => (y i - z i) * G i (segmentBlend y s z)) := by
        apply Continuous.const_mul
        apply (hG i).comp
        simp only [segmentBlend_eq_add_smul_sub]
        fun_prop
      simpa only [G, Pi.sub_apply, mul_comm (y i - z i)] using
        hcont.intervalIntegrable (μ := volume) 0 1
  calc
    _ = ∑ i, ∫ x, affineCurrent f θ x i * G i x := by
      exact integral_finsetSum _ (fun i _ => htemp i)
    _ = ∑ i, ∫ z, f z * ∫ y, K i z y := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_affineCurrent_component i hfm hf hθm hθ (hfi i) (hθi i) (hG i) (hGB i)
    _ = ∫ z, f z * ∫ y, ∑ i, K i z y := by
      rw [← integral_finsetSum _ (fun i _ => hFK i)]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      dsimp only
      rw [integral_finsetSum _ (fun i _ => hK i z), Finset.mul_sum]
    _ = segmentDivergencePairing univ θ f (classicalGradient φ) := by
      simp_rw [hsum, segmentDivergencePairing, setIntegral_univ]
    _ = _ := by
      simpa only [IntegrableOn, Measure.restrict_univ, setIntegral_univ] using
        segmentDivergencePairing_classicalGradient (U := univ) hθ.integrableOn hf.integrableOn hφ hφc

/-- A mass-one density gives positive ambient divergence equal to the
mean-zero input for the affine current. -/
theorem integral_vecDot_affineCurrent_classicalGradient_of_mean_zero {d : ℕ}
    {f θ φ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθi : ∀ i : Fin d, Integrable (fun y => θ y * y i))
    (hfzero : ∫ z, f z = 0) (hθone : ∫ y, θ y = 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, vecDot (affineCurrent f θ x) (classicalGradient φ x)) = -(∫ z, f z * φ z) := by
  rw [integral_vecDot_affineCurrent_classicalGradient hfm hf hθm hθ hfi hθi hφ hφc, hfzero,
    hθone, zero_mul, one_mul, zero_sub]

end IsotropicDrift.Foundations.Bogovskii
