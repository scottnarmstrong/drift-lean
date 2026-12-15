/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrent

/-!
# Pairing the weighted affine current with a test function

Section 8 (`p.sweep`): for a continuous time weight `a` on `(0,1]` with `|a| ≤ 1`,
`∫ C^a_i(f) φ = ∫ f(z) ∫ θ(y) (y_i - z_i) ∫_0^1 a(s) φ(z + s (y - z)) ds dy dz`, where
`C^a_i(f) = weightedAffineCurrent a f θ · i`. This is the weighted form of the pairing in
`Bogovskii.AffineCurrent`, and the first step of the duality argument for `I_{B*}`.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- The weighted segment average of a test function. -/
noncomputable def segInt (a : ℝ → ℝ) (φ : Vec d → ℝ) (z y : Vec d) : ℝ :=
  ∫ s in (0 : ℝ)..1, a s * φ (z + s • (y - z))

theorem continuous_segInt_right {a : ℝ → ℝ} (ha : Continuous a) {φ : Vec d → ℝ}
    (hφ : Continuous φ) (z : Vec d) : Continuous (segInt a φ z) := by
  unfold segInt
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

theorem continuous_segInt {a : ℝ → ℝ} (ha : Continuous a) {φ : Vec d → ℝ}
    (hφ : Continuous φ) : Continuous (fun q : Vec d × Vec d => segInt a φ q.1 q.2) := by
  unfold segInt
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

theorem abs_segInt_le {a : ℝ → ℝ} (ha : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {φ : Vec d → ℝ}
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (z y : Vec d) : |segInt a φ z y| ≤ B := by
  unfold segInt
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := 0) (b := 1)
    (f := fun s => a s * φ (z + s • (y - z))) (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul]
      calc |a s| * |φ (z + s • (y - z))| ≤ 1 * B :=
            mul_le_mul (ha s hs) (hB _) (abs_nonneg _) zero_le_one
        _ = B := one_mul B)
  simpa using h

/-- The inner density integral `y ↦ θ(y) · w(y) · ∫ a φ` is integrable for every source. -/
theorem integrable_inner_segInt {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {φ : Vec d → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {θ : Vec d → ℝ} (hθ : Integrable θ) (z : Vec d) :
    Integrable (fun y => θ y * segInt a φ z y) :=
  hθ.mul_bdd (continuous_segInt_right ha hφ z).aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using abs_segInt_le ha1 hB z y)

theorem abs_integral_inner_segInt_le {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {φ : Vec d → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) {θ : Vec d → ℝ} (hθ : Integrable θ) (z : Vec d) :
    |∫ y, θ y * segInt a φ z y| ≤ (∫ y, |θ y|) * B := by
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (integrable_inner_segInt ha ha1 hφ hB hθ z).abs (hθ.abs.mul_const _) fun y => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_segInt_le ha1 hB z y) (abs_nonneg _)

theorem stronglyMeasurable_integral_inner_segInt {a : ℝ → ℝ} (ha : Continuous a)
    {φ : Vec d → ℝ} (hφ : Continuous φ) {θ : Vec d → ℝ} (hθm : Measurable θ) :
    StronglyMeasurable (fun z => ∫ y, θ y * segInt a φ z y) := by
  have hm : StronglyMeasurable (fun q : Vec d × Vec d => θ q.2 * segInt a φ q.1 q.2) :=
    (hθm.comp measurable_snd).stronglyMeasurable.mul (continuous_segInt ha hφ).stronglyMeasurable
  exact hm.integral_prod_right'

theorem integral_affineAverage_mul_segInt {a : ℝ → ℝ} (ha : Continuous a)
    {f θ φ : Vec d → ℝ} (hfm : Measurable f)
    (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ) (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) :
    (∫ x, affineAverage (Ioc 0 1) a f θ x * φ x) = ∫ z, f z * ∫ y, θ y * segInt a φ z y := by
  have hai : IntegrableOn a (Ioc 0 1) :=
    (ha.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have h := integral_affineAverage_smul_segment (T := Ioc 0 1) hfm hf hθm hθ measurableSet_Ioc
    (fun _ hs => hs.1) ha.measurable hai (G := φ) hφ.stronglyMeasurable
    (B := B) (fun x => by simpa only [Real.norm_eq_abs] using hB x)
  simp only [smul_eq_mul] at h
  rw [h]
  congr 1
  funext z
  congr 2
  funext y
  congr 1
  unfold segInt
  rw [intervalIntegral.integral_of_le zero_le_one]

/-- The first-moment inner integrand is integrable. -/
theorem integrable_inner_moment {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {φ θ : Vec d → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (hθ : Integrable θ) (i : Fin d) (hθi : Integrable (fun y => θ y * y i))
    (z : Vec d) : Integrable (fun y => θ y * ((y i - z i) * segInt a φ z y)) := by
  have f1 := integrable_inner_segInt ha ha1 hφ hB hθi z
  have f2 := integrable_inner_segInt ha ha1 hφ hB hθ z
  refine (f1.sub (f2.const_mul (z i))).congr (ae_of_all _ fun y => ?_)
  simp only [Pi.sub_apply]
  ring

/-- Integrability of the source integrand in the pairing of the weighted current. -/
theorem integrable_pairing_integrand {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {f θ φ : Vec d → ℝ}
    (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ) (i : Fin d)
    (hfi : Integrable (fun z => f z * z i)) (hθi : Integrable (fun y => θ y * y i))
    (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    Integrable (fun z => f z * ∫ y, θ y * ((y i - z i) * segInt a φ z y)) := by
  have hθim : Measurable (fun y => θ y * y i) := hθm.mul (measurable_pi_apply i)
  have hmeas₁ := stronglyMeasurable_integral_inner_segInt ha hφ hθim
  have hmeas₂ := stronglyMeasurable_integral_inner_segInt ha hφ hθm
  have ho₁ := hf.mul_bdd hmeas₁.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using
        abs_integral_inner_segInt_le ha ha1 hφ hB (θ := fun y => θ y * y i) hθi z)
  have ho₂ := hfi.mul_bdd hmeas₂.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using
        abs_integral_inner_segInt_le ha ha1 hφ hB hθ z)
  refine (ho₁.sub ho₂).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply]
  have e1 := integrable_inner_segInt ha ha1 hφ hB hθi z
  have e2 := integrable_inner_segInt ha ha1 hφ hB hθ z
  rw [mul_assoc (f z) (z i), ← mul_sub, ← integral_const_mul (z i),
    ← integral_sub e1 (e2.const_mul (z i))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

/-- **Pairing of the weighted current with a test function.** -/
theorem integral_weightedAffineCurrent_mul {a : ℝ → ℝ} (ha : Continuous a)
    (ha1 : ∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) {f θ φ : Vec d → ℝ} (hfm : Measurable f)
    (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ) (i : Fin d)
    (hfi : Integrable (fun z => f z * z i)) (hθi : Integrable (fun y => θ y * y i))
    (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    (∫ x, weightedAffineCurrent a f θ x i * φ x) =
      ∫ z, f z * ∫ y, θ y * ((y i - z i) * segInt a φ z y) := by
  have hai : IntegrableOn a (Ioc 0 1) :=
    (ha.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hfim : Measurable (fun z => f z * z i) := hfm.mul (measurable_pi_apply i)
  have hθim : Measurable (fun y => θ y * y i) := hθm.mul (measurable_pi_apply i)
  have hφb : ∀ x, ‖φ x‖ ≤ B := fun x => by simpa only [Real.norm_eq_abs] using hB x
  have hi₁ := (integrable_affineAverage hfm hf hθim hθi measurableSet_Ioc (fun _ hs => hs.1)
    ha.measurable hai).mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hφb)
  have hi₂ := (integrable_affineAverage hfim hfi hθm hθ measurableSet_Ioc (fun _ hs => hs.1)
    ha.measurable hai).mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hφb)
  have hmeas₁ := stronglyMeasurable_integral_inner_segInt ha hφ hθim
  have hmeas₂ := stronglyMeasurable_integral_inner_segInt ha hφ hθm
  have ho₁ := hf.mul_bdd hmeas₁.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using
        abs_integral_inner_segInt_le ha ha1 hφ hB (θ := fun y => θ y * y i) hθi z)
  have ho₂ := hfi.mul_bdd hmeas₂.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using
        abs_integral_inner_segInt_le ha ha1 hφ hB hθ z)
  simp_rw [weightedAffineCurrent, sub_mul]
  rw [integral_sub hi₁ hi₂, integral_affineAverage_mul_segInt ha hfm hf hθim hθi hφ hB,
    integral_affineAverage_mul_segInt ha hfim hfi hθm hθ hφ hB, ← integral_sub ho₁ ho₂]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  have e1 := integrable_inner_segInt ha ha1 hφ hB hθi z
  have e2 := integrable_inner_segInt ha ha1 hφ hB hθ z
  rw [mul_assoc (f z) (z i), ← mul_sub, ← integral_const_mul (z i),
    ← integral_sub e1 (e2.const_mul (z i))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

end IsotropicDrift.Foundations.NeumannForms
