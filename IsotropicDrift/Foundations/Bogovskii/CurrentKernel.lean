/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrent
public import IsotropicDrift.Foundations.Bogovskii.RoundKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Source-point representation of the scalar Bogovskiĭ current

The displacement average used at the Bogovskiĭ operators, Section 2 of an earlier version and
Section 11 of an earlier version, is the source-variable integral against
the top-degree ray kernel.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Change from the segment parameter to the positive ray parameter. -/
theorem integral_Ioc_eq_reciprocal_ray (g : ℝ → ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, g s) =
      ∫ v in Ioi (0 : ℝ), |-((1 + v) ^ 2)⁻¹| * g ((1 + v)⁻¹) := by
  let τ : ℝ → ℝ := fun v => (1 + v)⁻¹
  have himage : Set.image τ (Ioi (0 : ℝ)) = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv₁ : 1 < 1 + v := lt_add_of_pos_right 1 hv
      exact ⟨inv_pos.mpr (zero_lt_one.trans hv₁), inv_lt_one_of_one_lt₀ hv₁⟩
    · intro hs
      have hs₁ : 1 < s⁻¹ := (one_lt_inv₀ hs.1).2 hs.2
      refine ⟨s⁻¹ - 1, sub_pos.mpr hs₁, ?_⟩
      dsimp [τ]
      rw [add_sub_cancel, inv_inv]
  have hderiv (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt τ (-((1 + v) ^ 2)⁻¹) (Ioi 0) v := by
    have h₀ : 0 < 1 + v := add_pos_of_pos_of_nonneg zero_lt_one hv.le
    have h₁ := ((hasDerivAt_id v).const_add 1).inv h₀.ne'
    have hdef : (fun x : ℝ => 1 + id x)⁻¹ = τ := rfl
    rw [hdef] at h₁
    simpa only [id_eq, neg_div, one_div] using h₁.hasDerivWithinAt
  have hinj : InjOn τ (Ioi (0 : ℝ)) := by
    intro v _ w _ h
    exact add_left_cancel (inv_injective h : (1 : ℝ) + v = 1 + w)
  rw [← restrict_Ioo_eq_restrict_Ioc, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rfl

private theorem integral_affineDensity_sub_eq_bogovskiiKernel {d : ℕ} (hd : 1 ≤ d)
    (f θ : Vec d → ℝ) (x z : Vec d) (i : Fin d) :
    (∫ s in Ioc (0 : ℝ) 1, affineDensity f (fun y => θ y * y i) s x z -
      affineDensity (fun y => f y * y i) θ s x z) = f z * bogovskiiKernel θ x z i := by
  rw [integral_Ioc_eq_reciprocal_ray]
  unfold bogovskiiKernel
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_mul_const, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [affineDensity]
  rw [abs_neg, abs_of_nonneg (by positivity), inv_inv, inv_pow, inv_inv]
  have hy : z + (1 + v) • (x - z) = x + v • (x - z) := by
    rw [add_smul, one_smul]
    abel
  rw [hy]
  have hcoord : (x + v • (x - z)) i - z i = (1 + v) * (x i - z i) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hc : 1 + v ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hv.le)
  have hpow : (1 + v) ^ d = (1 + v) ^ (d - 1) * (1 + v) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  rw [hpow]
  rw [← mul_sub, show
    f z * (θ (x + v • (x - z)) * (x + v • (x - z)) i) -
      f z * z i * θ (x + v • (x - z)) =
    f z * θ (x + v • (x - z)) * ((x + v • (x - z)) i - z i) by ring, hcoord]
  field_simp
  rw [Pi.sub_apply]

/-- The weighted difference of time-slice moments gives the round ray kernel. -/
theorem integral_affineDensity_sub_eq_roundHomotopyKernel {d : ℕ} (hd : 2 ≤ d)
    (f θ : Vec d → ℝ) (x z : Vec d) (i : Fin d) :
    (∫ s in Ioc (0 : ℝ) 1, (1 - s) * (affineDensity f (fun y => θ y * y i) s x z -
      affineDensity (fun y => f y * y i) θ s x z)) = f z * roundHomotopyKernel θ x z i := by
  rw [integral_Ioc_eq_reciprocal_ray]
  unfold roundHomotopyKernel
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_mul_const, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [affineDensity]
  rw [abs_neg, abs_of_nonneg (by positivity), inv_inv, inv_pow, inv_inv]
  have hy : z + (1 + v) • (x - z) = x + v • (x - z) := by
    rw [add_smul, one_smul]
    abel
  rw [hy]
  have hcoord : (x + v • (x - z)) i - z i = (1 + v) * (x i - z i) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hc : 1 + v ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hv.le)
  have hpow : (1 + v) ^ d = (1 + v) ^ (d - 2) * (1 + v) ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by omega]
  rw [hpow]
  rw [← mul_sub, show
    f z * (θ (x + v • (x - z)) * (x + v • (x - z)) i) -
      f z * z i * θ (x + v • (x - z)) =
    f z * θ (x + v • (x - z)) * ((x + v • (x - z)) i - z i) by ring, hcoord]
  rw [Pi.sub_apply]
  field_simp
  ring

/-- The affine segment current and the integral against the top-degree
Bogovskiĭ kernel agree almost everywhere, including for rough data. -/
theorem affineCurrent_ae_eq_integral_bogovskiiKernel {d : ℕ} (hd : 1 ≤ d)
    {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθi : ∀ i : Fin d, Integrable (fun y => θ y * y i)) :
    affineCurrent f θ =ᵐ[volume] fun x i => ∫ z, f z * bogovskiiKernel θ x z i := by
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, affineCurrent f θ x i =
      ∫ z, f z * bogovskiiKernel θ x z i := by
    have h₁ := integrable_affineDensity_time_source_ae hfm hf
      (hθm.mul (measurable_pi_apply i)) (hθi i) measurableSet_Ioc (fun _ hs => hs.1)
      measurable_const hone
    have h₂ := integrable_affineDensity_time_source_ae (hfm.mul (measurable_pi_apply i)) (hfi i)
      hθm hθ measurableSet_Ioc (fun _ hs => hs.1) measurable_const hone
    simp only [one_mul] at h₁ h₂
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp only [affineCurrent, weightedAffineCurrent, affineAverage, one_mul]
    have hi₁ : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1,
        affineDensity f (fun y => θ y * y i) s x z) := hx₁.integral_prod_right
    have hi₂ : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1,
        affineDensity (fun y => f y * y i) θ s x z) := hx₂.integral_prod_right
    rw [integral_integral_swap (f := fun s z => affineDensity f (fun y => θ y * y i) s x z) hx₁,
      integral_integral_swap (f := fun s z => affineDensity (fun y => f y * y i) θ s x z) hx₂,
      ← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [hx₁.prod_left_ae, hx₂.prod_left_ae] with z hz₁ hz₂
    have hj₁ : IntegrableOn (fun s => affineDensity f (fun y => θ y * y i) s x z) (Ioc 0 1) := hz₁
    have hj₂ : IntegrableOn (fun s => affineDensity (fun y => f y * y i) θ s x z) (Ioc 0 1) := hz₂
    rw [← integral_sub hj₁ hj₂]
    exact integral_affineDensity_sub_eq_bogovskiiKernel hd f θ x z i
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  exact funext hx

/-- The affine displacement current with time weight `1 - s` agrees
almost everywhere with the next-to-top degree round ray kernel. -/
theorem weightedAffineCurrent_ae_eq_integral_roundHomotopyKernel {d : ℕ} (hd : 2 ≤ d)
    {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθi : ∀ i : Fin d, Integrable (fun y => θ y * y i)) :
    weightedAffineCurrent (fun s => 1 - s) f θ =ᵐ[volume] fun x i => ∫ z, f z * roundHomotopyKernel θ x z i := by
  have ha : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
  have hai : IntegrableOn (fun s : ℝ => 1 - s) (Ioc 0 1) :=
    (ha.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, weightedAffineCurrent (fun s => 1 - s) f θ x i =
      ∫ z, f z * roundHomotopyKernel θ x z i := by
    have h₁ := integrable_affineDensity_time_source_ae hfm hf
      (hθm.mul (measurable_pi_apply i)) (hθi i) measurableSet_Ioc (fun _ hs => hs.1)
      ha.measurable hai
    have h₂ := integrable_affineDensity_time_source_ae (hfm.mul (measurable_pi_apply i)) (hfi i)
      hθm hθ measurableSet_Ioc (fun _ hs => hs.1) ha.measurable hai
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp only [weightedAffineCurrent, affineAverage]
    simp_rw [← integral_const_mul]
    have hi₁ : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1,
        (1 - s) * affineDensity f (fun y => θ y * y i) s x z) := hx₁.integral_prod_right
    have hi₂ : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1,
        (1 - s) * affineDensity (fun y => f y * y i) θ s x z) := hx₂.integral_prod_right
    rw [integral_integral_swap (f := fun s z => (1 - s) * affineDensity f (fun y => θ y * y i) s x z) hx₁,
      integral_integral_swap (f := fun s z => (1 - s) * affineDensity (fun y => f y * y i) θ s x z) hx₂,
      ← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [hx₁.prod_left_ae, hx₂.prod_left_ae] with z hz₁ hz₂
    have hj₁ : IntegrableOn (fun s => (1 - s) * affineDensity f (fun y => θ y * y i) s x z) (Ioc 0 1) := hz₁
    have hj₂ : IntegrableOn (fun s => (1 - s) * affineDensity (fun y => f y * y i) θ s x z) (Ioc 0 1) := hz₂
    rw [← integral_sub hj₁ hj₂]
    simp_rw [← mul_sub]
    exact integral_affineDensity_sub_eq_roundHomotopyKernel hd f θ x z i
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  exact funext hx

/-- The current given by the top-degree Bogovskiĭ kernel has ambient
weak divergence equal to its mean-zero datum. -/
theorem integral_vecDot_bogovskiiKernel_classicalGradient_of_mean_zero {d : ℕ}
    (hd : 1 ≤ d) {f θ φ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθi : ∀ i : Fin d, Integrable (fun y => θ y * y i))
    (hfzero : ∫ z, f z = 0) (hθone : ∫ y, θ y = 1)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, vecDot (fun i => ∫ z, f z * bogovskiiKernel θ x z i) (classicalGradient φ x)) =
      -(∫ z, f z * φ z) := by
  rw [← integral_vecDot_affineCurrent_classicalGradient_of_mean_zero hfm hf hθm hθ hfi hθi
    hfzero hθone hφ hφc]
  apply integral_congr_ae
  filter_upwards [affineCurrent_ae_eq_integral_bogovskiiKernel hd hfm hf hθm hθ hfi hθi] with x hx
  rw [hx]

end IsotropicDrift.Foundations.Bogovskii
