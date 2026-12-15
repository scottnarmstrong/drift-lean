/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardKernel
public import IsotropicDrift.Foundations.Bogovskii.CurrentKernel

/-!
# The affine current with weight `(1-s)^{d-2}` is the transpose of the inward kernel

Section 8 (`p.sweep`): the displacement current `weightedAffineCurrent (1-s)^{d-2}` of the
Bogovskiĭ library agrees almost everywhere with the integral against `-K(z, x)`, where `K` is
`inwardKernel`. Together with the library's uniform `W^{1,p}` bounds for weighted affine currents this
gives the Sobolev bound for `I_{B*}` by duality.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

/-- The weight of the dual current. -/
noncomputable def inwardTime (d : ℕ) (s : ℝ) : ℝ := (1 - s) ^ (d - 2)

theorem integral_affineDensity_sub_eq_inwardKernel {d : ℕ} (hd : 2 ≤ d)
    (f θ : Vec d → ℝ) (x z : Vec d) (i : Fin d) :
    (∫ s in Ioc (0 : ℝ) 1, inwardTime d s * (affineDensity f (fun y => θ y * y i) s x z -
      affineDensity (fun y => f y * y i) θ s x z)) = - (f z * inwardKernel θ z x i) := by
  rw [integral_Ioc_eq_reciprocal_ray]
  unfold inwardKernel inwardWeight inwardTime
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_mul_const, ← integral_const_mul]
  rw [← integral_neg]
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
  have hv0 : v ≠ 0 := ne_of_gt hv
  rw [← mul_sub, show
    f z * (θ (x + v • (x - z)) * (x + v • (x - z)) i) -
      f z * z i * θ (x + v • (x - z)) =
    f z * θ (x + v • (x - z)) * ((x + v • (x - z)) i - z i) by ring, hcoord]
  have h1 : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp; ring
  have hpow : (1 + v) ^ d = (1 + v) ^ (d - 2) * (1 + v) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [h1, div_pow, hpow, Pi.sub_apply]
  field_simp
  ring

theorem continuous_inwardTime (d : ℕ) : Continuous (inwardTime d) := by
  unfold inwardTime; fun_prop

theorem integrableOn_inwardTime (d : ℕ) : IntegrableOn (inwardTime d) (Ioc 0 1) :=
  ((continuous_inwardTime d).continuousOn.intervalIntegrable_of_Icc zero_le_one).1

theorem abs_inwardTime_le (d : ℕ) : ∀ s ∈ Ioc (0 : ℝ) 1, |inwardTime d s| ≤ 1 := by
  intro s hs
  unfold inwardTime
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])

/-- The affine displacement current with time weight `(1-s)^{d-2}` is, almost everywhere, the integral
against the transposed inward kernel. -/
theorem weightedAffineCurrent_inwardTime_ae_eq {d : ℕ} (hd : 2 ≤ d)
    {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ)
    (hfi : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθi : ∀ i : Fin d, Integrable (fun y => θ y * y i)) :
    weightedAffineCurrent (inwardTime d) f θ =ᵐ[volume]
      fun x i => -∫ z, f z * inwardKernel θ z x i := by
  have ha : Continuous (inwardTime d) := continuous_inwardTime d
  have hai : IntegrableOn (inwardTime d) (Ioc 0 1) := integrableOn_inwardTime d
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, weightedAffineCurrent (inwardTime d) f θ x i =
      -∫ z, f z * inwardKernel θ z x i := by
    have h₁ := integrable_affineDensity_time_source_ae hfm hf
      (hθm.mul (measurable_pi_apply i)) (hθi i) measurableSet_Ioc (fun _ hs => hs.1)
      ha.measurable hai
    have h₂ := integrable_affineDensity_time_source_ae (hfm.mul (measurable_pi_apply i)) (hfi i)
      hθm hθ measurableSet_Ioc (fun _ hs => hs.1) ha.measurable hai
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp only [weightedAffineCurrent, affineAverage]
    simp_rw [← integral_const_mul]
    have hi₁ : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1,
        inwardTime d s * affineDensity f (fun y => θ y * y i) s x z) := hx₁.integral_prod_right
    have hi₂ : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1,
        inwardTime d s * affineDensity (fun y => f y * y i) θ s x z) := hx₂.integral_prod_right
    rw [integral_integral_swap (f := fun s z => inwardTime d s *
      affineDensity f (fun y => θ y * y i) s x z) hx₁,
      integral_integral_swap (f := fun s z => inwardTime d s *
      affineDensity (fun y => f y * y i) θ s x z) hx₂,
      ← integral_sub hi₁ hi₂, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hx₁.prod_left_ae, hx₂.prod_left_ae] with z hz₁ hz₂
    have hj₁ : IntegrableOn (fun s => inwardTime d s *
      affineDensity f (fun y => θ y * y i) s x z) (Ioc 0 1) := hz₁
    have hj₂ : IntegrableOn (fun s => inwardTime d s *
      affineDensity (fun y => f y * y i) θ s x z) (Ioc 0 1) := hz₂
    rw [← integral_sub hj₁ hj₂]
    simp_rw [← mul_sub]
    exact integral_affineDensity_sub_eq_inwardKernel hd f θ x z i
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  exact funext hx

/-- The scalar kernel of the pullback average `P^a`, the transpose of the affine average with weight
`(1-s)^{d-2}`. -/
noncomputable def inwardScalarKernel {d : ℕ} (θ : Vec d → ℝ) (x z : Vec d) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (d - 2) * θ (x + v • (x - z))

theorem integral_affineDensity_eq_inwardScalarKernel {d : ℕ} (hd : 2 ≤ d)
    (f θ : Vec d → ℝ) (x z : Vec d) :
    (∫ s in Ioc (0 : ℝ) 1, inwardTime d s * affineDensity f θ s x z) =
      f z * inwardScalarKernel θ x z := by
  rw [integral_Ioc_eq_reciprocal_ray]
  unfold inwardScalarKernel inwardTime
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [affineDensity]
  rw [abs_neg, abs_of_nonneg (by positivity), inv_inv, inv_pow, inv_inv]
  have hy : z + (1 + v) • (x - z) = x + v • (x - z) := by
    rw [add_smul, one_smul]
    abel
  rw [hy]
  have hc : 1 + v ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hv.le)
  have h1 : 1 - (1 + v)⁻¹ = v / (1 + v) := by field_simp; ring
  have hpow : (1 + v) ^ d = (1 + v) ^ (d - 2) * (1 + v) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [h1, div_pow, hpow]
  field_simp

/-- The affine average with weight `(1-s)^{d-2}` is, almost everywhere, the integral against the
scalar kernel. -/
theorem affineAverage_inwardTime_ae_eq {d : ℕ} (hd : 2 ≤ d) {f θ : Vec d → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hθm : Measurable θ) (hθ : Integrable θ) :
    affineAverage (Ioc 0 1) (inwardTime d) f θ =ᵐ[volume]
      fun x => ∫ z, f z * inwardScalarKernel θ x z := by
  have ha : Continuous (inwardTime d) := continuous_inwardTime d
  have hai : IntegrableOn (inwardTime d) (Ioc 0 1) := integrableOn_inwardTime d
  have h₁ := integrable_affineDensity_time_source_ae hfm hf hθm hθ measurableSet_Ioc
    (fun _ hs => hs.1) ha.measurable hai
  filter_upwards [h₁] with x hx
  simp only [affineAverage]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun s z => inwardTime d s * affineDensity f θ s x z) hx]
  apply integral_congr_ae
  filter_upwards [hx.prod_left_ae] with z hz
  exact integral_affineDensity_eq_inwardScalarKernel hd f θ x z

end IsotropicDrift.Foundations.NeumannForms
