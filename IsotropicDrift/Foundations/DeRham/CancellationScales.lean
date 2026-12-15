/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelCancellation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Small-scale form of the differentiated skew kernel

In the large-ray-time portion of the kernel, use the inverse scale
and change from source to averaging centre. The cancelled profile has
weight (dt/t) with a smooth polynomial factor.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The affine source-to-centre change for the derivative integrand.
The inverse affine map is the dilation used by the scale mixture. -/
theorem integral_profile_source_change {d : ℕ} (g f : Vec d → ℝ) (x : Vec d)
    {v : ℝ} (hv : 0 < v) :
    (∫ z, g (x + v • (x - z)) * f z) =
      (v ^ d)⁻¹ * ∫ y, g y * f ((1 + v⁻¹) • x - v⁻¹ • y) := by
  let F : Vec d → ℝ := fun y => g y * f ((1 + v⁻¹) • x - v⁻¹ • y)
  have hinv (z : Vec d) : (1 + v⁻¹) • x - v⁻¹ • (x + v • (x - z)) = z := by
    rw [add_smul, one_smul, smul_add, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]
    abel
  calc
    _ = ∫ z, F (x + v • (x - z)) := by simp only [F, hinv]
    _ = ∫ z, F (dilationRay x z v) := by
      exact (integral_sub_left_eq_self (fun w : Vec d => F (x + v • w)) volume x).trans
        (integral_sub_right_eq_self (fun w : Vec d => F (x + v • w)) x).symm
    _ = _ := integral_comp_dilationRay F x hv

private theorem image_inv_Ico {V : ℝ} (hV : 1 ≤ V) :
    Set.image (fun t : ℝ => t⁻¹) (Ico V⁻¹ 1) = Ioc 1 V := by
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht₀ := (inv_pos.mpr hV₀).trans_le ht.1
    exact ⟨by simpa only [inv_one] using (inv_lt_inv₀ zero_lt_one ht₀).2 ht.2,
      by simpa only [inv_inv] using (inv_le_inv₀ ht₀ (inv_pos.mpr hV₀)).2 ht.1⟩
  · intro hv
    have hv₀ := zero_lt_one.trans hv.1
    refine ⟨v⁻¹, ⟨(inv_le_inv₀ hV₀ hv₀).2 hv.2, ?_⟩, inv_inv v⟩
    simpa only [inv_one] using (inv_lt_inv₀ hv₀ zero_lt_one).2 hv.1

private theorem reciprocal_scale_factor {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    |-(t ^ 2)⁻¹| * (t⁻¹ * (1 + t⁻¹) ^ (d - 2) * ((t⁻¹) ^ d)⁻¹) =
      t⁻¹ * (1 + t) ^ (d - 2) := by
  have hsum : 1 + t⁻¹ = (1 + t) / t := by
    field_simp
    ring
  rw [abs_neg, abs_of_nonneg (by positivity), hsum, div_pow, inv_pow, inv_inv]
  have hpow : t ^ d = t ^ (d - 2) * t ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp

/-- The cancelled part of the large-time derivative becomes the affinely
dilated scale mixture, with inverse truncation and the exact time weight. -/
theorem integral_large_ray_eq_scale {d : ℕ} (hd : 2 ≤ d)
    (g f : Vec d → ℝ) (x : Vec d) {V : ℝ} (hV : 1 ≤ V) :
    (∫ v in Ioc 1 V, v * (1 + v) ^ (d - 2) *
      (∫ z, g (x + v • (x - z)) * f z)) =
      ∫ t in Ioc V⁻¹ 1, t⁻¹ * (1 + t) ^ (d - 2) *
        (∫ y, g y * f ((1 + t) • x - t • y)) := by
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  let G : ℝ → ℝ := fun v => v * (1 + v) ^ (d - 2) *
    ((v ^ d)⁻¹ * ∫ y, g y * f ((1 + v⁻¹) • x - v⁻¹ • y))
  have hG : Set.EqOn (fun v => v * (1 + v) ^ (d - 2) *
      (∫ z, g (x + v • (x - z)) * f z)) G (Ioc 1 V) := by
    intro v hv
    simp only [G, integral_profile_source_change g f x (zero_lt_one.trans hv.1)]
  rw [setIntegral_congr_fun measurableSet_Ioc hG, ← image_inv_Ico hV]
  have hD (t : ℝ) (ht : t ∈ Ico V⁻¹ 1) :
      HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) (Ico V⁻¹ 1) t :=
    (hasDerivAt_inv ((inv_pos.mpr hV₀).trans_le ht.1).ne').hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hD inv_injective.injOn]
  rw [← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  have ht₀ : 0 < t := (inv_pos.mpr hV₀).trans_le ht.1
  simp only [G, inv_inv, smul_eq_mul]
  let Q := ∫ y, g y * f ((1 + t) • x - t • y)
  calc
    _ = (|-(t ^ 2)⁻¹| * (t⁻¹ * (1 + t⁻¹) ^ (d - 2) * ((t⁻¹) ^ d)⁻¹)) * Q := by
      change |-(t ^ 2)⁻¹| * (t⁻¹ * (1 + t⁻¹) ^ (d - 2) * (((t⁻¹) ^ d)⁻¹ * Q)) = _
      ring
    _ = _ := by rw [reciprocal_scale_factor hd ht₀]

/-- The leading polynomial term in the displacement profile is the
unweighted cancelled affine mixture. -/
theorem integral_principal_ray_eq_scale {d : ℕ} (hd : 1 ≤ d)
    (g f : Vec d → ℝ) (x : Vec d) {V : ℝ} (hV : 1 ≤ V) :
    (∫ v in Ioc 1 V, v ^ (d - 1) * (∫ z, g (x + v • (x - z)) * f z)) =
      ∫ t in Ioc V⁻¹ 1, t⁻¹ * (∫ y, g y * f ((1 + t) • x - t • y)) := by
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  let G : ℝ → ℝ := fun v => v⁻¹ * ∫ y, g y * f ((1 + v⁻¹) • x - v⁻¹ • y)
  have hG : Set.EqOn (fun v => v ^ (d - 1) *
      (∫ z, g (x + v • (x - z)) * f z)) G (Ioc 1 V) := by
    intro v hv
    have hv₀ : 0 < v := zero_lt_one.trans hv.1
    simp only [G, integral_profile_source_change g f x hv₀, ← mul_assoc]
    have hp : v ^ (d - 1) * (v ^ d)⁻¹ = v⁻¹ := by
      have h : d = d - 1 + 1 := by omega
      rw [show v ^ d = v ^ (d - 1) * v by conv_lhs => rw [h, pow_succ]]
      field_simp
    rw [hp]
  rw [setIntegral_congr_fun measurableSet_Ioc hG, ← image_inv_Ico hV]
  have hD (t : ℝ) (ht : t ∈ Ico V⁻¹ 1) :
      HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) (Ico V⁻¹ 1) t :=
    (hasDerivAt_inv ((inv_pos.mpr hV₀).trans_le ht.1).ne').hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hD inv_injective.injOn]
  rw [← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  have ht₀ : 0 < t := (inv_pos.mpr hV₀).trans_le ht.1
  simp only [G, inv_inv, smul_eq_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹),
    ← mul_assoc]
  have h : (t ^ 2)⁻¹ * t = t⁻¹ := by field_simp
  rw [h]

/-- The base-point dependence of the mean-zero profile is affine in the
observed coordinate. The two resulting fixed profiles can be estimated
as separate scale mixtures. -/
theorem displacementDerivativeProfile_eq_sub_fixed {d : ℕ} (θ : Vec d → ℝ)
    (x y : Vec d) (i k : Fin d) :
    displacementDerivativeProfile θ x y i k =
      displacementDerivativeProfile θ 0 y i k - x i * fderiv ℝ θ y (basisVec k) := by
  simp only [displacementDerivativeProfile, Pi.zero_apply, sub_zero]
  ring

end IsotropicDrift.Foundations.DeRham
