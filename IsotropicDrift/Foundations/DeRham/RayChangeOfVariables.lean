/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayIdentity
public import IsotropicDrift.Foundations.DeRham.RayKernel
public import PDEFoundation.Measure.AffineVolume
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Affine changes of variables for the supported skew homotopy

The two spatial changes of variables in the proof of (e.homotopy) in
Section 4 of an earlier version, for the far endpoint and for the averaging centre.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem integral_smul_vec {d : ℕ} (f : Vec d → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f (r • x)) = (r ^ d)⁻¹ * ∫ z, f z := by
  simpa only [setIntegral_univ, smul_set_univ₀ hr.ne', smul_eq_mul] using
    setIntegral_comp_smul_of_pos hr univ f

/-- Spatial volume change under a positive affine dilation. -/
theorem integral_comp_dilationRay {d : ℕ} (f : Vec d → ℝ) (y : Vec d)
    {T : ℝ} (hT : 0 < T) :
    (∫ x, f (dilationRay y x T)) = (T ^ d)⁻¹ * ∫ z, f z := by
  calc
    _ = ∫ x : Vec d, f (y + T • x) := by
      exact integral_sub_right_eq_self (fun x : Vec d => f (y + T • x)) y
    _ = (T ^ d)⁻¹ * ∫ z : Vec d, f (y + z) := integral_smul_vec (fun z => f (y + z)) hT
    _ = _ := by rw [integral_add_left_eq_self]

/-- The far endpoint tested against a bounded function acquires exactly a
factor of T⁻¹ after the spatial change of variables. -/
theorem integral_dilationRay_endpoint {d : ℕ} (hd : 1 ≤ d)
    (f φ : Vec d → ℝ) (y : Vec d) {T : ℝ} (hT : 0 < T) :
    (∫ x, (T ^ (d - 1) * f (dilationRay y x T)) * φ x) =
      T⁻¹ * ∫ z, f z * φ (dilationRay y z T⁻¹) := by
  have hinv (x : Vec d) : dilationRay y (dilationRay y x T) T⁻¹ = x := by
    simp only [dilationRay, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hT.ne',
      one_smul, add_sub_cancel]
  have hp : T ^ (d - 1) * (T ^ d)⁻¹ = T⁻¹ := by
    have hexp : d = (d - 1) + 1 := by omega
    rw [show T ^ d = T ^ (d - 1) * T by conv_lhs => rw [hexp, pow_succ]]
    field_simp [hT.ne']
  calc
    _ = T ^ (d - 1) * ∫ x, f (dilationRay y x T) *
        φ (dilationRay y (dilationRay y x T) T⁻¹) := by
      simp only [hinv, ← integral_const_mul, mul_assoc]
    _ = _ := by
      rw [integral_comp_dilationRay (fun z => f z * φ (dilationRay y z T⁻¹)) y hT,
        ← mul_assoc, hp]

/-- Quantitative version of the distributional disappearance of the far
endpoint, for any bounded test and integrable current component. -/
theorem abs_integral_dilationRay_endpoint_le {d : ℕ} (hd : 1 ≤ d)
    {f φ : Vec d → ℝ} (hf : Integrable f)
    {B T : ℝ} (hT : 0 < T) (y : Vec d) (hB : ∀ x, |φ x| ≤ B) :
    |∫ x, (T ^ (d - 1) * f (dilationRay y x T)) * φ x| ≤
      T⁻¹ * (B * ∫ z, |f z|) := by
  rw [integral_dilationRay_endpoint hd f φ y hT, abs_mul, abs_of_pos (inv_pos.mpr hT)]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (inv_nonneg.mpr hT.le)
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => abs_nonneg _
  · simpa only [Real.norm_eq_abs] using hf.norm.const_mul B
  · exact ae_of_all _ fun z => by
      change |f z * φ (dilationRay y z T⁻¹)| ≤ B * |f z|
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

/-- For fixed ray time t > 1, changing the averaging centre to the source
gives the spatial kernel with its sign and full Jacobian factor. -/
theorem integral_skewRayIntegrand_centre_change {d : ℕ}
    (θ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d) {t : ℝ} (ht : 1 < t)
    (i j : Fin d) :
    (∫ y, -(θ y * skewRayIntegrand J y t x i j)) =
      (t ^ (d - 2) * ((t - 1) ^ (d + 1))⁻¹) *
        ∫ z, θ (x + (t - 1)⁻¹ • (x - z)) *
          ((x i - z i) * J z j - (x j - z j) * J z i) := by
  let r := t - 1
  have hr : 0 < r := sub_pos.mpr ht
  let g : Vec d → ℝ := fun z => θ (x + r⁻¹ • (x - z)) *
    ((x i - z i) * J z j - (x j - z j) * J z i)
  have heq (y : Vec d) : dilationRay y x t = x + r • (x - y) := by
    ext k
    simp only [dilationRay, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hy (y : Vec d) : x + r⁻¹ • (x - dilationRay y x t) = y := by
    rw [heq, sub_add_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    abel
  have hc (y : Vec d) (k : Fin d) :
      x k - dilationRay y x t k = -r * (x k - y k) := by
    rw [heq]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hpt (y : Vec d) :
      -(θ y * skewRayIntegrand J y t x i j) =
        t ^ (d - 2) * r⁻¹ * g (dilationRay y x t) := by
    dsimp only [g, skewRayIntegrand]
    rw [hy, hc, hc]
    field_simp [hr.ne']
    ring
  have hchange : (∫ y, g (dilationRay y x t)) = (r ^ d)⁻¹ * ∫ z, g z := by
    simp_rw [heq]
    calc
      _ = ∫ y : Vec d, g (x + r • y) :=
        integral_sub_left_eq_self (fun y : Vec d => g (x + r • y)) volume x
      _ = (r ^ d)⁻¹ * ∫ z : Vec d, g (x + z) := integral_smul_vec (fun z => g (x + z)) hr
      _ = _ := by rw [integral_add_left_eq_self]
  simp_rw [hpt]
  rw [integral_const_mul, hchange, ← mul_assoc, mul_assoc (t ^ (d - 2)), ← mul_inv, mul_comm r,
    ← pow_succ]

/-- The substitution v = (t − 1)⁻¹ converts the time Jacobian of the
centre change into the weight in the manuscript's source-point kernel. -/
theorem rayWeight_eq_integral_ray_time {d : ℕ} (hd : 2 ≤ d)
    (θ : Vec d → ℝ) (x z : Vec d) :
    rayWeight θ x z =
      ∫ t in Ioi (1 : ℝ), t ^ (d - 2) * ((t - 1) ^ (d + 1))⁻¹ *
        θ (x + (t - 1)⁻¹ • (x - z)) := by
  let f : ℝ → ℝ := fun t => (t - 1)⁻¹
  let g : ℝ → ℝ := fun v => v * (1 + v) ^ (d - 2) * θ (x + v • (x - z))
  have himage : Set.image f (Ioi (1 : ℝ)) = Ioi (0 : ℝ) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact inv_pos.mpr (sub_pos.mpr ht)
    · intro hv
      exact ⟨1 + v⁻¹, lt_add_of_pos_right _ (inv_pos.mpr hv), by simp [f]⟩
  have hinj : InjOn f (Ioi (1 : ℝ)) := by
    intro a _ b _ hab
    exact sub_left_inj.mp (inv_injective hab)
  have hderiv (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      HasDerivWithinAt f (-((t - 1) ^ 2)⁻¹) (Ioi 1) t := by
    have h₁ : HasDerivAt (fun r : ℝ => r - 1) 1 t := hasDerivAt_id t |>.sub_const 1
    have h₂ := h₁.inv (sub_pos.mpr ht).ne'
    rw [neg_div, one_div] at h₂
    exact h₂.hasDerivWithinAt
  change (∫ v in Ioi (0 : ℝ), g v) = _
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  let r := t - 1
  have hr : 0 < r := sub_pos.mpr ht
  have hone : 1 + r⁻¹ = t / r := by
    apply (eq_div_iff hr.ne').2
    rw [add_mul, one_mul, inv_mul_cancel₀ hr.ne']
    exact sub_add_cancel t 1
  change |-(r ^ 2)⁻¹| * (r⁻¹ * (1 + r⁻¹) ^ (d - 2) * θ (x + r⁻¹ • (x - z))) =
    t ^ (d - 2) * (r ^ (d + 1))⁻¹ * θ (x + r⁻¹ • (x - z))
  rw [abs_neg, abs_of_nonneg (by positivity), hone, div_pow]
  have hpow : r ^ (d + 1) = (r ^ (d - 2) * r) * r ^ 2 := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow, mul_inv, mul_inv, div_eq_mul_inv]
  ring

end IsotropicDrift.Foundations.DeRham
