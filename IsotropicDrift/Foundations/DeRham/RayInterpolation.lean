/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.RayChangeOfVariables
public import IsotropicDrift.Foundations.Bogovskii.RoundKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Interpolation coordinates for the supported skew kernel

Writing the observation point as an interpolation of the centre and source
gives the absolutely integrable dual pairings for (e.homotopy).
The vector kernel is the same as the one in `Infra.Bogovskii.RoundKernel`.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The DeRham and Bogovskii modules use the same source-point vector kernel. -/
theorem rayKernel_eq_roundHomotopyKernel {d : ℕ} (θ : Vec d → ℝ) (x z : Vec d) :
    rayKernel θ x z = Bogovskii.roundHomotopyKernel θ x z := rfl

/-- The centre corresponding to the observation point, source point and inward
interpolation time `s`. -/
@[expose] noncomputable def interpolationCentre {d : ℕ} (x z : Vec d) (s : ℝ) : Vec d :=
  dilationRay z x (1 - s)⁻¹

/-- The coefficient in the spatial kernel after using inward interpolation time. -/
@[expose] noncomputable def interpolationWeight (d : ℕ) (s : ℝ) : ℝ :=
  s * ((1 - s) ^ (d + 1))⁻¹

/-- The fractional-linear ray substitution common to both degrees of
the supported operator. -/
theorem integral_reparametrize_source_ray (g : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), g v) =
      ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ 2)⁻¹ * g (s / (1 - s)) := by
  let a : ℝ → ℝ := fun s => s / (1 - s)
  have ha (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have him : Set.image a (Ioo 0 1) = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact div_pos hs.1 (sub_pos.mpr hs.2)
    · intro hv
      have h := show 0 < 1 + v by linarith only [show 0 < v from hv]
      refine ⟨v / (1 + v), ⟨div_pos hv h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
      dsimp only [a]
      have he : 1 - v / (1 + v) = (1 + v)⁻¹ := by
        field_simp
        ring
      rw [he, div_inv_eq_mul, div_mul_cancel₀ _ h.ne']
  have hinj : InjOn a (Ioo 0 1) := by
    intro s hs t ht h
    have he := (div_eq_div_iff (ha s hs) (ha t ht)).mp h
    linarith only [he]
  have hder (s : ℝ) (hs : s ∈ Ioo 0 1) :
      HasDerivWithinAt a ((1 - s) ^ 2)⁻¹ (Ioo 0 1) s := by
    have h := (hasDerivAt_id s).div ((hasDerivAt_id s).const_sub 1) (ha s hs)
    have he : (1 * (1 - s) - s * -1) / (1 - s) ^ 2 = ((1 - s) ^ 2)⁻¹ := by
      rw [show 1 * (1 - s) - s * -1 = 1 by ring, one_div]
    rw [← he]
    exact h.hasDerivWithinAt
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj g]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  dsimp only [a]
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), smul_eq_mul]

/-- The reciprocal-time expression of the density centre. -/
theorem add_div_smul_sub_eq_interpolationCentre {d : ℕ} (x z : Vec d) {s : ℝ} (hs : s < 1) :
    x + (s / (1 - s)) • (x - z) = interpolationCentre x z s := by
  have h : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  ext k
  simp only [interpolationCentre, dilationRay, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- At fixed source and observation, use inward interpolation time for the
skew ray. -/
theorem rayWeight_eq_integral_interpolation {d : ℕ} (hd : 2 ≤ d)
    (θ : Vec d → ℝ) (x z : Vec d) :
    rayWeight θ x z =
      ∫ s in Ioo (0 : ℝ) 1, interpolationWeight d s * θ (interpolationCentre x z s) := by
  unfold rayWeight
  rw [integral_reparametrize_source_ray]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hsone : 1 + s / (1 - s) = (1 - s)⁻¹ := by field_simp [(sub_pos.mpr hs.2).ne']; ring
  dsimp only [interpolationWeight]
  rw [hsone, add_div_smul_sub_eq_interpolationCentre x z hs.2, inv_pow]
  have hpow : (1 - s) ^ (d + 1) = (1 - s) ^ 2 * (1 - s) * (1 - s) ^ (d - 2) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow, mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-- The top-degree Bogovskii kernel has unit reciprocal-time weight. -/
theorem bogovskiiKernel_apply_eq_interpolation {d : ℕ} (hd : 1 ≤ d)
    (θ : Vec d → ℝ) (x z : Vec d) (i : Fin d) :
    Bogovskii.bogovskiiKernel θ x z i =
      (∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (d + 1))⁻¹ * θ (interpolationCentre x z s)) * (x i - z i) := by
  simp only [Bogovskii.bogovskiiKernel, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  congr 1
  rw [integral_reparametrize_source_ray]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hsone : 1 + s / (1 - s) = (1 - s)⁻¹ := by field_simp [(sub_pos.mpr hs.2).ne']; ring
  have hpow : d + 1 = 2 + (d - 1) := by omega
  dsimp only
  rw [hsone, add_div_smul_sub_eq_interpolationCentre x z hs.2, inv_pow, hpow, pow_add, mul_inv, mul_assoc]

/-- Fixing the source and inward time, integration in the observation variable
becomes integration in the averaging centre. -/
theorem integral_comp_interpolationCentre {d : ℕ} (f : Vec d → ℝ) (z : Vec d)
    {s : ℝ} (hs : s < 1) :
    (∫ x, f (interpolationCentre x z s)) = (1 - s) ^ d * ∫ y, f y := by
  have hr : 0 < 1 - s := sub_pos.mpr hs
  simpa only [interpolationCentre, inv_pow, inv_inv] using
    (integral_comp_dilationRay f z (inv_pos.mpr hr))

/-- The observation lies at reciprocal time `s` on the ray from the centre
to the source. -/
theorem dilationRay_interpolationCentre {d : ℕ} (x z : Vec d) {s : ℝ} (hs : s < 1) :
    dilationRay (interpolationCentre x z s) z s = x := by
  have h : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  ext i
  simp only [interpolationCentre, dilationRay, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The inward observation-source displacement is the centre-source
displacement multiplied by `1 - s`. -/
theorem dilationRay_sub_source {d : ℕ} (y z : Vec d) (s : ℝ) :
    dilationRay y z s - z = (1 - s) • (y - z) := by
  ext i
  simp only [dilationRay, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end IsotropicDrift.Foundations.DeRham
