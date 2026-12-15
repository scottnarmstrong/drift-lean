/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RayTimeIntegrability
import PDEFoundation.PDE.DGNM.ScalingMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial change of variables for the ray and its absolute integral

Section 4 of an earlier version. The fixed-time change of
variables transfers integrability as well as the signed integral.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The original signed integrand without the exterior centre integral. -/
@[expose] def skewCentreIntegrand {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d) (x y : Vec d)
    (i j : Fin d) (t : ℝ) : ℝ :=
  -(θ y * DeRham.skewRayIntegrand J y t x i j)

/-- The signed integrand after changing the centre variable to the source. -/
@[expose] noncomputable def skewSourceIntegrand {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d) (x z : Vec d)
    (i j : Fin d) (t : ℝ) : ℝ :=
  skewTimeDensity θ x z t * ((x i - z i) * J z j - (x j - z j) * J z i)

private theorem dilationRay_centre {d : ℕ} (y x : Vec d) (t : ℝ) :
    DeRham.dilationRay y x t = (t - 1) • (x - y) + x := by
  ext k
  simp only [DeRham.dilationRay, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem skewCentre_eq_scaled_source {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d) (x y : Vec d)
    (i j : Fin d) {t : ℝ} (ht : 1 < t) :
    skewCentreIntegrand θ J x y i j t =
      (t - 1) ^ d * skewSourceIntegrand θ J x (DeRham.dilationRay y x t) i j t := by
  let r := t - 1
  let z := DeRham.dilationRay y x t
  have hr : 0 < r := sub_pos.mpr ht
  have hz : z = r • (x - y) + x := dilationRay_centre y x t
  have hc : x + r⁻¹ • (x - z) = y := by
    rw [hz, show x - (r • (x - y) + x) = -(r • (x - y)) by abel,
      smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    abel
  have hco (k : Fin d) : x k - z k = -r * (x k - y k) := by
    rw [hz]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  change -(θ y * (t ^ (d - 2) * ((x i - y i) * J z j - (x j - y j) * J z i))) =
    r ^ d * (t ^ (d - 2) * (r ^ (d + 1))⁻¹ * θ (x + r⁻¹ • (x - z)) *
      ((x i - z i) * J z j - (x j - z j) * J z i))
  rw [hc, hco i, hco j, pow_succ]
  field_simp [hr.ne']
  ring

private theorem integral_comp_dilationRay_centre {d : ℕ} (g : Vec d → ℝ) (x : Vec d) {t : ℝ} (ht : 1 < t) :
    (∫ y, g (DeRham.dilationRay y x t)) = ((t - 1) ^ d)⁻¹ * ∫ z, g z := by
  have hr : 0 < t - 1 := sub_pos.mpr ht
  simp_rw [dilationRay_centre]
  rw [integral_sub_left_eq_self (fun y : Vec d => g ((t - 1) • y + x)) volume x]
  have hW : translateSet x ((t - 1) • (univ : Set (Vec d))) = univ := by
    rw [smul_set_univ₀ hr.ne']
    ext y
    simp only [mem_translateSet_iff_sub_mem, mem_univ]
  simpa only [hW, setIntegral_univ] using DGNM.setIntegral_comp_affineScale x hr univ g

/-- The absolute integrals agree at each time (t>1). -/
theorem integral_abs_skewCentreIntegrand {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d)
    (i j : Fin d) {t : ℝ} (ht : 1 < t) :
    (∫ y, |skewCentreIntegrand θ J x y i j t|) = ∫ z, |skewSourceIntegrand θ J x z i j t| := by
  have hr : 0 < t - 1 := sub_pos.mpr ht
  simp_rw [skewCentre_eq_scaled_source θ J x _ i j ht, abs_mul, abs_of_pos (pow_pos hr d)]
  rw [integral_const_mul,
    integral_comp_dilationRay_centre (fun z => |skewSourceIntegrand θ J x z i j t|) x ht, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]

/-- A source slice that is integrable gives an integrable centre slice. -/
theorem integrable_skewCentreIntegrand {d : ℕ} (θ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d)
    (i j : Fin d) {t : ℝ} (ht : 1 < t)
    (h : Integrable (fun z => skewSourceIntegrand θ J x z i j t)) :
    Integrable (fun y => skewCentreIntegrand θ J x y i j t) := by
  have hr : 0 < t - 1 := sub_pos.mpr ht
  have hW : translateSet x ((t - 1) • (univ : Set (Vec d))) = univ := by
    rw [smul_set_univ₀ hr.ne']
    ext y
    simp only [mem_translateSet_iff_sub_mem, mem_univ]
  have h' := DGNM.integrableOn_comp_affineScale x hr (V := univ)
    (g := fun z => skewSourceIntegrand θ J x z i j t) (by
      simpa only [hW, integrableOn_univ] using h)
  rw [integrableOn_univ] at h'
  simp_rw [skewCentre_eq_scaled_source θ J x _ i j ht, dilationRay_centre]
  exact (h'.comp_sub_left x).const_mul _

end IsotropicDrift.Foundations.Bogovskii
