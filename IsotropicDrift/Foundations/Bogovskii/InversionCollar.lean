/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.InversionJacobian
public import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Inside and outside collars for the Neumann reflection

The collar coordinates use squared radii. Inversion sends
one collar onto the other, with uniformly bounded Jacobian for any
fixed outer squared radius greater than one.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The exterior part of a thin spherical collar in squared radius. -/
@[expose] def outerSphereCollar {d : ℕ} (b : ℝ) : Set (Vec d) :=
  {x | 1 < vecNormSq x ∧ vecNormSq x < b}

/-- The part of the unit ball mapped by inversion onto its exterior collar. -/
@[expose] def innerSphereCollar {d : ℕ} (b : ℝ) : Set (Vec d) :=
  {x | b⁻¹ < vecNormSq x ∧ vecNormSq x < 1}

private theorem continuous_vecNormSq_native {d : ℕ} : Continuous (vecNormSq (d := d)) := by
  unfold vecNormSq vecDot
  fun_prop

/-- The outer spherical collar is open. -/
theorem isOpen_outerSphereCollar {d : ℕ} (b : ℝ) : IsOpen (outerSphereCollar (d := d) b) :=
  (isOpen_Ioo.preimage continuous_vecNormSq_native)

/-- The inner spherical collar is open. -/
theorem isOpen_innerSphereCollar {d : ℕ} (b : ℝ) : IsOpen (innerSphereCollar (d := d) b) :=
  (isOpen_Ioo.preimage continuous_vecNormSq_native)

/-- Inversion maps points of the outer collar to the inner collar. -/
theorem mapsTo_sphereInversion_outerSphereCollar {d : ℕ} {b : ℝ} (hb : 1 < b) :
    MapsTo (sphereInversion (d := d)) (outerSphereCollar b) (innerSphereCollar b) := by
  intro x hx
  change 1 < vecNormSq x ∧ vecNormSq x < b at hx
  change b⁻¹ < vecNormSq (sphereInversion x) ∧ vecNormSq (sphereInversion x) < 1
  rw [vecNormSq_sphereInversion, ← inv_one (G := ℝ)]
  exact ⟨inv_lt_inv₀ (zero_lt_one.trans hb) (zero_lt_one.trans hx.1) |>.mpr hx.2,
    inv_lt_inv₀ (zero_lt_one.trans hx.1) zero_lt_one |>.mpr hx.1⟩

/-- Inversion maps points of the inner collar to the outer collar. -/
theorem mapsTo_sphereInversion_innerSphereCollar {d : ℕ} {b : ℝ} (hb : 1 < b) :
    MapsTo (sphereInversion (d := d)) (innerSphereCollar b) (outerSphereCollar b) := by
  intro x hx
  change b⁻¹ < vecNormSq x ∧ vecNormSq x < 1 at hx
  have hbp : 0 < b := by linarith
  have hxq := (inv_pos.mpr hbp).trans hx.1
  change 1 < vecNormSq (sphereInversion x) ∧ vecNormSq (sphereInversion x) < b
  rw [vecNormSq_sphereInversion]
  constructor
  · rw [← inv_one (G := ℝ)]
    exact (inv_lt_inv₀ zero_lt_one hxq).mpr hx.2
  · conv_rhs => rw [← inv_inv b]
    exact (inv_lt_inv₀ hxq (inv_pos.mpr hbp)).mpr hx.1

/-- The inner collar is the image of the outer collar. -/
theorem image_sphereInversion_outerSphereCollar {d : ℕ} {b : ℝ} (hb : 1 < b) :
    Set.image sphereInversion (outerSphereCollar (d := d) b) = innerSphereCollar b := by
  refine Subset.antisymm (mapsTo_sphereInversion_outerSphereCollar hb).image_subset ?_
  intro x hx
  exact ⟨sphereInversion x, mapsTo_sphereInversion_innerSphereCollar hb hx, sphereInversion_involutive x⟩

/-- The outer collar is the image of the inner collar. -/
theorem image_sphereInversion_innerSphereCollar {d : ℕ} {b : ℝ} (hb : 1 < b) :
    Set.image sphereInversion (innerSphereCollar (d := d) b) = outerSphereCollar b := by
  refine Subset.antisymm (mapsTo_sphereInversion_innerSphereCollar hb).image_subset ?_
  intro x hx
  exact ⟨sphereInversion x, mapsTo_sphereInversion_outerSphereCollar hb hx, sphereInversion_involutive x⟩

/-- The inner collar lies in the open unit ball. -/
theorem innerSphereCollar_subset_unitBall {d : ℕ} {b : ℝ} :
    innerSphereCollar (d := d) b ⊆ euclideanBall (0 : Vec d) 1 := by
  intro x hx
  have hx' : vecNormSq x < 1 := hx.2
  refine (mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one).mpr ?_
  rw [sub_zero]
  have hq := vecEuclideanNorm_sq x
  nlinarith [vecEuclideanNorm_nonneg x]

/-- Inversion is nonsingular on measurable sets away from the origin,
in its weighted change-of-variables formula for nonnegative functions. -/
theorem lintegral_image_sphereInversion {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (hU₀ : 0 ∉ U) (f : Vec d → ℝ≥0∞) :
    (∫⁻ x in Set.image sphereInversion U, f x) =
      ∫⁻ x in U, ENNReal.ofReal (((vecNormSq x)⁻¹) ^ d) * f (sphereInversion x) := by
  have hn (x : Vec d) (hx : x ∈ U) : x ≠ 0 := fun he => hU₀ (he ▸ hx)
  have hD (x : Vec d) (hx : x ∈ U) :
      HasFDerivWithinAt sphereInversion (fderiv ℝ sphereInversion x) U x :=
    ((contDiffOn_sphereInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds (hn x hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hD
    sphereInversion_involutive.injective.injOn f]
  apply setLIntegral_congr_fun hU
  intro x hx
  dsimp only
  rw [abs_det_fderiv_sphereInversion (hn x hx)]

/-- Pullback from the inner collar to the outer collar multiplies
nonnegative integral bounds by at most the outer squared radius to
the power of the dimension. -/
theorem lintegral_comp_sphereInversion_outer_le {d : ℕ} {b : ℝ} (hb : 1 < b)
    (f : Vec d → ℝ≥0∞) (hf : AEMeasurable f (volume.restrict (innerSphereCollar b))) :
    (∫⁻ x in outerSphereCollar b, f (sphereInversion x)) ≤
      ENNReal.ofReal (b ^ d) * ∫⁻ x in innerSphereCollar b, f x := by
  have hZ : (0 : Vec d) ∉ innerSphereCollar b := by
    intro hx
    have H : b⁻¹ < vecNormSq (0 : Vec d) := hx.1
    rw [show vecNormSq (0 : Vec d) = 0 from vecNormSq_eq_zero_iff.mpr rfl] at H
    exact (not_lt_of_ge (inv_nonneg.mpr (by linarith : 0 ≤ b))) H
  have hU := (isOpen_innerSphereCollar (d := d) b).measurableSet
  have H := lintegral_image_sphereInversion hU hZ (fun x => f (sphereInversion x))
  rw [image_sphereInversion_innerSphereCollar hb] at H
  simp only [sphereInversion_involutive _] at H
  rw [H, ← lintegral_const_mul'' _ hf]
  apply setLIntegral_mono' hU
  intro x hx
  have hbp : 0 < b := by linarith
  have hx' : b⁻¹ < vecNormSq x := hx.1
  have hxq := (inv_pos.mpr hbp).trans hx'
  have hi : (vecNormSq x)⁻¹ ≤ b := by
    rw [← inv_inv b]
    exact (inv_lt_inv₀ hxq (inv_pos.mpr hbp)).mpr hx' |>.le
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hxq.le) hi d)) _

end IsotropicDrift.Foundations.Bogovskii
