/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
import PDEFoundation.Ambient.HilbertVec
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Radial inversion for round-hole collars

The unit-sphere inversion exchanges two collars in the separated-hole estimate
for the annular Poincaré estimates. The Euclidean distance identity is transported through the
internal Hilbert realization.
-/

public section

open Set MeasureTheory
open scoped NNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- Inversion through the unit sphere, with the centre mapped to itself. -/
@[expose] noncomputable def unitInversion (x : Vec d) : Vec d := (vecNormSq x)⁻¹ • x

private theorem toHilbertVec_unitInversion (x : Vec d) :
    (unitInversion x).toHilbertVec = EuclideanGeometry.inversion 0 1 x.toHilbertVec := by
  rw [EuclideanGeometry.inversion, dist_eq_norm, sub_zero,
    ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec, one_div, inv_pow, vecEuclideanNorm_sq]
  simp only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero]
  rfl

/-- Unit inversion preserves the intended native vector space and is measurable on it. -/
theorem measurable_unitInversion : Measurable (unitInversion (d := d)) := by
  have h : Measurable (fun x : Vec d => ((vecEuclideanNorm x) ^ 2)⁻¹ • x) :=
    ((continuous_vecEuclideanNorm (d := d)).measurable.pow_const 2 |>.inv).smul measurable_id
  change Measurable (fun x : Vec d => (vecNormSq x)⁻¹ • x)
  simpa only [vecEuclideanNorm_sq] using h

/-- Inversion is smooth away from its centre. -/
theorem contDiffOn_unitInversion :
    ContDiffOn ℝ 1 (unitInversion (d := d)) ({0}ᶜ : Set (Vec d)) := by
  have hc : ContDiff ℝ 1 (fun x : Vec d => vecNormSq x) := by
    simpa only [euclideanSqDist, sub_zero] using
      ((contDiff_euclideanSqDist_left (0 : Vec d)).of_le (by simp) :
        ContDiff ℝ 1 (fun x => euclideanSqDist x 0))
  change ContDiffOn ℝ 1 (fun x : Vec d => (vecNormSq x)⁻¹ • x) ({0}ᶜ : Set (Vec d))
  refine (hc.contDiffOn.inv (s := ({0}ᶜ : Set (Vec d))) ?_).smul contDiffOn_id
  intro x hx he
  exact hx (Set.mem_singleton_iff.mpr (vecNormSq_eq_zero he))

/-- On a sphere the unit inversion replaces the radius by its reciprocal. -/
theorem vecEuclideanNorm_unitInversion (x : Vec d) :
    vecEuclideanNorm (unitInversion x) = (vecEuclideanNorm x)⁻¹ := by
  rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec, toHilbertVec_unitInversion,
    ← dist_zero_right, EuclideanGeometry.dist_inversion_center, one_pow, one_div, dist_zero_right,
    ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]

/-- Unit inversion is involutive, including at the centre. -/
theorem unitInversion_involutive : Function.Involutive (unitInversion (d := d)) := by
  intro x
  have h := EuclideanGeometry.inversion_inversion (0 : HilbertVec d) one_ne_zero x.toHilbertVec
  rw [← toHilbertVec_unitInversion, ← toHilbertVec_unitInversion] at h
  exact congrArg HilbertVec.toVec h

/-- The inner reciprocal collar is mapped into the corresponding exterior collar. -/
theorem mapsTo_unitInversion_roundAnnulus {q : ℝ} (hq : 1 < q) :
    MapsTo unitInversion (roundAnnulus (0 : Vec d) q⁻¹ 1) (roundAnnulus 0 1 q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  intro x hx
  rw [mem_roundAnnulus (inv_nonneg.mpr hq0.le) zero_lt_one, sub_zero] at hx
  rw [mem_roundAnnulus zero_le_one hq0, sub_zero, vecEuclideanNorm_unitInversion]
  have hx0 : 0 < vecEuclideanNorm x := (inv_pos.mpr hq0).trans hx.1
  refine ⟨one_lt_inv_iff₀.mpr ⟨hx0, hx.2⟩, ?_⟩
  rw [← one_div, div_lt_iff₀ hx0]
  have hh := mul_lt_mul_of_pos_left hx.1 hq0
  rwa [mul_inv_cancel₀ hq0.ne'] at hh

private theorem dist_toHilbertVec (x y : Vec d) :
    dist x.toHilbertVec y.toHilbertVec = vecEuclideanNorm (x - y) := by
  rw [dist_eq_norm, HilbertVec.norm_eq_vecEuclideanNorm]
  rfl

/-- The inverse of the fill map is uniformly Lipschitz on the exterior of the unit sphere.
The product metric is used only for the volume estimate. -/
theorem lipschitzOnWith_unitInversion_exterior :
    LipschitzOnWith (NNReal.sqrt (d : ℝ≥0)) (unitInversion (d := d)) {x | 1 ≤ vecEuclideanNorm x} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : 1 ≤ vecEuclideanNorm x := hx
  have hy' : 1 ≤ vecEuclideanNorm y := hy
  have nx : x.toHilbertVec ≠ 0 := by
    intro he
    have := (Vec.vecEuclideanNorm_eq_norm_toHilbertVec x)
    rw [he, norm_zero] at this
    linarith
  have ny : y.toHilbertVec ≠ 0 := by
    intro he
    have := (Vec.vecEuclideanNorm_eq_norm_toHilbertVec y)
    rw [he, norm_zero] at this
    linarith
  have hdist := EuclideanGeometry.dist_inversion_inversion nx ny (1 : ℝ)
  rw [← toHilbertVec_unitInversion, ← toHilbertVec_unitInversion, dist_toHilbertVec,
    dist_toHilbertVec, dist_zero_right, dist_zero_right,
    ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec,
    one_pow] at hdist
  rw [dist_eq_norm, dist_eq_norm]
  calc
    _ ≤ vecEuclideanNorm (unitInversion x - unitInversion y) := norm_le_vecEuclideanNorm _
    _ ≤ vecEuclideanNorm (x - y) := by
      rw [hdist]
      apply mul_le_of_le_one_left (vecEuclideanNorm_nonneg _)
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hx' hy') (by positivity)
    _ ≤ _ := by
      simpa only [Real.coe_sqrt, NNReal.coe_natCast] using
        vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - y)

end IsotropicDrift.Foundations.Poincare
