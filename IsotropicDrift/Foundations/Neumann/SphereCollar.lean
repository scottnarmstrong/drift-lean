/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SphereInversion
public import IsotropicDrift.Foundations.Neumann.SmoothPullbackMeasure

/-!
# Spherical collar change of variables

The inversion sends each radial collar to its reciprocal collar. These
bounds control the reflected value, gradient, and flux in the curved-wall
Neumann problem from Section 4 of an earlier version.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- A positive inner radius excludes the center. -/
theorem ne_zero_of_mem_positive_shell {a b : ℝ} (ha : 0 < a)
    {x : Vec d} (hx : x ∈ roundAnnulus 0 a b) : x ≠ 0 := by
  have hl : a < vecEuclideanNorm (x - 0) := hx.1
  rintro rfl
  rw [sub_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hl
  exact (ha.trans hl).false

/-- The inversion is Borel measurable, including its value at the center. -/
theorem measurable_sphereInversion (r : ℝ) : Measurable (sphereInversion (d := d) r) :=
  (measurable_const.div continuous_vecNormSq.measurable).smul measurable_id

/-- Inversion maps the shell with radii a and b into the shell with
radii r²/b and r²/a. -/
theorem sphereInversion_mapsTo_roundAnnulus {r a b : ℝ} (hr : r ≠ 0) (ha : 0 < a) :
    MapsTo (sphereInversion (d := d) r) (roundAnnulus 0 a b)
      (roundAnnulus 0 (r ^ 2 / b) (r ^ 2 / a)) := by
  intro x hx
  have hne := ne_zero_of_mem_positive_shell ha hx
  have hxl : a < vecEuclideanNorm (x - 0) := hx.1
  have hxu : vecEuclideanNorm (x - 0) < b := hx.2
  rw [sub_zero] at hxl hxu
  let n := vecEuclideanNorm x
  have hn : 0 < n := ha.trans hxl
  have hb : 0 < b := hn.trans hxu
  change r ^ 2 / b < vecEuclideanNorm (sphereInversion r x - 0) ∧
    vecEuclideanNorm (sphereInversion r x - 0) < r ^ 2 / a
  rw [sub_zero, vecEuclideanNorm_sphereInversion r hne]
  have hr' : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  exact ⟨div_lt_div_of_pos_left hr' hn hxu, div_lt_div_of_pos_left hr' ha hxl⟩

/-- The reciprocal shell is exactly the image, since inversion is its own inverse. -/
theorem sphereInversion_image_roundAnnulus {r a b : ℝ} (hr : r ≠ 0)
    (ha : 0 < a) (hb : 0 < b) :
    Set.image (sphereInversion (d := d) r) (roundAnnulus 0 a b) =
      roundAnnulus 0 (r ^ 2 / b) (r ^ 2 / a) := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact sphereInversion_mapsTo_roundAnnulus hr ha hx
  · intro x hx
    refine ⟨sphereInversion r x, ?_, sphereInversion_sphereInversion r hr x⟩
    have h := sphereInversion_mapsTo_roundAnnulus hr (div_pos (sq_pos_of_ne_zero hr) hb) hx
    have hA : r ^ 2 / (r ^ 2 / a) = a := by field_simp
    have hB : r ^ 2 / (r ^ 2 / b) = b := by field_simp
    rwa [hA, hB] at h

/-- On a centered shell, the pushforward volume is dominated by the
reciprocal shell's volume times the maximum inverse Jacobian. -/
theorem map_volumeOn_sphereInversion_le {r a b : ℝ} (hr : r ≠ 0)
    (ha : 0 < a) (hb : 0 < b) :
    Measure.map (sphereInversion (d := d) r) (volumeOn (roundAnnulus 0 a b)) ≤
      ENNReal.ofReal ((r ^ 2 / (r ^ 2 / b) ^ 2) ^ d) •
        volumeOn (roundAnnulus 0 (r ^ 2 / b) (r ^ 2 / a)) := by
  let V := roundAnnulus (0 : Vec d) (r ^ 2 / b) (r ^ 2 / a)
  have hc : 0 < r ^ 2 / b := div_pos (sq_pos_of_ne_zero hr) hb
  have hD (x : Vec d) (hx : x ∈ V) :
      HasFDerivWithinAt (sphereInversion r) (fderiv ℝ (sphereInversion r) x) V x :=
    (hasFDerivAt_sphereInversion r
      (ne_zero_of_mem_positive_shell hc hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  refine map_volumeOn_le_of_inverse_jacobian (isOpen_roundAnnulus ..).measurableSet
    (measurable_sphereInversion r) (measurable_sphereInversion r) ?_
    (fun y _ => sphereInversion_sphereInversion r hr y) (fderiv ℝ (sphereInversion r)) hD ?_
  · rw [sphereInversion_image_roundAnnulus hr hc (div_pos (sq_pos_of_ne_zero hr) ha)]
    congr 1 <;> field_simp
  · intro x hx
    rw [abs_det_fderiv_sphereInversion r (ne_zero_of_mem_positive_shell hc hx)]
    have hl : r ^ 2 / b < vecEuclideanNorm (x - 0) := hx.1
    rw [sub_zero] at hl
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (div_nonneg (sq_nonneg r) (vecNormSq_nonneg x))
    refine div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos hc) ?_
    rw [← vecEuclideanNorm_sq]
    exact pow_le_pow_left₀ hc.le hl.le 2

/-- Inversion has the exact Euclidean conformal derivative bound on a shell
separated from the center. -/
theorem vecEuclideanNorm_fderiv_sphereInversion_le {r a b : ℝ} (ha : 0 < a)
    {x : Vec d} (hx : x ∈ roundAnnulus (0 : Vec d) a b) (v : Vec d) :
    vecEuclideanNorm (fderiv ℝ (sphereInversion r) x v) ≤
      (r ^ 2 / a ^ 2) * vecEuclideanNorm v := by
  have hn := ne_zero_of_mem_positive_shell ha hx
  have hnorm : vecEuclideanNorm (normalReflection x v) = vecEuclideanNorm v := by
    change Real.sqrt (vecDot (normalReflection x v) (normalReflection x v)) = Real.sqrt (vecDot v v)
    rw [vecDot_normalReflection_normalReflection hn]
  rw [(hasFDerivAt_sphereInversion r hn).fderiv, smul_apply, vecEuclideanNorm_smul,
    abs_of_nonneg (div_nonneg (sq_nonneg r) (vecNormSq_nonneg x)), hnorm]
  have hl : a < vecEuclideanNorm (x - 0) := hx.1
  rw [sub_zero] at hl
  apply mul_le_mul_of_nonneg_right _ (vecEuclideanNorm_nonneg _)
  refine div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos ha) ?_
  rw [← vecEuclideanNorm_sq]
  exact pow_le_pow_left₀ ha.le hl.le 2

end IsotropicDrift.Foundations.Neumann
