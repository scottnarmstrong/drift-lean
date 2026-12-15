/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.CrescentGeometry

/-!
# Segment bounds for the physical crescent walls

The quadratic defining functions in Section 4 of an earlier version, have a
uniform bound on their error from affine interpolation. The inward slack
in each reference cap then controls the full segment on the physical shell.
-/

public section

open PDE Set Metric

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem vecNormSq_segmentBlend (v w : Vec d) (t : ℝ) :
    vecNormSq (segmentBlend v t w) =
      t * vecNormSq v + (1 - t) * vecNormSq w - t * (1 - t) * vecNormSq (v - w) := by
  simp only [segmentBlend_eq_smul_add, vecNormSq_eq_sum_sq, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem quadratic_segment_defect {q c t : ℝ} {v w : Vec d} (ℓ : Vec d →L[ℝ] ℝ)
    (hq : q ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    let f := fun x => ℓ x + q * vecNormSq x + c
    t * f v + (1 - t) * f w - (d : ℝ) * t * (1 - t) * dist v w ^ 2 ≤
      f (segmentBlend v t w) := by
  dsimp only
  have hvw : 0 ≤ vecNormSq (v - w) := vecNormSq_nonneg _
  have hq' : q * vecNormSq (v - w) ≤ (d : ℝ) * dist v w ^ 2 := by
    rw [dist_eq_norm]
    exact (mul_le_of_le_one_left hvw hq).trans (vecNormSq_le_natCast_mul_norm_sq _)
  have h := mul_le_mul_of_nonneg_left hq' (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have he : ℓ (segmentBlend v t w) = (1 - t) * ℓ w + t * ℓ v := by
    rw [segmentBlend_eq_smul_add, map_add, map_smul, map_smul]
    rfl
  rw [vecNormSq_segmentBlend, he]
  linarith only [h]

/-- With parent curvature at most one in each row, the same segment-defect
constant works for the entire family of defining functions. -/
theorem crescentWall_segment_defect (J : Finset (Fin d))
    (a : (Vec d →L[ℝ] Vec d) × Vec d) (hβ : ‖a.2‖ ≤ 1)
    (i : Bool ⊕ Fin d) (v w : Vec d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * crescentWall J a i v + (1 - t) * crescentWall J a i w -
        (d : ℝ) * t * (1 - t) * dist v w ^ 2 ≤
      crescentWall J a i (segmentBlend v t w) := by
  rcases i with b | i
  · cases b
    · simpa only [crescentWall, zero_apply, one_mul, zero_add,
        sub_eq_add_neg] using
        (quadratic_segment_defect (q := 1) (c := -1) (v := v) (w := w) 0 le_rfl ht)
    · simpa only [crescentWall, zero_apply, neg_one_mul, zero_add,
        neg_add_eq_sub] using
        (quadratic_segment_defect (q := -1) (c := 4) (v := v) (w := w) 0 (by norm_num) ht)
  · by_cases hi : i ∈ J
    · have habs : |a.2 i| ≤ ‖a.2‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm a.2 i
      have hb : a.2 i ≤ 1 := (le_abs_self _).trans (habs.trans hβ)
      simpa only [crescentWall, ite_eq_left hi, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, add_zero] using
        (quadratic_segment_defect (q := a.2 i) (c := 0) (v := v) (w := w)
          ((ContinuousLinearMap.proj i).comp a.1) hb ht)
    · simpa only [crescentWall, ite_eq_right hi, zero_apply,
        zero_mul, zero_add] using
        (quadratic_segment_defect (q := 0) (c := 1) (v := v) (w := w) 0 zero_le_one ht)

end IsotropicDrift.Foundations.Neumann
