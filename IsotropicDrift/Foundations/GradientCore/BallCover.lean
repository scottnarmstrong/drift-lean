/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic.Linarith

/-! # Covering the small-radius and child sampling regions -/

public section

open PDE MeasureTheory Set Metric
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem eBall_eq_preimage_ball (x : Vec d) (r : ℝ) :
    eBall x r = Internal.toHilbert ⁻¹' ball (Internal.toHilbert x) r := by
  ext y
  change vecEuclideanNorm (y - x) < r ↔
    dist (Internal.toHilbert y) (Internal.toHilbert x) < r
  rw [dist_toHilbert_eq]

/-- Vitali selection for the fivefold cover in Section 8. -/
theorem exists_disjoint_sampling_cover {T : Set (Vec d)} {t : Vec d → ℝ}
    (hpos : ∀ x ∈ T, 0 < t x) {L : ℝ} (hbound : ∀ x ∈ T, t x ≤ L) :
    ∃ J ⊆ T, J.Countable ∧ J.PairwiseDisjoint (fun x => eBall x (t x)) ∧
      T ⊆ ⋃ x : J, eBall (x : Vec d) (5 * t x) := by
  obtain ⟨J, hJT, hdis, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    T (Internal.toHilbert : Vec d → HilbertVec d) t L hbound 5 (by norm_num)
  have hdis' : J.PairwiseDisjoint (fun x => eBall x (t x)) := by
    intro x hx y hy hxy
    change Disjoint (eBall x (t x)) (eBall y (t y))
    rw [eBall_eq_preimage_ball, eBall_eq_preimage_ball]
    exact (hdis hx hy hxy).preimage _
  have hm (x : Vec d) (hx : x ∈ J) : (eBall x (t x)).Nonempty := by
    refine ⟨x, ?_⟩
    rw [eBall_eq_preimage_ball]
    exact mem_ball_self (hpos x (hJT hx))
  refine ⟨J, hJT, hdis'.countable_of_isOpen (fun x _ => isOpen_eBall x (t x)) hm, hdis', ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
  rw [eBall_eq_preimage_ball]
  exact hxy (mem_ball_self (hpos x hx))

/-- The equal-radius cover and volume budget in Section 8. -/
theorem exists_eBall_cover_with_volume {X : Set (Vec d)} {z : Vec d} {r s : ℝ}
    (hX : X ⊆ eBall z r) (hs : 0 < s) (hsr : s ≤ r) :
    ∃ J ⊆ X, J.Countable ∧ X ⊆ (⋃ x : J, eBall (x : Vec d) s) ∧
      (∑' x : J, volume (eBall (x : Vec d) s)) ≤
        ENNReal.ofReal ((6 : ℝ) ^ d) * volume (eBall z r) := by
  let t := s / 5
  have ht : 0 < t := div_pos hs (by norm_num)
  obtain ⟨J, hJX, hcount, hdis, hcover⟩ := exists_disjoint_sampling_cover
    (T := X) (t := fun _ => t) (fun _ _ => ht) (fun _ _ => le_rfl)
  have hst : 5 * t = s := by dsimp only [t]; ring
  have hsub (x : J) : eBall (x : Vec d) t ⊆ eBall z ((6 / 5 : ℝ) * r) := by
    apply eBall_subset_of_norm_add_le
    have hx : vecEuclideanNorm ((x : Vec d) - z) < r := hX (hJX x.property)
    dsimp only [t]
    linarith only [hx, hsr]
  have : Countable J := hcount.to_subtype
  refine ⟨J, hJX, hcount, by simpa only [hst] using hcover, ?_⟩
  have hvol (x : J) : volume (eBall (x : Vec d) s) =
      ENNReal.ofReal ((5 : ℝ) ^ d) * volume (eBall (x : Vec d) t) := by
    rw [← hst]
    exact volume_eBall_dilate _ _ ht (by norm_num)
  simp_rw [hvol]
  rw [ENNReal.tsum_mul_left, ← measure_iUnion (hdis.subtype _ _)
    (fun x : J => (isOpen_eBall (x : Vec d) t).measurableSet)]
  calc
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) * volume (eBall z ((6 / 5 : ℝ) * r)) :=
      mul_le_mul_right (measure_mono (iUnion_subset hsub)) _
    _ = _ := by
      rw [volume_eBall_dilate z z (hs.trans_le hsr) (by norm_num), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (5 : ℝ) * (6 / 5) = 6 by norm_num]

end IsotropicDrift.Foundations.GradientCore

end
