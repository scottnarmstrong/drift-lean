/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Interior

/-!
# Euclidean distance to the exterior

Section 4 of an earlier version. The exterior fill uses round balls on the scale
of the distance to the exterior. This distance uses the explicit Euclidean
norm on `Vec d`.
-/

public section

open Set PDE

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)}

/-- The Euclidean distance to a set of exterior data. -/
@[expose] noncomputable def exteriorDepth (E : Set (Vec d)) (x : Vec d) : ℝ :=
  sInf (Set.image (fun y => vecEuclideanNorm (x - y)) E)

private theorem bddBelow_exterior_norms (E : Set (Vec d)) (x : Vec d) :
    BddBelow (Set.image (fun y => vecEuclideanNorm (x - y)) E) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact vecEuclideanNorm_nonneg (x - y)⟩

/-- The exterior distance is bounded above by the distance to each exterior point. -/
theorem exteriorDepth_le_of_mem {x y : Vec d} (hy : y ∈ E) :
    exteriorDepth E x ≤ vecEuclideanNorm (x - y) :=
  csInf_le (bddBelow_exterior_norms E x) (mem_image_of_mem _ hy)

/-- Any uniform lower bound for the Euclidean distances to exterior points
is a lower bound for the exterior distance. -/
theorem le_exteriorDepth (hne : E.Nonempty) {x : Vec d} {r : ℝ}
    (h : ∀ y ∈ E, r ≤ vecEuclideanNorm (x - y)) : r ≤ exteriorDepth E x :=
  le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

/-- Near-minimizers for the distance to a nonempty exterior. -/
theorem exists_mem_norm_sub_lt_of_exteriorDepth_lt (hne : E.Nonempty) {x : Vec d}
    {r : ℝ} (hr : exteriorDepth E x < r) :
    ∃ y ∈ E, vecEuclideanNorm (x - y) < r := by
  by_contra! h
  exact hr.not_ge (le_exteriorDepth hne h)

/-- Distance to the exterior is nonnegative. -/
theorem exteriorDepth_nonneg (hne : E.Nonempty) (x : Vec d) : 0 ≤ exteriorDepth E x :=
  le_exteriorDepth hne (fun y _ => vecEuclideanNorm_nonneg (x - y))

/-- Euclidean distance to the exterior is positive off its closure. -/
theorem exteriorDepth_pos (hne : E.Nonempty) {x : Vec d} (hx : x ∉ closure E) :
    0 < exteriorDepth E x := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x (show x ∈ (closure E)ᶜ from hx)
  apply hr.trans_le (le_exteriorDepth hne ?_)
  intro y hy
  by_contra! hlt
  have hdist : dist y x < r := by
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_le_vecEuclideanNorm (x - y)).trans_lt hlt
  exact hball (Metric.mem_ball.mpr hdist) (subset_closure hy)

/-- The one-sided Euclidean Lipschitz inequality for exterior distance. -/
theorem exteriorDepth_le_add (hne : E.Nonempty) (x z : Vec d) :
    exteriorDepth E x ≤ exteriorDepth E z + vecEuclideanNorm (x - z) := by
  have h : exteriorDepth E x - vecEuclideanNorm (x - z) ≤ exteriorDepth E z := by
    apply le_exteriorDepth hne
    intro y hy
    have h₁ := exteriorDepth_le_of_mem (x := x) hy
    have h₂ := vecEuclideanNorm_add_le (x - z) (z - y)
    rw [sub_add_sub_cancel] at h₂
    linarith
  linarith

/-- In the coordinate sup metric the exterior distance is Lipschitz with constant
(sqrt d). Its Lipschitz constant in the Euclidean metric is one. -/
theorem lipschitzWith_exteriorDepth (hne : E.Nonempty) :
    LipschitzWith (Real.sqrt (d : ℝ)).toNNReal (exteriorDepth E) := by
  apply LipschitzWith.of_le_add_mul
  intro x z
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm]
  exact (exteriorDepth_le_add hne x z).trans
    (add_le_add_right (vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - z)) _)

/-- Distance vanishes on the closure of the exterior. -/
theorem exteriorDepth_eq_zero_of_mem_closure (hne : E.Nonempty) {x : Vec d}
    (hx : x ∈ closure E) : exteriorDepth E x = 0 := by
  apply closure_minimal (t := {y | exteriorDepth E y = 0}) ?_
    (isClosed_eq (lipschitzWith_exteriorDepth hne).continuous continuous_const) hx
  intro y hy
  apply le_antisymm _ (exteriorDepth_nonneg hne y)
  simpa only [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] using exteriorDepth_le_of_mem (x := y) hy

/-- The distance from any point to the exterior is bounded by its distance
to any point on the closure of the exterior. -/
theorem exteriorDepth_le_of_mem_closure (hne : E.Nonempty) (x : Vec d) {z : Vec d}
    (hz : z ∈ closure E) : exteriorDepth E x ≤ vecEuclideanNorm (x - z) := by
  simpa only [exteriorDepth_eq_zero_of_mem_closure hne hz, zero_add] using exteriorDepth_le_add hne x z

/-- At a point of positive exterior distance, a ball of half that scale
centered in the exterior lies in the concentric double-scale target ball.
This avoids requiring attainment of distance on the open exterior. -/
theorem exists_exterior_ball_subset (hne : E.Nonempty) {x : Vec d}
    (ht : 0 < exteriorDepth E x) :
    ∃ z ∈ E, euclideanBall z (exteriorDepth E x / 2) ⊆
      euclideanBall x (2 * exteriorDepth E x) := by
  obtain ⟨z, hz, hdist⟩ := exists_mem_norm_sub_lt_of_exteriorDepth_lt hne
    (show exteriorDepth E x < 3 / 2 * exteriorDepth E x by linarith)
  rw [vecEuclideanNorm_sub_comm] at hdist
  exact ⟨z, hz, euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
    (by linarith)⟩

end IsotropicDrift.Foundations.Extension
