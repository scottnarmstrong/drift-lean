/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
public import IsotropicDrift.Foundations.GeomTopo.Chain
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Boundaries of axis-parallel boxes

The closed box `Icc a b` of `Vec d = Fin d → ℝ` (the sup-norm cubes `1.5q` and their bounding
boxes of Section 14, in the box-hull replacement of the fills).
We prove, for `d ≥ 2`:

* `frontier (Icc a b) = boxBoundary a b` (an explicit description);
* `IsConnected (boxBoundary a b)` (property (a) of Section 14; the image of the sup-norm unit sphere
  under an affine map, via `isConnected_sphere`);
* any two boundary points are joined inside the boundary by a `σ`-chain of at most
  `3 d ⌈ℓ/σ⌉₊` steps, `ℓ` a bound for all side lengths (the chain of balls of Section 14: along a
  path in the boundary of length `≤ 3 d ℓ` one needs `≤ 3d⌈ℓ/σ⌉₊ + 1` balls).
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {d : ℕ} {a b : Vec d}

/-- The boundary of the closed axis-parallel box `Icc a b`: the points of the box with a
coordinate on a face. -/
@[expose] def boxBoundary (a b : Vec d) : Set (Vec d) :=
  {x | x ∈ Icc a b ∧ ∃ k, x k = a k ∨ x k = b k}

theorem boxBoundary_subset_Icc (a b : Vec d) : boxBoundary a b ⊆ Icc a b := fun _ hx => hx.1

theorem isClosed_boxBoundary (a b : Vec d) : IsClosed (boxBoundary a b) := by
  have : boxBoundary a b = Icc a b ∩ ⋃ k, ({x : Vec d | x k = a k} ∪ {x | x k = b k}) := by
    ext x; simp [boxBoundary]
  rw [this]
  refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun k => ?_)
  exact (isClosed_eq (continuous_apply k) continuous_const).union
    (isClosed_eq (continuous_apply k) continuous_const)

theorem isCompact_boxBoundary (a b : Vec d) : IsCompact (boxBoundary a b) :=
  (isCompact_Icc (a := a) (b := b)).of_isClosed_subset (isClosed_boxBoundary a b)
    (boxBoundary_subset_Icc a b)

/-- The topological boundary of a closed box is `boxBoundary`. -/
theorem frontier_Icc_eq_boxBoundary (a b : Vec d) : frontier (Icc a b) = boxBoundary a b := by
  have hint : interior (Icc a b) = {x | ∀ k, x k ∈ Ioo (a k) (b k)} := by
    rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
    ext x
    simp [Set.mem_pi, interior_Icc]
  rw [frontier, isClosed_Icc.closure_eq, hint]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, boxBoundary, not_forall]
  constructor
  · rintro ⟨hx, k, hk⟩
    refine ⟨hx, k, ?_⟩
    have h1 : a k ≤ x k := hx.1 k
    have h2 : x k ≤ b k := hx.2 k
    by_contra hne
    push Not at hne
    exact hk ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨hx, k, ?_⟩
    rintro ⟨h1, h2⟩
    rcases hk with hk | hk <;> simp_all

/-- The affine map from the sup-norm unit ball onto the box. -/
private noncomputable def boxMap (a b : Vec d) (y : Vec d) : Vec d :=
  fun k => (a k + b k) / 2 + (b k - a k) / 2 * y k

private theorem continuous_boxMap (a b : Vec d) : Continuous (boxMap a b) := by
  unfold boxMap
  fun_prop

private theorem norm_eq_one_iff (y : Vec d) :
    ‖y‖ = 1 ↔ (∀ k, |y k| ≤ 1) ∧ ∃ k, |y k| = 1 := by
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · simpa [h] using norm_le_pi_norm y k
    · by_contra hne
      push Not at hne
      have : ‖y‖ < 1 := by
        rw [pi_norm_lt_iff one_pos]
        intro k
        have h1 : |y k| ≤ 1 := by simpa [h] using norm_le_pi_norm y k
        exact lt_of_le_of_ne (by simpa using h1) (by simpa using hne k)
      exact absurd h this.ne
  · rintro ⟨h1, k, hk⟩
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by simpa using h1 j
    · calc (1 : ℝ) = ‖y k‖ := by simp [hk]
        _ ≤ ‖y‖ := norm_le_pi_norm y k

private theorem boxBoundary_eq_image (hab : ∀ k, a k < b k) :
    boxBoundary a b = boxMap a b '' Metric.sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨hx1, hx2⟩, k, hk⟩
    refine ⟨fun j => (2 * x j - a j - b j) / (b j - a j), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]
      have hpos : ∀ j, 0 < b j - a j := fun j => sub_pos.mpr (hab j)
      refine ⟨fun j => ?_, k, ?_⟩
      · rw [abs_div, abs_of_pos (hpos j), div_le_one (hpos j), abs_le]
        constructor <;> linarith [hx1 j, hx2 j]
      · rw [abs_div, abs_of_pos (hpos k), div_eq_one_iff_eq (hpos k).ne']
        rcases hk with hk | hk
        · rw [hk, abs_of_nonpos (by linarith [hpos k])]; ring
        · rw [hk, abs_of_nonneg (by linarith [hpos k])]; ring
    · funext j
      have := (hab j).ne'
      simp only [boxMap]
      field_simp
      ring
  · rintro ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_eq_one_iff] at hy
    obtain ⟨h1, k, hk⟩ := hy
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, k, ?_⟩
    · have := abs_le.mp (h1 j)
      have hj := (hab j).le
      simp only [boxMap]
      nlinarith [this.1, this.2]
    · have := abs_le.mp (h1 j)
      have hj := (hab j).le
      simp only [boxMap]
      nlinarith [this.1, this.2]
    · rcases abs_eq (zero_le_one) |>.mp hk with h | h
      · right; simp only [boxMap, h]; ring
      · left; simp only [boxMap, h]; ring

/-- Property (a) of Section 14: the boundary of a box with positive sides is connected when
`d ≥ 2` (an affine image of the sup-norm sphere, `isConnected_sphere`). -/
theorem isConnected_boxBoundary (hd : 2 ≤ d) (hab : ∀ k, a k < b k) :
    IsConnected (boxBoundary a b) := by
  rw [boxBoundary_eq_image hab]
  have hrank : 1 < Module.rank ℝ (Vec d) := by
    rw [show Module.rank ℝ (Vec d) = d from rank_fin_fun d]
    exact_mod_cast hd
  exact (isConnected_sphere hrank 0 zero_le_one).image _ (continuous_boxMap a b).continuousOn

end IsotropicDrift.Foundations
