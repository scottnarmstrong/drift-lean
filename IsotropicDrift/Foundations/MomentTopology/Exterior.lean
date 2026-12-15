/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-! # Exteriors and annuli of sup-norm balls in `ℝ^d`, `d ≥ 2`, are connected

Used for Section 14 ("the complement of `Σ` has exactly one unbounded component": the
exterior of a large ball is connected) and for Section 14 (the open shell
`A_* = {x : ||x - x_U|_∞ - R_*| < w/2}` is connected).

`{x ∈ Ω | ρ < ‖x‖}` is the union of the `2d` convex sets `Ω ∩ {ρ < ± x k}`; two of them with
different coordinates meet, and `Ω ∩ {ρ < x i}`, `Ω ∩ {ρ < -x i}` both meet `Ω ∩ {ρ < x j}`
(`j ≠ i`), at the points `± t e_j ± t e_k` (`t > ρ`), which must lie in the convex set `Ω`.
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ρ : ℝ}

/-- The convex piece `Ω ∩ {ρ < s * x k}`. -/
def extHalfSpace (Ω : Set (Fin d → ℝ)) (ρ s : ℝ) (k : Fin d) : Set (Fin d → ℝ) :=
  Ω ∩ {x | ρ < s * x k}

private theorem extHalfSpace_preconnected {Ω : Set (Fin d → ℝ)} (hΩ : Convex ℝ Ω) (ρ s : ℝ)
    (k : Fin d) : IsPreconnected (extHalfSpace Ω ρ s k) := by
  have h : IsLinearMap ℝ (fun x : Fin d → ℝ => s * x k) :=
    ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩
  exact (hΩ.inter (convex_halfSpace_gt h ρ)).isPreconnected

private theorem extHalfSpace_inter {Ω : Set (Fin d → ℝ)} {s s' t : ℝ} (ht : ρ < t) (hs : s * s = 1)
    (hs' : s' * s' = 1) {j k : Fin d} (hjk : j ≠ k)
    (hΩ : (Pi.single j (s * t) + Pi.single k (s' * t) : Fin d → ℝ) ∈ Ω) :
    (extHalfSpace Ω ρ s j ∩ extHalfSpace Ω ρ s' k).Nonempty := by
  classical
  refine ⟨Pi.single j (s * t) + Pi.single k (s' * t), ⟨hΩ, ?_⟩, ⟨hΩ, ?_⟩⟩
  · simp only [mem_ofPred_eq, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hjk.symm,
      add_zero]
    have : s * (s * t) = t := by rw [← mul_assoc, hs, one_mul]
    linarith
  · simp only [mem_ofPred_eq, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hjk, zero_add]
    have : s' * (s' * t) = t := by rw [← mul_assoc, hs', one_mul]
    linarith

private theorem ext_union_preconnected {Ω : Set (Fin d → ℝ)} (hΩ : Convex ℝ Ω) {s s' t : ℝ}
    (ht : ρ < t) (hs : s * s = 1) (hs' : s' * s' = 1) {j k : Fin d} (hjk : j ≠ k)
    (hp : (Pi.single j (s * t) + Pi.single k (s' * t) : Fin d → ℝ) ∈ Ω) :
    IsPreconnected (extHalfSpace Ω ρ s j ∪ extHalfSpace Ω ρ s' k) :=
  (extHalfSpace_preconnected hΩ ρ s j).union' (extHalfSpace_inter ht hs hs' hjk hp)
    (extHalfSpace_preconnected hΩ ρ s' k)

private theorem exterior_eq {Ω : Set (Fin d → ℝ)} (hρ : 0 ≤ ρ) :
    {x : Fin d → ℝ | x ∈ Ω ∧ ρ < ‖x‖} =
      ⋃ k, (extHalfSpace Ω ρ 1 k ∪ extHalfSpace Ω ρ (-1) k) := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, extHalfSpace, one_mul, neg_mul, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hx, h⟩
    by_contra hcon
    push Not at hcon
    refine absurd h (not_lt.mpr ((pi_norm_le_iff_of_nonneg hρ).mpr fun k => ?_))
    obtain ⟨h1, h2⟩ := hcon k
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [h2 hx]
    · linarith [h1 hx]
  · rintro ⟨k, ⟨hx, h⟩ | ⟨hx, h⟩⟩
    · exact ⟨hx, lt_of_lt_of_le h (le_trans (le_abs_self _) (by simpa using norm_le_pi_norm x k))⟩
    · exact ⟨hx, lt_of_lt_of_le h (le_trans (neg_le_abs _) (by simpa using norm_le_pi_norm x k))⟩

/-- **Connectedness of a slice of an exterior** (`d ≥ 2`): `{x ∈ Ω | ρ < ‖x‖}` is preconnected
for a convex `Ω` containing the points `s t e_j` and `s t e_j + s' t e_k` (`s², s'² = 1`,
`j ≠ k`) for some `t > ρ`. -/
theorem isPreconnected_inter_exterior (hd : 2 ≤ d) (hρ : 0 ≤ ρ) {Ω : Set (Fin d → ℝ)}
    (hΩ : Convex ℝ Ω) {t : ℝ} (ht : ρ < t)
    (hΩ1 : ∀ (j : Fin d) (s : ℝ), s * s = 1 → (Pi.single j (s * t) : Fin d → ℝ) ∈ Ω)
    (hΩ2 : ∀ (j k : Fin d) (s s' : ℝ), j ≠ k → s * s = 1 → s' * s' = 1 →
      (Pi.single j (s * t) + Pi.single k (s' * t) : Fin d → ℝ) ∈ Ω) :
    IsPreconnected {x : Fin d → ℝ | x ∈ Ω ∧ ρ < ‖x‖} := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h1 : (1 : ℝ) * 1 = 1 := by norm_num
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hbase : (Pi.single i0 (1 * t) : Fin d → ℝ) ∈ extHalfSpace Ω ρ 1 i0 :=
    ⟨hΩ1 i0 1 h1, by simpa using ht⟩
  have hsub1 : ∀ k, extHalfSpace Ω ρ (1 : ℝ) k ⊆ {x : Fin d → ℝ | x ∈ Ω ∧ ρ < ‖x‖} := by
    intro k
    rw [exterior_eq hρ]
    exact subset_trans subset_union_left
      (subset_iUnion (fun k => extHalfSpace Ω ρ (1 : ℝ) k ∪ extHalfSpace Ω ρ (-1) k) k)
  have hsub2 : ∀ k, extHalfSpace Ω ρ (-1 : ℝ) k ⊆ {x : Fin d → ℝ | x ∈ Ω ∧ ρ < ‖x‖} := by
    intro k
    rw [exterior_eq hρ]
    exact subset_trans subset_union_right
      (subset_iUnion (fun k => extHalfSpace Ω ρ (1 : ℝ) k ∪ extHalfSpace Ω ρ (-1) k) k)
  refine isPreconnected_of_forall (Pi.single i0 (1 * t)) fun y hy => ?_
  have hy' := hy
  rw [exterior_eq hρ] at hy'
  obtain ⟨k, hk | hk⟩ := mem_iUnion.mp hy'
  · by_cases hk0 : k = i0
    · rw [hk0] at hk
      exact ⟨_, hsub1 i0, hbase, hk, extHalfSpace_preconnected hΩ _ _ _⟩
    · exact ⟨_, union_subset (hsub1 i0) (hsub1 k), Or.inl hbase, Or.inr hk,
        ext_union_preconnected hΩ ht h1 h1 (Ne.symm hk0) (hΩ2 _ _ 1 1 (Ne.symm hk0) h1 h1)⟩
  · by_cases hk0 : k = i0
    · rw [hk0] at hk
      have hU : IsPreconnected (extHalfSpace Ω ρ 1 i0 ∪ extHalfSpace Ω ρ 1 i1) :=
        ext_union_preconnected hΩ ht h1 h1 h01 (hΩ2 _ _ 1 1 h01 h1 h1)
      have hinter : ((extHalfSpace Ω ρ 1 i0 ∪ extHalfSpace Ω ρ 1 i1) ∩
          extHalfSpace Ω ρ (-1) i0).Nonempty := by
        obtain ⟨w, hw1, hw2⟩ := extHalfSpace_inter ht h1 h2 (Ne.symm h01)
          (hΩ2 _ _ 1 (-1) (Ne.symm h01) h1 h2)
        exact ⟨w, Or.inr hw1, hw2⟩
      exact ⟨_, union_subset (union_subset (hsub1 i0) (hsub1 i1)) (hsub2 i0),
        Or.inl (Or.inl hbase), Or.inr hk,
        hU.union' hinter (extHalfSpace_preconnected hΩ _ _ _)⟩
    · exact ⟨_, union_subset (hsub1 i0) (hsub2 k), Or.inl hbase, Or.inr hk,
        ext_union_preconnected hΩ ht h1 h2 (Ne.symm hk0) (hΩ2 _ _ 1 (-1) (Ne.symm hk0) h1 h2)⟩

/-- **The exterior of a ball is connected** (`d ≥ 2`). -/
theorem isPreconnected_exterior_ball (hd : 2 ≤ d) (hρ : 0 ≤ ρ) :
    IsPreconnected {x : Fin d → ℝ | ρ < ‖x‖} := by
  have := isPreconnected_inter_exterior hd hρ (Ω := (univ : Set (Fin d → ℝ))) convex_univ (t := ρ + 1) (by linarith)
    (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ _ => mem_univ _)
  simpa using this

private theorem abs_eq_one_of_mul_self {s : ℝ} (hs : s * s = 1) : |s| = 1 := by
  have : |s| * |s| = 1 := by rw [← abs_mul, hs, abs_one]
  nlinarith [abs_nonneg s]

private theorem norm_two_single_lt {s s' t v : ℝ} (hs : s * s = 1) (hs' : s' * s' = 1)
    (ht : |t| < v) {j k : Fin d} (hjk : j ≠ k) :
    ‖(Pi.single j (s * t) + Pi.single k (s' * t) : Fin d → ℝ)‖ < v := by
  classical
  have hv : 0 < v := lt_of_le_of_lt (abs_nonneg t) ht
  have hsa := abs_eq_one_of_mul_self hs
  have hsa' := abs_eq_one_of_mul_self hs'
  rw [pi_norm_lt_iff hv]
  intro i
  simp only [Pi.add_apply, Real.norm_eq_abs]
  by_cases hij : i = j
  · subst hij
    simp [Pi.single_eq_of_ne hjk, abs_mul, hsa, ht]
  · by_cases hik : i = k
    · subst hik
      simp [Pi.single_eq_of_ne hij, abs_mul, hsa', ht]
    · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, hv]

private theorem norm_single_lt {s t v : ℝ} (hs : s * s = 1) (ht : |t| < v) (j : Fin d) :
    ‖(Pi.single j (s * t) : Fin d → ℝ)‖ < v := by
  classical
  have hv : 0 < v := lt_of_le_of_lt (abs_nonneg t) ht
  have hsa := abs_eq_one_of_mul_self hs
  rw [pi_norm_lt_iff hv]
  intro i
  by_cases hij : i = j
  · subst hij
    simp [hsa, ht]
  · simp [Pi.single_eq_of_ne hij, hv]

/-- **An annulus is connected** (`d ≥ 2`): `{x | ρ < ‖x‖ < v}` for `0 ≤ ρ < v`. -/
theorem isPreconnected_annulus (hd : 2 ≤ d) (hρ : 0 ≤ ρ) {v : ℝ} (hv : ρ < v) :
    IsPreconnected {x : Fin d → ℝ | ρ < ‖x‖ ∧ ‖x‖ < v} := by
  have ht : ρ < (ρ + v) / 2 := by linarith
  have htv : |(ρ + v) / 2| < v := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have := isPreconnected_inter_exterior hd hρ (Ω := Metric.ball (0 : Fin d → ℝ) v)
    (convex_ball _ _) ht
    (fun j s hs => by simpa using norm_single_lt hs htv j)
    (fun j k s s' hjk hs hs' => by simpa using norm_two_single_lt hs hs' htv hjk)
  convert this using 1
  ext x
  simp [and_comm]

end IsotropicDrift.Foundations
