/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.BoundaryIntervals
public import IsotropicDrift.Foundations.Truncation.LogBands
public import IsotropicDrift.Foundations.Truncation.LogComposition

/-!
# Band endpoints from the boundary data

For the auxiliary finite family, a hole with empty boundary uses the
outer band's left endpoint twice. That point is already in the outer
interval, so the unexpanded union equals the paper's union with empty
holes omitted.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations.Truncation

/-- Uniform lower bounds on a continuous function on the closure extend from
the interior to the boundary. -/
theorem le_on_closure_of_continuousOn {d : ℕ} {U : Set (Vec d)} {h : Vec d → ℝ}
    (hh : ContinuousOn h (closure U)) {a : ℝ} (ha : ∀ x ∈ U, a ≤ h x) :
    ∀ x ∈ closure U, a ≤ h x := by
  have hC : IsClosed (closure U ∩ h ⁻¹' Ici a) :=
    hh.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hsub : U ⊆ closure U ∩ h ⁻¹' Ici a := fun x hx => ⟨subset_closure hx, ha x hx⟩
  exact fun x hx => (closure_minimal hsub hC hx).2

/-- The intervals of the compact holes assembled with a given outer interval. -/
theorem exists_log_band_endpoints {d m : ℕ} {U : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hH : ∀ j, IsCompact (H j)) (hHU : ∀ j, H j ⊆ U)
    {h : Vec d → ℝ} (hcont : ContinuousOn h U) {α : ℝ} (hα : 0 < α)
    (hlow : ∀ x ∈ U, α ≤ h x) {lo hi : ℝ} (hlohi : lo ≤ hi) :
    ∃ a b : Option (Fin m) → ℝ, a none = lo ∧ b none = hi ∧ (∀ i, a i ≤ b i) ∧
      (∀ j x, x ∈ frontier (H j) → clampedLog α (h x) ∈ Icc (a (some j)) (b (some j))) ∧
      bandUnion a b 0 = Icc lo hi ∪ ⋃ j, boundaryLogInterval h (H j) := by
  classical
  have hfront (j : Fin m) : frontier (H j) ⊆ U := by
    rw [frontier, (hH j).isClosed.closure_eq]
    exact sdiff_subset.trans (hHU j)
  have hdata (j : Fin m) : ∃ l r : ℝ, l ≤ r ∧
      (∀ x ∈ frontier (H j), clampedLog α (h x) ∈ Icc l r) ∧
      Icc l r = (if (frontier (H j)).Nonempty then boundaryLogInterval h (H j) else {lo}) := by
    by_cases hn : (frontier (H j)).Nonempty
    · have hcomp : IsCompact (frontier (H j)) :=
        (hH j).of_isClosed_subset isClosed_frontier (by
          intro z hz
          exact (hH j).isClosed.closure_eq ▸ frontier_subset_closure hz)
      have hc : ContinuousOn (Real.log ∘ h) (frontier (H j)) :=
        Real.continuousOn_log.comp (hcont.mono (hfront j))
          (fun x hx => (hα.trans_le (hlow x (hfront j hx))).ne')
      obtain ⟨x, hx, y, hy, hl, hr, he⟩ :=
        exists_boundaryLogInterval_endpoints hcomp hn hc
      refine ⟨_, _, hl.2 ⟨y, hy, rfl⟩, ?_, ?_⟩
      · intro z hz
        rw [clampedLog, max_eq_left (hlow z (hfront j hz))]
        exact ⟨hl.2 ⟨z, hz, rfl⟩, hr.2 ⟨z, hz, rfl⟩⟩
      · rwa [ite_eq_left hn, eq_comm]
    · refine ⟨lo, lo, le_rfl, fun x hx => (hn ⟨x, hx⟩).elim, ?_⟩
      rw [ite_eq_right hn, Icc_self]
  choose l r hle hvalues hint using hdata
  let a : Option (Fin m) → ℝ := fun i => i.elim lo l
  let b : Option (Fin m) → ℝ := fun i => i.elim hi r
  refine ⟨a, b, rfl, rfl, ?_, hvalues, ?_⟩
  · rintro (_ | j)
    · exact hlohi
    · exact hle j
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      simp only [sub_zero, add_zero] at hxi
      cases i with
      | none => exact Or.inl hxi
      | some j =>
        change x ∈ Icc (l j) (r j) at hxi
        rw [hint j] at hxi
        by_cases hj : (frontier (H j)).Nonempty
        · exact Or.inr (mem_iUnion.mpr ⟨j, by simpa only [ite_eq_left hj] using hxi⟩)
        · rw [ite_eq_right hj, mem_singleton_iff] at hxi
          exact Or.inl ⟨hxi.ge, hxi.le.trans hlohi⟩
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨none, by
          change x ∈ Icc (lo - 0) (hi + 0)
          simpa only [sub_zero, add_zero] using hx⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        have hne : (frontier (H j)).Nonempty := by
          by_contra hn
          rw [boundaryLogInterval, ite_eq_right hn] at hj
          exact hj.elim
        refine mem_iUnion.mpr ⟨some j, ?_⟩
        simp only [sub_zero, add_zero]
        change x ∈ Icc (l j) (r j)
        rwa [hint j, ite_eq_left hne]

end IsotropicDrift.Foundations.Truncation
