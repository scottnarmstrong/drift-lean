/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Holes.AttachedBudget
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The component partition during descending insertion
-/

public section

open Set

namespace IsotropicDrift.Construction

namespace AttachedProofs

variable {d : ℕ} {Bs : Set (LBall d)} {j : ℕ}

/-- The roots present at a generation cutoff. -/
@[expose] def rootsAt (Bs : Set (LBall d)) (j : ℕ) : Set (LBall d) :=
  {R ∈ Bs | IsRootBall Bs R ∧ j ≤ R.label.generation}

/-- The invariant for the portions of a union already inserted. -/
structure AttachedPartition (Bs : Set (LBall d)) (j : ℕ) where
  piece : LBall d → Set (PDE.Vec d)
  root_subset : ∀ R ∈ rootsAt Bs j, R.ball ⊆ piece R
  isOpen : ∀ R ∈ rootsAt Bs j, IsOpen (piece R)
  isPreconnected : ∀ R ∈ rootsAt Bs j, IsPreconnected (piece R)
  piece_subset : ∀ R ∈ rootsAt Bs j, piece R ⊆ ballsUnion {B ∈ Bs | j ≤ B.label.generation}
  ball_subset : ∀ B ∈ Bs, j ≤ B.label.generation →
    ∃ R ∈ rootsAt Bs j, B.label.generation ≤ R.label.generation ∧ B.ball ⊆ piece R
  near_root : ∀ R ∈ rootsAt Bs j, ∀ x ∈ piece R, ∃ z ∈ R.ball,
    PDE.vecEuclideanNorm (x - z) ≤
      2 * (generationBudget Bs R.label.generation - generationBudget Bs j)
  separation : ∀ R ∈ rootsAt Bs j, ∀ T ∈ rootsAt Bs j, R ≠ T →
    T.label.generation ≤ R.label.generation → ∀ x ∈ piece R, ∀ y ∈ piece T,
    1.4 * T.radius - 4 * (generationBudget Bs T.label.generation - generationBudget Bs j) ≤
      PDE.vecEuclideanNorm (x - y)

private theorem union_growth_preconnected {U : Set (PDE.Vec d)} (hU : IsPreconnected U)
    {a : PDE.Vec d} (ha : a ∈ U) {F : Set (LBall d)}
    (hmeets : ∀ B ∈ F, (B.ball ∩ U).Nonempty) :
    IsPreconnected (U ∪ ballsUnion F) := by
  apply isPreconnected_of_forall a
  rintro x (hx | hx)
  · exact ⟨U, subset_union_left, ha, hx, hU⟩
  · obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp hx
    exact ⟨B.ball ∪ U, union_subset (fun y hy => Or.inr (mem_ballsUnion_iff.mpr
      ⟨B, hB, hy⟩)) subset_union_left, Or.inr ha, Or.inl hx,
      (eBall_preconnected _ _).union' (hmeets B hB) hU⟩

/-- Insert the next lower generation and use the growth bound to maintain separation of the pieces. -/
noncomputable def AttachedPartition.insert (P : AttachedPartition Bs (j + 1))
    (hd : 0 < d) (hp : ∀ B ∈ Bs, 0 < B.radius)
    (hb : ∀ k, BddAbove (generationRadii Bs k))
    (hsame : ∀ B ∈ Bs, ∀ C ∈ Bs, B ≠ C → B.label.generation = C.label.generation →
      3 * (B.radius + C.radius) ≤ PDE.vecEuclideanNorm (B.center - C.center))
    {ϑ : ℝ} (hI : AttachedClauseI ϑ Bs) : AttachedPartition Bs j := by
  classical
  let F (R : LBall d) : Set (LBall d) :=
    {B ∈ Bs | B.label.generation = j ∧ (B.ball ∩ P.piece R).Nonempty}
  let V (R : LBall d) := P.piece R ∪ ballsUnion (F R)
  let D (R : LBall d) := if R.label.generation = j then R.ball else V R
  have hstep : generationBudget Bs (j + 1) =
      generationBudget Bs j + generationRadius Bs j :=
    Finset.sum_range_succ _ _
  have happrox (R : LBall d) {x : PDE.Vec d} (hx : x ∈ V R) :
      ∃ z ∈ P.piece R, PDE.vecEuclideanNorm (x - z) ≤ 2 * generationRadius Bs j := by
    rcases hx with hx | hx
    · exact ⟨x, hx, by rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
                       exact mul_nonneg (by norm_num) (generationRadius_nonneg hp j)⟩
    · obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp hx
      obtain ⟨z, hzB, hz⟩ := hB.2.2
      exact ⟨z, hz, (ball_point_dist_lt hx hzB).le.trans (mul_le_mul_of_nonneg_left
        (radius_le_generationRadius hb hB.1 hB.2.1) (by norm_num))⟩
  have hold (R : LBall d) (hR : R ∈ rootsAt Bs j) (hne : R.label.generation ≠ j) :
      R ∈ rootsAt Bs (j + 1) := ⟨hR.1, hR.2.1, by have := hR.2.2; omega⟩
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    by_cases h : R.label.generation = j
    · simp only [D, h, ite_true, subset_rfl]
    · simpa only [D, h, ite_false] using
        (P.root_subset R (hold R hR h)).trans (subset_union_left : P.piece R ⊆ V R)
  · intro R hR
    by_cases h : R.label.generation = j
    · simpa only [D, h, ite_true] using (show IsOpen R.ball from eBall_isOpen R.center R.radius)
    · simp only [D, h, ite_false, V]
      exact (P.isOpen R (hold R hR h)).union
        (isOpen_iUnion fun B => isOpen_iUnion fun _ => eBall_isOpen B.center B.radius)
  · intro R hR
    by_cases h : R.label.generation = j
    · simpa only [D, h, ite_true] using (show IsPreconnected R.ball from eBall_preconnected R.center R.radius)
    · simp only [D, h, ite_false]
      exact union_growth_preconnected (P.isPreconnected R (hold R hR h))
        (P.root_subset R (hold R hR h) (eBall_center_mem (hp R hR.1))) fun B hB => hB.2.2
  · intro R hR x hx
    by_cases h : R.label.generation = j
    · exact mem_ballsUnion_iff.mpr ⟨R, ⟨hR.1, hR.2.2⟩, by
        simpa only [D, h, ite_true] using hx⟩
    · rw [show D R = V R by simp only [D, h, ite_false]] at hx
      rcases hx with hx | hx
      · obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp (P.piece_subset R (hold R hR h) hx)
        exact mem_ballsUnion_iff.mpr ⟨B, ⟨hB.1, Nat.le_of_succ_le hB.2⟩, hx⟩
      · obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp hx
        exact mem_ballsUnion_iff.mpr ⟨B, ⟨hB.1, hB.2.1.ge⟩, hx⟩
  · intro B hB hBj
    by_cases heq : B.label.generation = j
    · rcases hI B hB with hroot | ⟨parents, u, hattach⟩
      · exact ⟨B, ⟨hB, hroot, hBj⟩, le_rfl, by simp only [D, heq, ite_true, subset_rfl]⟩
      · obtain ⟨C, hC⟩ := hattach.1
        have ⟨hCB, hgen⟩ := hattach.2.1 C hC
        rw [heq] at hgen
        obtain ⟨R, hR, hCR, hsub⟩ := P.ball_subset C hCB hgen
        obtain ⟨x, hxB, hxC⟩ := attached_parent_overlap hattach hC (hp B hB) hd
        have hRj : R.label.generation ≠ j := by have := hR.2.2; omega
        refine ⟨R, ⟨hR.1, hR.2.1, Nat.le_of_succ_le hR.2.2⟩, ?_, ?_⟩
        · exact heq ▸ (Nat.le_of_succ_le hgen).trans hCR
        · simp only [D, hRj, ite_false]
          exact fun y hy => Or.inr (mem_ballsUnion_iff.mpr
            ⟨B, ⟨hB, heq, x, hxB, hsub hxC⟩, hy⟩)
    · have hgt : j + 1 ≤ B.label.generation := by omega
      obtain ⟨R, hR, hgen, hBR⟩ := P.ball_subset B hB hgt
      have hRj : R.label.generation ≠ j := by have := hR.2.2; omega
      exact ⟨R, ⟨hR.1, hR.2.1, Nat.le_of_succ_le hR.2.2⟩, hgen,
        fun x hx => by
          simp only [D, hRj, ite_false]
          exact Or.inl (hBR hx)⟩
  · intro R hR x hx
    by_cases h : R.label.generation = j
    · refine ⟨x, by simpa only [D, h, ite_true] using hx, ?_⟩
      simp only [h, sub_self, mul_zero, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, le_rfl]
    · obtain ⟨z, hz, hd₁⟩ := happrox R (by simpa only [D, h, ite_false] using hx)
      obtain ⟨w, hw, hd₂⟩ := P.near_root R (hold R hR h) z hz
      exact ⟨w, hw, by linarith only [euclidean_dist_triangle x z w, hd₁, hd₂, hstep]⟩
  · intro R hR T hT hne hgen x hx y hy
    by_cases ht : T.label.generation = j
    · have hyT : y ∈ T.ball := by simpa only [D, ht, ite_true] using hy
      suffices 1.4 * T.radius ≤ PDE.vecEuclideanNorm (x - y) by
        simpa only [ht, sub_self, mul_zero, sub_zero] using this
      by_cases hr : R.label.generation = j
      · have hxR : x ∈ R.ball := by simpa only [D, hr, ite_true] using hx
        have hs := same_generation_point_sep (hsame R hR.1 T hT.1 hne (hr.trans ht.symm))
          hxR hyT
        linarith only [hs, hp R hR.1, hp T hT.1]
      · have hxV : x ∈ V R := by simpa only [D, hr, ite_false] using hx
        rcases hxV with hxP | hxF
        · have hh : x ∈ higherUnion Bs T.label.generation := by
            rw [ht]
            exact P.piece_subset R (hold R hR hr) hxP
          rw [PDE.vecEuclideanNorm_sub_comm]
          exact root_clearance hT.2.1 hyT hh
        · obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp hxF
          have hbT : B ≠ T := by
            intro hBT
            subst B
            obtain ⟨w, hwT, hwP⟩ := hB.2.2
            have hh : w ∈ higherUnion Bs T.label.generation := by
              rw [ht]
              exact P.piece_subset R (hold R hR hr) hwP
            have hc := root_clearance hT.2.1 hwT hh
            rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl] at hc
            linarith only [hc, hp T hT.1]
          have hs := same_generation_point_sep (hsame B hB.1 T hT.1 hbT
            (hB.2.1.trans ht.symm)) hxB hyT
          linarith only [hs, hp B hB.1, hp T hT.1]
    · have hr : R.label.generation ≠ j := by have := hT.2.2; omega
      obtain ⟨x', hx', hdx⟩ := happrox R (by simpa only [D, hr, ite_false] using hx)
      obtain ⟨y', hy', hdy⟩ := happrox T (by simpa only [D, ht, ite_false] using hy)
      have hs := P.separation R (hold R hR hr) T (hold T hT ht) hne hgen x' hx' y' hy'
      have h₁ := euclidean_dist_triangle x' x y'
      have h₂ := euclidean_dist_triangle x y y'
      rw [PDE.vecEuclideanNorm_sub_comm x' x] at h₁
      linarith only [hs, h₁, h₂, hdx, hdy, hstep]

end AttachedProofs

end IsotropicDrift.Construction

end
