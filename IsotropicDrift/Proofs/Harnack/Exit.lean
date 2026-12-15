/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Stopping polygonal paths at a sphere

The path estimate used in Section 9. Since the quotient distance
to the origin is defined using paths ending at zero, the retained path is a suffix.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem crossing_segment {a b : Vec d} {r : ℝ}
    (ha : r ≤ vecEuclideanNorm a) (hb : vecEuclideanNorm b < r) :
    ∃ z ∈ segment ℝ b a, vecEuclideanNorm z = r ∧
      vecEuclideanNorm (b - z) ≤ vecEuclideanNorm (b - a) := by
  let l : ℝ → Vec d := fun t => b + t • (a - b)
  have hl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : vecEuclideanNorm (l 0) = vecEuclideanNorm b := by simp [l]
  have h1 : vecEuclideanNorm (l 1) = vecEuclideanNorm a := by simp [l]
  obtain ⟨t, ht, htval⟩ := intermediate_value_Icc zero_le_one
    (continuous_vecEuclideanNorm.comp hl).continuousOn
    (show r ∈ Icc (vecEuclideanNorm (l 0)) (vecEuclideanNorm (l 1)) from
      ⟨h0 ▸ hb.le, h1 ▸ ha⟩)
  refine ⟨l t, ?_, htval, ?_⟩
  · rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have he : b - l t = t • (b - a) := by simp [l, smul_sub]
  rw [he, vecEuclideanNorm_smul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ht.2

private theorem closedEBall_convex (x : Vec d) (r : ℝ) : Convex ℝ (closedEBall x r) := by
  by_cases hr : 0 ≤ r
  · have h : closedEBall x r = euclideanClosedBall x r :=
      Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
    rw [h]
    exact convex_euclideanClosedBall _ _
  · have he : closedEBall x r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hr ((vecEuclideanNorm_nonneg (z - x)).trans hz)
    rw [he]
    exact convex_empty

private theorem paidLength_replace_start (F : Set (Vec d × ℝ)) {a b z : Vec d}
    (P : List (Vec d)) (hz : z ∈ segment ℝ b a)
    (hzb : vecEuclideanNorm (b - z) ≤ vecEuclideanNorm (b - a)) :
    paidLength F (z :: b :: P) ≤ paidLength F (a :: b :: P) := by
  rw [paidLength_cons_cons, paidLength_cons_cons]
  apply add_le_add_left
  by_cases hab : ∃ B ∈ F, a ∈ closedEBall B.1 B.2 ∧ b ∈ closedEBall B.1 B.2
  · obtain ⟨B, hBF, hBa, hBb⟩ := hab
    have hBz := (closedEBall_convex B.1 B.2).segment_subset hBb hBa hz
    rw [ite_eq_left ⟨B, hBF, hBz, hBb⟩, ite_eq_left ⟨B, hBF, hBa, hBb⟩]
  · rw [ite_eq_right hab]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact hzb

private theorem paidLength_tail_le (F : Set (Vec d × ℝ)) (a b : Vec d) (P : List (Vec d)) :
    paidLength F (b :: P) ≤ paidLength F (a :: b :: P) := by
  rw [paidLength_cons_cons]
  apply le_add_of_nonneg_left
  split_ifs
  · exact le_rfl
  · exact vecEuclideanNorm_nonneg _

private theorem path_inside_or_suffix (F : Set (Vec d × ℝ)) {r : ℝ}
    {a y : Vec d} {P : List (Vec d)} (hP : IsPolygonPath a y P)
    (hy : vecEuclideanNorm y < r) :
    (∀ b ∈ P, vecEuclideanNorm b < r) ∨
      ∃ z Q, IsPolygonPath z y Q ∧ (∀ w ∈ Q, w ∈ closedEBall 0 r) ∧
        vecEuclideanNorm z = r ∧ paidLength F Q ≤ paidLength F P := by
  induction P generalizing a with
  | nil => cases hP.1
  | cons b P ih =>
    have heb : b = a := Option.some.inj hP.1
    subst b
    cases P with
    | nil =>
      left
      have hay : a = y := Option.some.inj hP.2
      intro c hc
      rwa [List.mem_singleton.mp hc, hay]
    | cons b P =>
      have htail : IsPolygonPath b y (b :: P) :=
        ⟨rfl, by simpa only [List.getLast?_cons_cons] using hP.2⟩
      rcases ih htail with hint | ⟨z, Q, hQ, hW, hz, hpaid⟩
      · by_cases ha : vecEuclideanNorm a < r
        · left
          intro c hc
          exact (List.mem_cons.mp hc).elim (fun h => h ▸ ha) (hint c)
        · obtain ⟨z, hz, hzn, hzb⟩ := crossing_segment (le_of_not_gt ha) (hint b (by simp))
          right
          refine ⟨z, z :: b :: P, ⟨rfl, hP.2⟩, ?_, hzn, paidLength_replace_start F P hz hzb⟩
          intro c hc
          change vecEuclideanNorm (c - 0) ≤ r
          rw [sub_zero]
          exact (List.mem_cons.mp hc).elim (fun h => h ▸ hzn.le) (fun h => (hint c h).le)
      · exact Or.inr ⟨z, Q, hQ, hW, hz, hpaid.trans (paidLength_tail_le F a b P)⟩

/-- To lower-bound the quotient distance from outside a sphere to zero, it
suffices to lower-bound the costs of paths lying inside the closed ball and
running from the sphere to zero. -/
theorem le_quotientDistBalls_of_sphere {F : Set (Vec d × ℝ)} {r c : ℝ} (hr : 0 < r)
    (hbound : ∀ (z : Vec d) (P : List (Vec d)), IsPolygonPath z 0 P →
      (∀ w ∈ P, w ∈ closedEBall 0 r) → vecEuclideanNorm z = r → c ≤ paidLength F P)
    {x : Vec d} (hx : r ≤ vecEuclideanNorm x) :
    c ≤ quotientDistBalls F x 0 := by
  apply le_quotientDistBalls
  intro P hP
  have hzero : vecEuclideanNorm (0 : Vec d) < r := by
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  rcases path_inside_or_suffix F hP hzero with hW | ⟨z, Q, hQ, hW, hz, hpaid⟩
  · exact (not_lt_of_ge hx (hW x (List.mem_of_head? hP.1))).elim
  · exact (hbound z Q hQ hW hz).trans hpaid

end IsotropicDrift.Construction

end
