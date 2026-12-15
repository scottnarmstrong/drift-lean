/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import Mathlib.Tactic.SplitIfs

/-!
# Prefix estimates for quotient distance
-/

public section

open Set
open scoped ENNReal Classical

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem paidLength_cons_cons (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d)
    (P : List (PDE.Vec d)) :
    paidLength F (x :: y :: P) =
      (if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2 then 0
        else PDE.vecEuclideanNorm (y - x)) + paidLength F (y :: P) := rfl

theorem paidLength_nonneg (F : Set (PDE.Vec d × ℝ)) (P : List (PDE.Vec d)) :
    0 ≤ paidLength F P := by
  unfold paidLength
  apply List.sum_nonneg
  intro r hr
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp hr
  split_ifs
  · exact le_rfl
  · exact PDE.vecEuclideanNorm_nonneg _

private theorem paidLengths_bddBelow (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d) :
    BddBelow (paidLength F '' {P | IsPolygonPath x y P}) :=
  ⟨0, fun _ ⟨P, _, h⟩ => h ▸ paidLength_nonneg F P⟩

private theorem paidLengths_nonempty (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d) :
    (paidLength F '' {P | IsPolygonPath x y P}).Nonempty :=
  ⟨paidLength F [x, y], [x, y], ⟨rfl, rfl⟩, rfl⟩

theorem quotientDistBalls_le_paidLength (F : Set (PDE.Vec d × ℝ)) {x y : PDE.Vec d}
    {P : List (PDE.Vec d)} (hP : IsPolygonPath x y P) :
    quotientDistBalls F x y ≤ paidLength F P :=
  csInf_le (paidLengths_bddBelow F x y) ⟨P, hP, rfl⟩

theorem le_quotientDistBalls (F : Set (PDE.Vec d × ℝ)) {x y : PDE.Vec d} {a : ℝ}
    (h : ∀ P, IsPolygonPath x y P → a ≤ paidLength F P) :
    a ≤ quotientDistBalls F x y :=
  le_csInf (paidLengths_nonempty F x y) (by rintro _ ⟨P, hP, rfl⟩; exact h P hP)

theorem quotientDistBalls_nonneg (F : Set (PDE.Vec d × ℝ)) (x y : PDE.Vec d) :
    0 ≤ quotientDistBalls F x y :=
  le_quotientDistBalls F (fun P _ => paidLength_nonneg F P)

theorem quotientDistBalls_le_prefix (F : Set (PDE.Vec d × ℝ))
    (x y z : PDE.Vec d) :
    quotientDistBalls F x z ≤
      (if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2 then 0
        else PDE.vecEuclideanNorm (y - x)) + quotientDistBalls F y z := by
  let cost := if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2 then 0
    else PDE.vecEuclideanNorm (y - x)
  change _ ≤ cost + _
  apply sub_le_iff_le_add'.mp
  apply le_quotientDistBalls F
  intro P hP
  cases P with
  | nil => cases hP.1
  | cons a P =>
    have ha : a = y := Option.some.inj hP.1
    subst a
    have hPrefix : IsPolygonPath x z (x :: y :: P) := by
      refine ⟨rfl, ?_⟩
      simpa only [List.getLast?_cons_cons] using hP.2
    have h := quotientDistBalls_le_paidLength F hPrefix
    rw [paidLength_cons_cons] at h
    exact sub_le_iff_le_add'.mpr h

private theorem quotientDistSet_le_prefix (F : Set (PDE.Vec d × ℝ))
    (G : Set (PDE.Vec d)) (x y : PDE.Vec d) :
    quotientDistSet F G x ≤ quotientDistSet F G y +
      ENNReal.ofReal (if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2 then 0
        else PDE.vecEuclideanNorm (y - x)) := by
  let cost := if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2 then 0
    else PDE.vecEuclideanNorm (y - x)
  have hcost : 0 ≤ cost := by
    dsimp only [cost]
    split_ifs
    · exact le_rfl
    · exact PDE.vecEuclideanNorm_nonneg _
  change _ ≤ quotientDistSet F G y + ENNReal.ofReal cost
  unfold quotientDistSet
  rw [ENNReal.iInf_add]
  refine le_iInf fun z => ?_
  rw [ENNReal.iInf_add]
  exact le_iInf fun hz =>
    (iInf₂_le z hz).trans (by
      rw [← ENNReal.ofReal_add (quotientDistBalls_nonneg F y z) hcost, add_comm]
      exact ENNReal.ofReal_le_ofReal (quotientDistBalls_le_prefix F x y z))

/-- **`l.quotient`(a)** (Section 7): `dist_F(·, G)` is `1`-Lipschitz and constant on every ball. -/
theorem quotientDist_lipschitz_constant (F : Set (PDE.Vec d × ℝ)) (hF : IsLocallyFiniteBalls F)
    (G : Set (PDE.Vec d)) (hG : IsClosed G) (hGne : G.Nonempty) :
    (∀ x x', quotientDistSet F G x ≤
        quotientDistSet F G x' + ENNReal.ofReal (PDE.vecEuclideanNorm (x - x'))) ∧
      ∀ B ∈ F, ∀ x ∈ closedEBall B.1 B.2, ∀ x' ∈ closedEBall B.1 B.2,
        quotientDistSet F G x = quotientDistSet F G x' := by
  have _ := hF
  have _ := hG
  have _ := hGne
  constructor
  · intro x x'
    refine (quotientDistSet_le_prefix F G x x').trans (add_le_add le_rfl ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [PDE.vecEuclideanNorm_sub_comm x x']
    split_ifs
    · exact PDE.vecEuclideanNorm_nonneg _
    · exact le_rfl
  · intro B hB x hx x' hx'
    have h₁ := quotientDistSet_le_prefix F G x x'
    have h₂ := quotientDistSet_le_prefix F G x' x
    rw [ite_eq_left ⟨B, hB, hx, hx'⟩, ENNReal.ofReal_zero, add_zero] at h₁
    rw [ite_eq_left ⟨B, hB, hx', hx⟩, ENNReal.ofReal_zero, add_zero] at h₂
    exact le_antisymm h₁ h₂

end IsotropicDrift.Construction

end
