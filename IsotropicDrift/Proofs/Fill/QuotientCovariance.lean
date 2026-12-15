/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient

/-!
# Covariance of the quotient metric on balls

Transporting a polygonal path by an affine Euclidean isometry
preserves the paid length and carries the admissible path family
bijectively to the transformed family.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fill_path_map (e : Vec d ≃ₜ Vec d) {x y : Vec d} {P : List (Vec d)}
    (h : IsPolygonPath x y P) : IsPolygonPath (e x) (e y) (P.map e) := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨by simp only [List.head?_map, h₁, Option.map_some],
    by simp only [List.getLast?_map, h₂, Option.map_some]⟩

private theorem fill_paidLength_map (e : Vec d ≃ₜ Vec d)
    (h : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (F : Set (Vec d × ℝ)) (P : List (Vec d)) :
    paidLength ((fun b : Vec d × ℝ => (e b.1, b.2)) '' F) (P.map e) = paidLength F P := by
  classical
  have hStep : pathSteps (P.map e) = (pathSteps P).map (Prod.map e e) := by
    simp only [pathSteps, ← List.map_tail, List.zip_map]
  have hC (s : Vec d × Vec d) :
      (∃ B ∈ (fun b : Vec d × ℝ => (e b.1, b.2)) '' F,
        e s.1 ∈ closedEBall B.1 B.2 ∧ e s.2 ∈ closedEBall B.1 B.2) ↔
      ∃ B ∈ F, s.1 ∈ closedEBall B.1 B.2 ∧ s.2 ∈ closedEBall B.1 B.2 := by
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, h₁, h₂⟩
      change vecEuclideanNorm (e s.1 - e B.1) ≤ B.2 at h₁
      change vecEuclideanNorm (e s.2 - e B.1) ≤ B.2 at h₂
      rw [h] at h₁ h₂
      exact ⟨B, hB, h₁, h₂⟩
    · rintro ⟨B, hB, h₁, h₂⟩
      refine ⟨(e B.1, B.2), mem_image_of_mem _ hB, ?_, ?_⟩
      · change vecEuclideanNorm (e s.1 - e B.1) ≤ B.2
        rwa [h]
      · change vecEuclideanNorm (e s.2 - e B.1) ≤ B.2
        rwa [h]
  rw [paidLength, paidLength, hStep, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (pathSteps P).map f)
  funext s
  change (if (∃ B ∈ (fun b : Vec d × ℝ => (e b.1, b.2)) '' F,
      e s.1 ∈ closedEBall B.1 B.2 ∧ e s.2 ∈ closedEBall B.1 B.2) then 0
    else vecEuclideanNorm (e s.2 - e s.1)) = _
  rw [hC s, h]

/-- Covariance of the quotient distance under a Euclidean isometry
represented as a homeomorphism of the native carrier. -/
theorem fill_quotientDistBalls_map (e : Vec d ≃ₜ Vec d)
    (h : ∀ x y, vecEuclideanNorm (e x - e y) = vecEuclideanNorm (x - y))
    (F : Set (Vec d × ℝ)) (x y : Vec d) :
    quotientDistBalls ((fun b : Vec d × ℝ => (e b.1, b.2)) '' F) (e x) (e y) = quotientDistBalls F x y := by
  unfold quotientDistBalls
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    let P := Q.map e.symm
    have hPath := fill_path_map e.symm hQ
    simp only [Homeomorph.symm_apply_apply] at hPath
    have hMap : P.map e = Q := by simp [P, List.map_map, Function.comp_def]
    refine ⟨P, hPath, ?_⟩
    rw [← hMap]
    exact (fill_paidLength_map e h F P).symm
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.map e, fill_path_map e hP, fill_paidLength_map e h F P⟩

end IsotropicDrift.Construction

end
