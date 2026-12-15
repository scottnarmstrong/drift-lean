/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Deletion
import IsotropicDrift.Foundations.GeomGram.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

/-!
# Components when adding one generation

A component grows by the balls of the new generation that meet it.
The movement of each point is bounded by the diameter of its new ball.
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem fixed_eBall_center_mem {x : Vec d} {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rwa [sub_self, vecEuclideanNorm_zero_vec]

theorem norm_sub_lt_sum_of_ball_mem {B : LBall d} {x y : Vec d} (hx : x ∈ B.ball)
    (hy : y ∈ B.ball) : vecEuclideanNorm (x - y) < 2 * B.radius := by
  have h := norm_sub_le_path x B.center y
  rw [vecEuclideanNorm_sub_comm B.center y] at h
  linarith only [h, show vecEuclideanNorm (x - B.center) < B.radius from hx,
    show vecEuclideanNorm (y - B.center) < B.radius from hy]

theorem point_sep_of_centers_sep {B D : LBall d} {x y : Vec d} (hx : x ∈ B.ball)
    (hy : y ∈ D.ball) (h : 99 * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center)) :
    98 * (B.radius + D.radius) ≤ vecEuclideanNorm (x - y) := by
  have h₁ := norm_sub_le_path B.center x D.center
  have h₂ := norm_sub_le_path x y D.center
  rw [vecEuclideanNorm_sub_comm B.center x] at h₁
  linarith only [h, h₁, h₂, show vecEuclideanNorm (x - B.center) < B.radius from hx,
    show vecEuclideanNorm (y - D.center) < D.radius from hy]

theorem fixed_root_clearance {Bs : Set (LBall d)} {B : LBall d} (hroot : IsRootBall Bs B)
    {x y : Vec d} (hx : x ∈ B.ball) (hy : y ∈ higherUnion Bs B.label.generation) :
    1.4 * B.radius ≤ vecEuclideanNorm (x - y) := by
  have hy' : 2.4 * B.radius ≤ vecEuclideanNorm (y - B.center) := by
    apply le_of_not_gt
    intro h
    have hyB : y ∈ eBall B.center (2.4 * B.radius) ∩ higherUnion Bs B.label.generation := ⟨h, hy⟩
    exact (hroot ▸ hyB : y ∈ (∅ : Set (Vec d))).elim
  have h := norm_sub_le_path y x B.center
  rw [vecEuclideanNorm_sub_comm y x] at h
  linarith only [h, hy', show vecEuclideanNorm (x - B.center) < B.radius from hx]

theorem attached_meets_higher (hd : 0 < d) {Bs : Set (LBall d)} {B : LBall d}
    {P : Set (LBall d)} {u : Vec d} (hB : 0 < B.radius) (h : IsAttachedVia 0 Bs B P u) :
    (B.ball ∩ higherUnion Bs B.label.generation).Nonempty := by
  obtain ⟨J, hJ⟩ := h.1
  let x := B.center - (1 / 2 * B.radius) • u
  refine ⟨x, ?_, mem_ballsUnion.mpr ⟨J, h.2.1 J hJ, ?_⟩⟩
  · change vecEuclideanNorm (x - B.center) < B.radius
    have he : x - B.center = -((1 / 2 * B.radius) • u) := by unfold x; abel
    rw [he, vecEuclideanNorm_neg, vecEuclideanNorm_smul, h.2.2.1, mul_one,
      abs_of_pos (by positivity)]
    linarith only [hB]
  · exact (h.2.2.2.2 J hJ).2.2 (fixed_eBall_center_mem (by
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      positivity))

theorem preconnected_augmented_part {Bs : Set (LBall d)} (hpos : ∀ B ∈ Bs, 0 < B.radius)
    {V : Set (Vec d)} {z : Vec d} (hz : z ∈ V) (hV : IsPreconnected V)
    (hmeet : ∀ B ∈ Bs, (B.ball ∩ V).Nonempty) : IsPreconnected (V ∪ ballsUnion Bs) := by
  let parts := insert V ((fun B : LBall d => V ∪ B.ball) '' Bs)
  have he : ⋃₀ parts = V ∪ ballsUnion Bs := by
    ext x
    constructor
    · rintro ⟨T, hT, hxT⟩
      rcases hT with rfl | ⟨B, hB, rfl⟩
      · exact Or.inl hxT
      · exact hxT.imp id (fun h => mem_ballsUnion.mpr ⟨B, hB, h⟩)
    · rintro (hx | hx)
      · exact ⟨V, mem_insert V _, hx⟩
      · obtain ⟨B, hB, hxB⟩ := mem_ballsUnion.mp hx
        exact ⟨V ∪ B.ball, mem_insert_of_mem _ ⟨B, hB, rfl⟩, Or.inr hxB⟩
  rw [← he]
  apply isPreconnected_sUnion z
  · rintro _ (rfl | ⟨B, hB, rfl⟩)
    · exact hz
    · exact Or.inl hz
  · rintro _ (rfl | ⟨B, hB, rfl⟩)
    · exact hV
    · exact hV.union' (inter_comm _ _ ▸ hmeet B hB) (isPreconnected_eBall (hpos B hB))

theorem component_eq_of_partition {ι : Type*} {U : Set (Vec d)} (f : ι → Set (Vec d))
    (hU : (⋃ i, f i) = U) (hopen : ∀ i, IsOpen (f i)) (hdis : Pairwise (fun i j => Disjoint (f i) (f j)))
    {i : ι} {x : Vec d} (hx : x ∈ f i) (hconn : IsPreconnected (f i)) :
    connectedComponentIn U x = f i := by
  have hsub : f i ⊆ U := hU ▸ subset_iUnion f i
  apply Subset.antisymm _ (hconn.subset_connectedComponentIn hx hsub)
  let rest := ⋃ j : {j // j ≠ i}, f j.val
  have huo : U ⊆ f i ∪ rest := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hU.symm ▸ hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  have hdis' : Disjoint (f i) rest := by
    apply Set.disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨j, h₂⟩ := mem_iUnion.mp h₂
    exact Set.disjoint_left.mp (hdis j.property) h₂ h₁
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen i)
    (isOpen_iUnion fun j : {j // j ≠ i} => hopen j.val) hdis' ((connectedComponentIn_subset _ _).trans huo)
    ⟨x, mem_connectedComponentIn (hsub hx), hx⟩

end IsotropicDrift.Construction
