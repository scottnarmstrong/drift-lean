/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Groups
public import IsotropicDrift.Proofs.RecordsEquivariant.Clusters
import IsotropicDrift.Foundations.RunObligations.HoleCovariance
import IsotropicDrift.Proofs.FixedObstacle.Covariance
import IsotropicDrift.Proofs.Fill.QuotientCovariance

/-!
# Obstacles, quotient distances, groups and cutoffs under a motion (`p.records`(v); Section 13)

The old obstacle, the quotient distance `dist_n`, the cores, records and repair balls of a group,
and the functions `φ_α`, `θ_γ` are moved by a motion with the labels.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace Motion

variable (M : Motion d)

theorem image_ballsUnion (Bs : Set (LBall d)) :
    M.e '' ballsUnion Bs = ballsUnion (mapBall M.e '' Bs) := by
  ext y
  obtain ⟨y, rfl⟩ := M.e.surjective y
  rw [M.e.injective.mem_set_image]
  simp only [ballsUnion, mem_iUnion, exists_prop, exists_mem_image]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  change y ∈ eBall B.center B.radius ↔ M.e y ∈ eBall (M.e B.center) B.radius
  rw [M.mem_eBall_iff]

theorem image_oldObstacleSet (H : Set (Label d)) (n : ℕ) (hn : ∀ β ∈ H, β.generation ≤ n) :
    oldObstacleSet (mapLabel M.e '' H) = M.e '' oldObstacleSet H := by
  have hlist : nominalList (mapLabel M.e '' H) = mapBall M.e '' nominalList H := by
    rw [nominalList, nominalList, image_image, image_image]
    rfl
  have hgen : ∀ B ∈ nominalList H, B.label.generation ≤ n := by
    rintro _ ⟨β, hβ, rfl⟩
    exact hn β hβ
  unfold oldObstacleSet fixedObstacle
  rw [hlist, obstacleBalls_map_homeomorph M.e M.dist_eq 2.50 _ n hgen, M.image_ballsUnion]

theorem quotientDist_move (p : ConstructionParams d) (H : Set (Label d)) (θ : ℝ)
    (x y : PDE.Vec d) :
    quotientDist p (mapLabel M.e '' H) θ (M.e x) (M.e y) = quotientDist p H θ x y := by
  unfold quotientDist
  have : (fun β : Label d => (β.center, θ * β.radius)) '' (mapLabel M.e '' H) =
      (fun b : PDE.Vec d × ℝ => (M.e b.1, b.2)) '' ((fun β : Label d => (β.center, θ * β.radius)) '' H) := by
    rw [image_image, image_image]
    rfl
  rw [this]
  exact fill_quotientDistBalls_map M.e M.dist_eq _ x y

theorem distN_move (p : ConstructionParams d) (H : Set (Label d)) (x y : PDE.Vec d) :
    distN p (mapLabel M.e '' H) (M.e x) (M.e y) = distN p H x y :=
  M.quotientDist_move p H _ x y

theorem groupCores_move (γ : GroupBall d) :
    groupCores (M.moveGroup γ) = M.moveCore '' groupCores γ := by
  unfold groupCores
  change (⋃ α ∈ M.moveCand '' γ.ancestry, α.ancestry) = _
  rw [image_iUnion₂, biUnion_image]
  rfl

theorem groupRecords_move (γ : GroupBall d) :
    groupRecords (M.moveGroup γ) = M.moveRecord '' groupRecords γ := by
  ext q'
  obtain ⟨q, rfl⟩ := M.moveRecord_surjective q'
  rw [M.moveRecord_injective.mem_set_image]
  unfold groupRecords
  simp only [mem_ofPred_eq, M.groupCores_move, exists_mem_image]
  refine exists_congr fun co => and_congr_right fun _ => ?_
  change Sum.inl (M.moveRecord q) ∈ M.moveAnc '' co.ancestry ↔ _
  constructor
  · rintro ⟨x, hx, hxq⟩
    cases x with
    | inl a =>
      obtain rfl := M.moveRecord_injective (Sum.inl_injective hxq)
      exact hx
    | inr b => simp [moveAnc] at hxq
  · intro h
    exact ⟨Sum.inl q, h, rfl⟩

theorem repairBall_move (γ : GroupBall d) :
    repairBall (M.moveGroup γ) = M.e '' repairBall γ := by
  unfold repairBall
  exact (M.image_eBall _ _).symm

theorem coreExterior_move (γ : GroupBall d) :
    coreExterior (M.moveGroup γ) = M.e '' coreExterior γ := by
  unfold coreExterior
  rw [M.groupCores_move, M.repairBall_move, image_sdiff M.e.injective]
  congr 1
  rw [image_iUnion₂, biUnion_image]
  exact iUnion₂_congr fun co _ => by
    rw [M.image_closedEBall]
    rfl

end Motion

end IsotropicDrift.Construction

end
