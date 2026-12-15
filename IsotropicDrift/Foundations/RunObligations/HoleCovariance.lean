/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.FixedObstacle.Covariance

/-! # Covariance of the rooted holes used by the stage coefficient (Section 7, Section 10) -/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem eBall_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (y : PDE.Vec d) (r : ℝ) :
    e '' eBall y r = eBall (e y) r := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  change PDE.vecEuclideanNorm (x - y) < r ↔ PDE.vecEuclideanNorm (e x - e y) < r
  rw [he]

private theorem ballsUnion_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (Bs : Set (LBall d)) : e '' ballsUnion Bs = ballsUnion (mapBall e '' Bs) := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  simp only [ballsUnion, mem_iUnion, exists_prop, exists_mem_image]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  change y ∈ eBall B.center B.radius ↔ e y ∈ eBall (e B.center) B.radius
  rw [← eBall_image e he, e.injective.mem_set_image]

private theorem components_image (e : PDE.Vec d ≃ₜ PDE.Vec d) (W : Set (PDE.Vec d)) :
    components (e '' W) = (fun U : Set (PDE.Vec d) => e '' U) '' components W := by
  rw [components, components, image_image, image_image]
  apply image_congr
  intro x hx
  exact (e.image_connectedComponentIn hx).symm

private theorem rootBall_image_iff (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (Bs : Set (LBall d)) (B : LBall d) :
    IsRootBall (mapBall e '' Bs) (mapBall e B) ↔ IsRootBall Bs B := by
  have hset (k : ℕ) :
      {C ∈ mapBall e '' Bs | k < C.label.generation} =
        mapBall e '' {C ∈ Bs | k < C.label.generation} := by
    ext C
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hk⟩
      exact ⟨A, ⟨hA, hk⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hk⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, hk⟩
  change eBall (e B.center) (2.4 * B.radius) ∩ higherUnion (mapBall e '' Bs)
    B.label.generation = ∅ ↔ _
  rw [higherUnion, hset, ← ballsUnion_image e he, ← eBall_image e he,
    ← image_inter e.injective, image_eq_empty]
  rfl

/-- The holes and their marked root balls move with the labels (Section 7, Section 10). -/
theorem holeSet_image (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))
    (H : Set (Label d)) (n : ℕ) (hn : ∀ β ∈ H, β.generation ≤ n) :
    holeSet (mapLabel e '' H) =
      (fun D : Hole d => (⟨e '' D.carrier, e D.rootCenter, D.rootRadius⟩ : Hole d)) '' holeSet H := by
  have hlist : holeList (mapLabel e '' H) = mapBall e '' holeList H := by
    rw [holeList, holeList, image_image, image_image]
    rfl
  have hgen : ∀ B ∈ holeList H, B.label.generation ≤ n := by
    rintro _ ⟨β, hβ, rfl⟩
    exact hn β hβ
  unfold holeSet
  rw [hlist, obstacleBalls_map_homeomorph e he 2.50 _ n hgen]
  generalize obstacleBalls 2.50 (holeList H) = Bs
  ext D
  have hB (B : LBall d) : (mapBall e B).ball = e '' B.ball := (eBall_image e he _ _).symm
  constructor
  · rintro ⟨hD, R, ⟨⟨B, hBmem, rfl⟩, hR, hsub⟩, hC, hrad⟩
    rw [← ballsUnion_image e he, components_image] at hD
    obtain ⟨U, hU, hDU⟩ := hD
    change e '' U = D.carrier at hDU
    have hBU : B.ball ⊆ U := by
      rw [← image_subset_image_iff e.injective, ← hB, hDU]
      exact hsub
    refine ⟨⟨U, B.center, B.radius⟩, ⟨hU, B, ⟨hBmem, (rootBall_image_iff e he Bs B).mp hR,
      hBU⟩, rfl, rfl⟩, ?_⟩
    rcases D with ⟨U', y, r⟩
    change e '' U = U' at hDU
    change y = e B.center at hC
    change r = B.radius at hrad
    subst U'; subst y; subst r
    rfl
  · rintro ⟨D, ⟨hD, B, ⟨hBmem, hR, hsub⟩, hC, hrad⟩, rfl⟩
    refine ⟨?_, mapBall e B, ⟨⟨B, hBmem, rfl⟩, (rootBall_image_iff e he Bs B).mpr hR, ?_⟩,
      congrArg e hC, hrad⟩
    · rw [← ballsUnion_image e he, components_image]
      exact mem_image_of_mem _ hD
    · rw [hB]
      exact image_mono hsub

end IsotropicDrift.Construction

end
