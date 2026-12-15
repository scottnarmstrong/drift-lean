/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.Topology.Homeomorph.Defs
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Steps

/-!
# Covariance of orthogonal insertion under distance-preserving homeomorphisms
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private def ballEquiv (e : PDE.Vec d ≃ₜ PDE.Vec d) : LBall d ≃ LBall d where
  toFun := mapBall e
  invFun := mapBall e.symm
  left_inv B := by
    cases B with
    | mk β x r => cases β; simp [mapBall, mapLabel]
  right_inv B := by
    cases B with
    | mk β x r => cases β; simp [mapBall, mapLabel]

private theorem ballEquiv_apply (e : PDE.Vec d ≃ₜ PDE.Vec d) (B : LBall d) :
    ballEquiv e B = mapBall e B := by rfl

private def retainedEquiv (e : PDE.Vec d ≃ₜ PDE.Vec d) : Retained d ≃ Retained d where
  toFun Q := ⟨ballEquiv e Q.ball, Q.parents.map (ballEquiv e).toEmbedding⟩
  invFun Q := ⟨(ballEquiv e).symm Q.ball, Q.parents.map (ballEquiv e).symm.toEmbedding⟩
  left_inv Q := by
    cases Q
    simp [Finset.map_map]
  right_inv Q := by
    cases Q
    simp [Finset.map_map]

private theorem retainedEquiv_ball (e : PDE.Vec d ≃ₜ PDE.Vec d) (Q : Retained d) :
    (retainedEquiv e Q).ball = mapBall e Q.ball := by rfl

private theorem retainedEquiv_parents (e : PDE.Vec d ≃ₜ PDE.Vec d) (Q : Retained d) :
    (retainedEquiv e Q).parents = Q.parents.map (ballEquiv e).toEmbedding := by rfl

private theorem retainedEquiv_symm_apply (e : PDE.Vec d ≃ₜ PDE.Vec d) (Q : Retained d) :
    (retainedEquiv e).symm Q = retainedEquiv e.symm Q := by rfl

section

variable (e : PDE.Vec d ≃ₜ PDE.Vec d)
variable (he : ∀ x y, PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y))

include he

private theorem image_eBall (x : PDE.Vec d) (r : ℝ) :
    e '' eBall x r = eBall (e x) r := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change PDE.vecEuclideanNorm (y - x) < r ↔ PDE.vecEuclideanNorm (e y - e x) < r
  rw [he]

private theorem image_ballsUnion (U : Set (LBall d)) :
    e '' ballsUnion U = ballsUnion (mapBall e '' U) := by
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, mem_ballsUnion, mem_ballsUnion]
  simp only [exists_mem_image]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  have hb : (mapBall e B).ball = e '' B.ball := (image_eBall e he B.center B.radius).symm
  rw [hb, e.injective.mem_set_image]

private theorem mem_mapped_stratum_iff {U : Set (LBall d)} {J : Finset (LBall d)}
    {x : PDE.Vec d} :
    e x ∈ sphereStratum (ballsUnion (mapBall e '' U)) (J.map (ballEquiv e).toEmbedding) ↔
      x ∈ sphereStratum (ballsUnion U) J := by
  have hu : e x ∈ frontier (ballsUnion (mapBall e '' U)) ↔
      x ∈ frontier (ballsUnion U) := by
    rw [← image_ballsUnion e he U, ← e.image_frontier, e.injective.mem_set_image]
  have hb (B : LBall d) : e x ∈ frontier (mapBall e B).ball ↔ x ∈ frontier B.ball := by
    have heq : (mapBall e B).ball = e '' B.ball := (image_eBall e he B.center B.radius).symm
    rw [heq, ← e.image_frontier, e.injective.mem_set_image]
  refine and_congr hu ?_
  simp only [mem_iInter]
  constructor
  · intro h B hB
    exact (hb B).mp (h (mapBall e B) (Finset.mem_map.mpr ⟨B, hB, ballEquiv_apply e B⟩))
  · intro h B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
    exact (hb C).mpr (h C hC)

private theorem mapped_admissible_iff {U : Set (LBall d)} {J : Finset (LBall d)}
    {c : LBall d} :
    IsAdmissibleStratum (mapBall e '' U) (e c.center) c.radius (J.map (ballEquiv e).toEmbedding) ↔
      IsAdmissibleStratum U c.center c.radius J := by
  have hsubset : (↑(J.map (ballEquiv e).toEmbedding) : Set (LBall d)) ⊆ mapBall e '' U ↔
      (↑J : Set (LBall d)) ⊆ U := by
    rw [Finset.coe_map]
    exact Set.image_subset_image_iff (ballEquiv e).injective
  simp only [IsAdmissibleStratum, Finset.card_map, hsubset]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, hx, hdist⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, (mem_mapped_stratum_iff e he).mp hx, he x c.center ▸ hdist⟩
  · rintro ⟨x, hx, hdist⟩
    exact ⟨e x, (mem_mapped_stratum_iff e he).mpr hx, (he x c.center).symm ▸ hdist⟩

private theorem outcome_map (t : ℝ) (U : Set (LBall d)) (c : LBall d) (Q : Retained d)
    (h : IsInsertionOutcome t U c Q) :
    IsInsertionOutcome t (mapBall e '' U) (mapBall e c) (retainedEquiv e Q) := by
  have hlabel : (retainedEquiv e Q).ball.label = (mapBall e c).label :=
    congrArg (mapLabel e) h.1
  have hn : ¬ eBall (e c.center) (t * c.radius) ⊆ ballsUnion (mapBall e '' U) := by
    rw [← image_eBall e he, ← image_ballsUnion e he, Set.image_subset_image_iff e.injective]
    exact h.2.1
  refine ⟨hlabel, hn, ?_⟩
  have heub (y : PDE.Vec d) : e y ∈ ballsUnion (mapBall e '' U) ↔ y ∈ ballsUnion U := by
    rw [← image_ballsUnion e he, e.injective.mem_set_image]
  rcases h.2.2 with ⟨hfar, hg⟩ | ⟨⟨y, hy, hdy⟩, hJ, hmax, hp, hmin, hR⟩
  · refine Or.inl ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨x, rfl⟩ := e.surjective x
      exact (he c.center x).symm ▸ hfar x ((heub x).mp hx)
    · exact congrArg (retainedEquiv e) hg
  · refine Or.inr ⟨⟨e y, (heub y).mpr hy, (he c.center y).symm ▸ hdy⟩,
      (mapped_admissible_iff e he).mpr hJ, ?_, (mem_mapped_stratum_iff e he).mpr hp, ?_, ?_⟩
    · intro I hI
      rw [retainedEquiv_parents, Finset.card_map]
      let J := I.map (ballEquiv e).symm.toEmbedding
      have hJI : J.map (ballEquiv e).toEmbedding = I := by
        simp [J, Finset.map_map]
      have horig : IsAdmissibleStratum U c.center c.radius J :=
        (mapped_admissible_iff e he).mp (hJI.symm ▸ hI)
      simpa only [J, Finset.card_map] using hmax J horig
    · intro x hx
      obtain ⟨x, rfl⟩ := e.surjective x
      change PDE.vecEuclideanNorm (e Q.ball.center - e c.center) ≤
        PDE.vecEuclideanNorm (e x - e c.center)
      rw [he, he]
      exact hmin x ((mem_mapped_stratum_iff e he).mp hx)
    · simpa only [retainedEquiv_parents, Finset.card_map, retainedEquiv_ball, mapBall] using hR

private theorem outcome_map_iff (t : ℝ) (U : Set (LBall d)) (c : LBall d) (Q : Retained d) :
    IsInsertionOutcome t (mapBall e '' U) (mapBall e c) (retainedEquiv e Q) ↔
      IsInsertionOutcome t U c Q := by
  refine ⟨fun h => ?_, outcome_map e he t U c Q⟩
  have he' (x y : PDE.Vec d) :
      PDE.vecEuclideanNorm (e.symm x - e.symm y) = PDE.vecEuclideanNorm (x - y) := by
    simpa only [e.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  have h' := outcome_map e.symm he' t _ _ _ h
  have hleft B : mapBall e.symm (mapBall e B) = B := (ballEquiv e).symm_apply_apply B
  have hset : mapBall e.symm '' (mapBall e '' U) = U := by
    rw [image_image]
    simp only [hleft, image_id']
  rwa [hset, hleft, ← retainedEquiv_symm_apply, Equiv.symm_apply_apply] at h'

private theorem insertionSteps_map (t : ℝ) (L : Set (LBall d)) (n k : ℕ) :
    insertionSteps t (mapBall e '' L) n k = retainedEquiv e '' insertionSteps t L n k := by
  induction k with
  | zero => simp only [insertionSteps, image_empty]
  | succ k ih =>
    rw [insertionSteps.eq_2, insertionSteps.eq_2, image_union, ih]
    congr 1
    have hU : Retained.ball '' (retainedEquiv e '' insertionSteps t L n k) =
        mapBall e '' (Retained.ball '' insertionSteps t L n k) := by
      simp only [image_image, retainedEquiv_ball]
    ext Q
    obtain ⟨Q, rfl⟩ := (retainedEquiv e).surjective Q
    rw [(retainedEquiv e).injective.mem_set_image, hU]
    simp only [mem_ofPred_eq, exists_mem_image, outcome_map_iff e he]
    rfl

theorem obstacleBalls_map_homeomorph (t : ℝ) (L : Set (LBall d)) (n : ℕ)
    (hn : ∀ c ∈ L, c.label.generation ≤ n) :
    obstacleBalls t (mapBall e '' L) = mapBall e '' obstacleBalls t L := by
  have hn' : ∀ c ∈ mapBall e '' L, c.label.generation ≤ n := by
    rintro _ ⟨c, hc, rfl⟩
    exact hn c hc
  unfold obstacleBalls
  rw [retained_eq_insertionFrom t _ n hn', retained_eq_insertionFrom t L n hn, insertionFrom,
    insertionFrom, insertionSteps_map e he, image_image, image_image]
  rfl

end

end IsotropicDrift.Construction
