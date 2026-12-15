/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.FixedObstacle.Steps
import IsotropicDrift.Proofs.FixedObstacle.UniqueBirth

/-!
# Incidence and separation for retained balls

An older closed ball meeting a retained double is a parent. The nominal
separation also gives a quantitative separation of the physical centers.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d n : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

/-- In the density argument, contact with the double of the smaller ball
implies exact incidence of the small center with the older sphere. -/
theorem retained_older_incidence (hd : 3 ≤ d)
    (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1)
    {B D : LBall d} (hB : B ∈ obstacleBalls t L) (hD : D ∈ obstacleBalls t L)
    (hgen : B.label.generation < D.label.generation)
    (hmeet : (eBall B.center (2 * B.radius) ∩ closure D.ball).Nonempty) :
    vecEuclideanNorm (B.center - D.center) = D.radius := by
  have hb := retained_member_pos hd hH hL ht ht' hB
  have hD₀ := retained_member_pos hd hH hL ht ht' hD
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  have hD' : D ∈ higherRetained t L c.label.generation := ⟨hD, ho.1 ▸ hgen⟩
  have hsub : D.ball ⊆ ballsUnion (higherRetained t L c.label.generation) :=
    fun x hx => mem_ballsUnion.mpr ⟨D, hD', hx⟩
  have h23 : eBall Q.ball.center (2 * Q.ball.radius) ⊆
      eBall Q.ball.center (3 * Q.ball.radius) := by
    intro x hx
    change vecEuclideanNorm (x - Q.ball.center) < 3 * Q.ball.radius
    have hh : vecEuclideanNorm (x - Q.ball.center) < 2 * Q.ball.radius := hx
    linarith only [hh, hb]
  rcases ho.2.2 with ⟨hfar, hroot⟩ | ⟨hnear, _, _, hstr, _, _⟩
  · have hroot' := root_of_far_outcome (list_radius_pos hH hL hc) ht' ho.1 hfar hroot
    have hdis : Disjoint (eBall Q.ball.center (2 * Q.ball.radius)) D.ball := by
      apply Set.disjoint_left.mpr
      intro x hx hxD
      have hx' : vecEuclideanNorm (x - Q.ball.center) < 2 * Q.ball.radius := hx
      have hx'' : x ∈ eBall Q.ball.center (2.4 * Q.ball.radius) := by
        change vecEuclideanNorm (x - Q.ball.center) < 2.4 * Q.ball.radius
        linarith only [hx', hb]
      have hY : x ∈ higherUnion (obstacleBalls t L) Q.ball.label.generation :=
        mem_ballsUnion.mpr ⟨D, ⟨hD, hgen⟩, hxD⟩
      exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hroot') hx'' hY
    obtain ⟨x, hx, hxD⟩ := hmeet
    exact (Set.disjoint_left.mp (hdis.closure_right (isOpen_eBall _ _)) hx hxD).elim
  · have hex := ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 Q ho hnear).2.1
    have hP : D ∈ Q.parents := by
      by_contra hn
      have hcenter : Q.ball.center ∉ D.ball := fun h =>
        (isOpen_ballsUnion _ |>.frontier_eq ▸ hstr.1).2 (hsub h)
      have hd' := disjoint_ball_of_disjoint_frontier (by positivity : 0 < 3 * Q.ball.radius)
        hcenter (hex D hD' hn)
      obtain ⟨x, hx, hxD⟩ := hmeet
      exact Set.disjoint_left.mp (hd'.closure_left (isOpen_eBall _ _)) hxD (h23 hx)
    exact (mem_ball_frontier_iff hD₀).mp (mem_iInter₂.mp hstr.2 D hP)

/-- Separation of physical centers, with an explicit factor chosen before
the obstacle data. -/
theorem retained_centers_separated_of_threshold (hd : 3 ≤ d)
    (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {R : ℝ} (hR : 0 ≤ R) (hsep : (R + 1) * (cRad d * cAttach d) ≤ K.rSep)
    {B D : LBall d} (hB : B ∈ obstacleBalls t L) (hD : D ∈ obstacleBalls t L)
    (hne : B.label ≠ D.label) (hgen : B.label.generation = D.label.generation) :
    R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center) := by
  obtain ⟨hβ, _, hb, hbc⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  obtain ⟨hδ, _, hD', hDc⟩ := retained_member_bounds hd hH hL hA ht ht' hD
  have hp := add_pos (hH.1.1 B.label hβ).1 (hH.1.1 D.label hδ).1
  have h := (mul_le_mul_of_nonneg_right hsep hp.le).trans (hH.2.1 _ hβ _ hδ hne hgen)
  have he : (R + 1) * (cRad d * cAttach d) * (B.label.radius + D.label.radius) =
      R * ((cRad d * cAttach d) * B.label.radius + (cRad d * cAttach d) * D.label.radius) +
        ((cRad d * cAttach d) * B.label.radius + (cRad d * cAttach d) * D.label.radius) := by ring
  rw [he] at h
  have h₁ := norm_sub_le_path B.label.center B.center D.label.center
  have h₂ := norm_sub_le_path B.center D.center D.label.center
  rw [vecEuclideanNorm_sub_comm B.label.center B.center] at h₁
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hb hD') hR
  linarith only [h, h₁, h₂, hbc, hDc, hmul]

end IsotropicDrift.Construction

end
