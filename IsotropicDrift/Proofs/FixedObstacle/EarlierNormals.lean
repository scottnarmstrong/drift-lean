/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.NearNormals
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Steps
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith

/-!
# Near-orthogonality from earlier sphere exclusions

Two nearby spheres above the current cut have different generations.
The higher ball must have been a parent when the smaller ball was
inserted (Section 7).
-/

public section

open PDE Set IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n k : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

private theorem parent_incidence_of_earlier_birth
    (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L) (ht' : t ≤ 2.50)
    (hg : 0 ≤ gHole S) (hgsmall : gHole S ≤ 1 / 100)
    {B D : LBall d} {p q : Vec d} (hp : p ∈ frontier B.ball) (hq : q ∈ frontier D.ball)
    (hnorm : vecEuclideanNorm (p - q) ≤ 3 * gHole S * B.radius)
    (hB : B ∈ higherRetained t L k) (hD : D ∈ higherRetained t L k)
    (hgen : B.label.generation < D.label.generation)
    (hprev : ∀ c ∈ L, k < c.label.generation → ∀ Q : Retained d,
        IsInsertionOutcome t (higherRetained t L c.label.generation) c Q →
        (∃ y ∈ ballsUnion (higherRetained t L c.label.generation),
          vecEuclideanNorm (c.center - y) < 6 * c.radius) →
        ∀ E ∈ higherRetained t L c.label.generation, E ∉ Q.parents →
          Disjoint (frontier E.ball) (eBall Q.ball.center (3 * Q.ball.radius))) :
    vecEuclideanNorm (B.center - D.center) = D.radius := by
  obtain ⟨Q, hQ, rfl⟩ := hB.1
  obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L n (list_generation_le hH hL) Q).mp hQ
  have hD' : D ∈ higherRetained t L c.label.generation := ⟨hD.1, ho.1 ▸ hgen⟩
  have hc' : k < c.label.generation := ho.1 ▸ hB.2
  have hpEq := norm_sub_eq_radius_of_mem_frontier hp
  have hρ := list_radius_pos hH hL hc
  have htri : vecEuclideanNorm (q - Q.ball.center) ≤ (1 + 3 * gHole S) * Q.ball.radius := by
    have h := norm_sub_le_path q p Q.ball.center
    rw [vecEuclideanNorm_sub_comm q p, hpEq] at h
    linarith only [h, hnorm]
  have hfactor : 1 + 3 * gHole S < (2.4 : ℝ) := by linarith only [hgsmall]
  rcases ho.2.2 with ⟨hfar, hroot⟩ | ⟨hnear, _, _, hstr, _, hr⟩
  · have hclosed : IsClosed {x | 6 * c.radius ≤ vecEuclideanNorm (c.center - x)} :=
      isClosed_le continuous_const
        (PDE.continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id))
    have hle : 6 * c.radius ≤ vecEuclideanNorm (c.center - q) := by
      have hsub : closure D.ball ⊆ {x | 6 * c.radius ≤ vecEuclideanNorm (c.center - x)} :=
        closure_minimal (fun x hx => hfar x (mem_ballsUnion.mpr ⟨D, hD', hx⟩)) hclosed
      exact hsub (frontier_subset_closure hq)
    have hqr : vecEuclideanNorm (q - c.center) ≤ (1 + 3 * gHole S) * (t * c.radius) := by
      simpa only [hroot, LBall.dilate] using htri
    rw [vecEuclideanNorm_sub_comm c.center q] at hle
    have hnonneg : 0 ≤ 1 + 3 * gHole S := by linarith only [hg]
    have ht := mul_le_mul_of_nonneg_right ht' hρ.le
    have hh := mul_le_mul_of_nonneg_left ht hnonneg
    have hh' := mul_lt_mul_of_pos_right hfactor (show 0 < 2.50 * c.radius by positivity)
    linarith only [hle, hqr, hh, hh']
  · have hb : 0 < Q.ball.radius := by
      rw [hr]
      positivity
    have hqW : q ∈ eBall Q.ball.center (3 * Q.ball.radius) :=
      htri.trans_lt (mul_lt_mul_of_pos_right (hfactor.trans (by norm_num)) hb)
    have hDQ : D ∈ Q.parents := by
      by_contra hnot
      exact Set.disjoint_left.mp (hprev c hc hc' Q ho hnear D hD' hnot) hq hqW
    exact norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hstr.2 D hDQ)

theorem near_normal_dot_of_earlier_births
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 ≤ gHole S) (hgsmall : gHole S ≤ 1 / 100)
    (hinj : Set.InjOn LBall.label (higherRetained t L k))
    (hprev : ∀ c ∈ L, k < c.label.generation → ∀ Q : Retained d,
        IsInsertionOutcome t (higherRetained t L c.label.generation) c Q →
        (∃ y ∈ ballsUnion (higherRetained t L c.label.generation),
          vecEuclideanNorm (c.center - y) < 6 * c.radius) →
        ∀ E ∈ higherRetained t L c.label.generation, E ∉ Q.parents →
          Disjoint (frontier E.ball) (eBall Q.ball.center (3 * Q.ball.radius)))
    {B D : LBall d} (hB : B ∈ higherRetained t L k) (hD : D ∈ higherRetained t L k)
    (hne : B ≠ D) {p q : Vec d} (hp : p ∈ frontier B.ball) (hq : q ∈ frontier D.ball)
    (hclose : vecEuclideanNorm (p - q) ≤ 3 * gHole S * min B.radius D.radius) :
    |vecDot (radialDir B.center p) (radialDir D.center q)| ≤ 5 * gHole S := by
  have ordered : ∀ {B D : LBall d}, B ∈ higherRetained t L k → D ∈ higherRetained t L k →
      B.label.generation < D.label.generation →
      ∀ {p q : Vec d}, p ∈ frontier B.ball → q ∈ frontier D.ball →
        vecEuclideanNorm (p - q) ≤ 3 * gHole S * min B.radius D.radius →
        |vecDot (radialDir B.center p) (radialDir D.center q)| ≤ 5 * gHole S := by
    intro B D hB hD hgen p q hp hq hclose
    have hsmall := hclose.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (by norm_num) hg))
    have hinc := parent_incidence_of_earlier_birth hH hL ht' hg hgsmall hp hq hsmall hB hD hgen hprev
    exact abs_sphereNormal_dot_le_mul_gap B D (retained_member_pos hd hH hL ht ht' hB.1)
      (retained_member_pos hd hH hL ht ht' hD.1) hinc (norm_sub_eq_radius_of_mem_frontier hp)
      (norm_sub_eq_radius_of_mem_frontier hq) hg hgsmall
      (retained_radius_gap hd hH hL hA ht ht' hm hB.1 hD.1 hgen) hsmall
  rcases lt_trichotomy B.label.generation D.label.generation with hlt | heq | hgt
  · exact ordered hB hD hlt hp hq hclose
  · have hlabels : B.label ≠ D.label := fun hl => hne (hinj hB hD hl)
    have hsep' := retained_centers_separated hd hH hL hA ht ht' hsep hB.1 hD.1 hlabels heq
    have h₁ := norm_sub_le_path B.center p D.center
    have h₂ := norm_sub_le_path p q D.center
    rw [vecEuclideanNorm_sub_comm B.center p, norm_sub_eq_radius_of_mem_frontier hp] at h₁
    rw [norm_sub_eq_radius_of_mem_frontier hq] at h₂
    have hpos := retained_member_pos hd hH hL ht ht' hB.1
    have hpos' := retained_member_pos hd hH hL ht ht' hD.1
    have hle := hclose.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (mul_nonneg (by norm_num) hg))
    have hle' := mul_le_mul_of_nonneg_right hgsmall hpos.le
    exfalso
    linarith only [h₁, h₂, hsep', hpos, hpos', hle, hle']
  · rw [vecDot_comm]
    exact ordered hD hB hgt hq hp (by rwa [vecEuclideanNorm_sub_comm q p, min_comm])

end IsotropicDrift.Construction
