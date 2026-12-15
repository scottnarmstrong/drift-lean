/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.HierarchyFacts
public import IsotropicDrift.Foundations.Extension.ExteriorDepth
import IsotropicDrift.Proofs.Extension.Coverage
import IsotropicDrift.Proofs.Extension.DepthPocket
import IsotropicDrift.Proofs.Extension.Topology
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.Hierarchy.Volume

/-!
# Exterior points within the retained-ball depth bound

The lower-generation volume budget leaves exterior points in the outward
pockets of Section 8.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Extension

variable {d n : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}

/-- Closed physical balls of a lower generation lie in the inflated
nominal balls used in the covered-fraction calculation. -/
theorem closure_retainedBall_subset_nominal (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {B : LBall d} (hB : B ∈ obstacleBalls t L) :
    B.label ∈ H ∧ closure B.ball ⊆ eBall B.label.center (6 * cAttach d * (cRad d * B.label.radius)) := by
  obtain ⟨hβ, _, hb, hcenter⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  refine ⟨hβ, ?_⟩
  rw [closure_ball_eq_closedEBall (retained_member_pos hd hH hL ht ht' hB)]
  intro x hx
  have hx' : vecEuclideanNorm (x - B.center) ≤ B.radius := hx
  have h := norm_sub_le_path x B.center B.label.center
  have hr := (hH.1.1 B.label hβ).1
  have hc : 0 < (cRad d * cAttach d) * B.label.radius :=
    mul_pos (mul_pos (cRad_pos d) (zero_lt_one.trans_le (one_le_cAttach d))) hr
  change vecEuclideanNorm (x - B.label.center) < _
  calc
    _ ≤ 2 * ((cRad d * cAttach d) * B.label.radius) := by linarith only [h, hx', hb, hcenter]
    _ < 6 * ((cRad d * cAttach d) * B.label.radius) := by linarith only [hc]
    _ = _ := by ring

/-- An observation radius at least the radius of a retained ball qualifies
its generation for the lower-generation volume estimate. -/
theorem retained_generation_kMaxCondition (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H)
    (hL : IsRescaledList H A L) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {B : LBall d} (hB : B ∈ obstacleBalls t L) {s : ℝ} (hb : B.radius ≤ s) :
    9 ≤ B.label.generation ∧ KMaxCondition S s B.label.generation := by
  obtain ⟨hβ, hlo, _, _⟩ := retained_member_bounds hd hH hL hA ht ht' hB
  obtain ⟨hp, hj, _⟩ := hH.1.1 B.label hβ
  refine ⟨hj, ?_⟩
  have he : B.label.generation - 1 + 2 = B.label.generation + 1 := by omega
  unfold KMaxCondition
  rw [← he]
  change S.r (B.label.generation - 1) ^ (2.1 * K.tau α) * S.r (B.label.generation - 9) ≤ _
  have hs : 0 ≤ s := (retained_member_pos hd hH hL ht ht' hB).le.trans hb
  have hc : 1 ≤ 10 * cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  exact ((hH.2.2.1 B.label hβ).1.trans
    ((le_mul_of_one_le_left hp.le (by norm_num)).trans (hlo.trans hb))).trans
      (le_mul_of_one_le_left hs hc)

private theorem exists_exterior_in_depth_pocket {Bs : Set (Label d)} {B : LBall d}
    (hb : 0 < B.radius)
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius))
    (hBs : Bs = retainedLabels t L)
    {z : Vec d} (hP : eBall z (B.radius / (100 * Real.sqrt d)) ⊆ eBall B.center (1.1 * B.radius))
    (hdis : Disjoint (eBall z (B.radius / (100 * Real.sqrt d)))
      (ballsUnion {D ∈ obstacleBalls t L | B.label.generation ≤ D.label.generation}))
    (hvol : volume (eBall B.center (2 * B.radius) ∩ ⋃ D ∈
        {D ∈ obstacleBalls t L | D.label.generation < B.label.generation}, closure D.ball) <
      volume (eBall z (B.radius / (100 * Real.sqrt d)))) :
    ∃ y ∈ (obstacleSet Bs)ᶜ, y ∈ eBall B.center (1.1 * B.radius) := by
  let W := eBall z (B.radius / (100 * Real.sqrt d))
  have hW : IsOpen W := IsotropicDrift.Construction.isOpen_eBall _ _
  have hnot : ¬ W ⊆ obstacleSet Bs := by
    intro hsub
    apply hvol.not_ge
    apply measure_mono
    intro y hy
    obtain ⟨β, hβ, hyβ⟩ := fixed_obstacle_mem_closure_ball hloc (hsub hy)
    rw [hBs] at hβ
    obtain ⟨D, hD, rfl⟩ := hβ
    have hyD : y ∈ closure D.ball := hyβ
    have hj : D.label.generation < B.label.generation := by
      by_contra hn
      have hD' : D.ball ⊆ ballsUnion {D ∈ obstacleBalls t L | B.label.generation ≤ D.label.generation} :=
        fun x hx => mem_iUnion₂.mpr ⟨D, ⟨hD, le_of_not_gt hn⟩, hx⟩
      exact Set.disjoint_left.mp (hdis.closure_right hW) hy ((closure_mono hD') hyD)
    have hy' : vecEuclideanNorm (y - B.center) < 1.1 * B.radius := hP hy
    refine ⟨?_, mem_iUnion₂.mpr ⟨D, ⟨hD, hj⟩, hyD⟩⟩
    change vecEuclideanNorm (y - B.center) < 2 * B.radius
    linarith only [hb, hy']
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hnot
  exact ⟨y, hy', hP hy⟩

/-- A uniform budget for lower generations supplies a nonempty exterior and
the depth bound on every closed retained ball. -/
theorem exists_fixed_obstacle_depth (hd : 3 ≤ d) :
    ∃ M v : ℝ, 100 ≤ M ∧ 0 < v ∧
      ∀ {p : ConstructionParams d} {n : ℕ} {Bs : Set (Label d)}, IsFixedObstacleBalls p n Bs →
      100 * (cRad d * cAttach d) ≤ p.K.rSep →
      M ≤ p.K.tau p.α * p.S.mBase →
      0 < gHole p.S → 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1 →
      Summable (fun i : ℕ => p.S.r i ^ (-((d : ℝ) * p.K.tau p.α / 8))) →
      (∑' i : ℕ, p.S.r i ^ (-((d : ℝ) * p.K.tau p.α / 8))) ≤ v →
      (obstacleSet Bs)ᶜ.Nonempty ∧
        ∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
          exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius := by
  obtain ⟨M, hM, hvol⟩ := exists_uniform_lower_generation_volume hd
  let δ : ℝ := (1 / (200 * Real.sqrt d)) ^ d
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨M, δ / 2, hM, half_pos hδ, ?_⟩
  intro p n Bs hBs hSep hScale hg hgs hsum hbudget
  have hm := hM.trans hScale
  obtain ⟨hloc, _⟩ := fixed_obstacle_locallyFinite hd hBs hSep hm hg hgs
  obtain ⟨H, hH, A, t, L, hA, _, hL, ht, ht', hBeq⟩ := hBs
  have hPoint (β : Label d) (hβ : β ∈ Bs) :
      ∃ y ∈ (obstacleSet Bs)ᶜ, y ∈ eBall β.center (1.1 * β.radius) := by
    rw [hBeq] at hβ
    obtain ⟨B, hB, rfl⟩ := hβ
    have hb := retained_member_pos hd hH hL ht ht' hB
    obtain ⟨z, hP, hdis⟩ := retained_depth_pocket hd hH hL hA ht ht' hSep hm hg hgs hB
    have h2 : (0 : ℝ) < 2 * B.radius := by positivity
    obtain ⟨hj, hjS⟩ := retained_generation_kMaxCondition hd hH hL hA ht ht' hB
      (show B.radius ≤ 2 * B.radius by linarith only [hb])
    have hV := hvol p.S hScale hH B.center h2 hj hjS hsum hbudget
    apply exists_exterior_in_depth_pocket hb hloc hBeq hP hdis
    have hsub :
        eBall B.center (2 * B.radius) ∩ ⋃ D ∈
          {D ∈ obstacleBalls t L | D.label.generation < B.label.generation}, closure D.ball ⊆
        eBall B.center (2 * B.radius) ∩ ⋃ β ∈ {β ∈ H | β.generation < B.label.generation},
          eBall β.center (6 * cAttach d * (cRad d * β.radius)) := by
      rintro x ⟨hx, hxU⟩
      obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxU
      obtain ⟨hβ, hsub⟩ := closure_retainedBall_subset_nominal hd hH hL hA ht ht' hD.1
      exact ⟨hx, mem_iUnion₂.mpr ⟨D.label, ⟨hβ, hD.2⟩, hsub hxD⟩⟩
    have hpr : 0 < B.radius / (100 * Real.sqrt (d : ℝ)) := by positivity
    rw [volume_eBall_scale B.center z h2 hpr]
    have he : (B.radius / (100 * Real.sqrt (d : ℝ))) / (2 * B.radius) =
        1 / (200 * Real.sqrt (d : ℝ)) := by
      field_simp [hb.ne', hsqrt.ne']; ring
    rw [he]
    exact ((measure_mono hsub).trans hV).trans_lt <|
      ENNReal.mul_lt_mul_left (volume_eBall_pos _ h2) (volume_eBall_ne_top _ _)
        ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))
  constructor
  · rcases Bs.eq_empty_or_nonempty with hE | ⟨β, hβ⟩
    · simp [hE, obstacleSet, ballsSet]
    · obtain ⟨y, hy, _⟩ := hPoint β hβ
      exact ⟨y, hy⟩
  · intro β hβ x hx
    obtain ⟨y, hy, hyβ⟩ := hPoint β hβ
    rw [hBeq] at hβ
    obtain ⟨B, hB, rfl⟩ := hβ
    change x ∈ closure B.ball at hx
    rw [closure_ball_eq_closedEBall (retained_member_pos hd hH hL ht ht' hB)] at hx
    have hx' : vecEuclideanNorm (x - B.center) ≤ B.radius := hx
    have hy' : vecEuclideanNorm (y - B.center) < 1.1 * B.radius := hyβ
    have h := norm_sub_le_path x B.center y
    rw [vecEuclideanNorm_sub_comm B.center y] at h
    change exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * B.radius
    exact (exteriorDepth_le_of_mem hy).trans (by linarith only [hx', hy', h])

end IsotropicDrift.Construction

end
