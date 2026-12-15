/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Deletion
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The obstacle obtained by deleting one hole

The obstacle used in Section 11 is the closure of the union of the
other holes. It is fixed by the deletion theorem Section 7.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem patch_holeList_rescaled {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) :
    IsRescaledList H (1.2 * cRad d) (holeList H) := by
  have hA : 1 ≤ 1.2 * cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ h
    cases h
    rfl
  · rintro _ ⟨β, hβ, rfl⟩
    have hpos := (hH.1.1 β hβ).1
    change β ∈ H ∧ β.radius ≤ 1.2 * (cRad d * β.radius) ∧
      1.2 * (cRad d * β.radius) ≤ (1.2 * cRad d) * β.radius ∧
      vecEuclideanNorm (β.center - β.center) ≤ (1.2 * cRad d) * β.radius
    rw [← mul_assoc, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact ⟨hβ, le_mul_of_one_le_left hpos.le hA, le_rfl,
      mul_nonneg (zero_le_one.trans hA) hpos.le⟩

private theorem ballsSet_retainedLabels (t : ℝ) (L : Set (LBall d)) :
    ballsSet (retainedLabels t L) = ballsUnion (obstacleBalls t L) := by
  unfold ballsSet retainedLabels ballsUnion
  ext x
  simp only [mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩

private theorem union_remove_component {Bs : Set (LBall d)} {D : Set (Vec d)}
    (hD : D ∈ components (ballsUnion Bs)) (hpos : ∀ B ∈ Bs, 0 < B.radius) :
    ballsUnion {B ∈ Bs | ¬ B.ball ⊆ D} = ballsUnion Bs \ D := by
  have hC : {D} ⊆ components (ballsUnion Bs) := singleton_subset_iff.mpr hD
  ext x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp hx
    have hBs : B.ball ⊆ ballsUnion Bs := fun _ hy => mem_ballsUnion_iff.mpr ⟨B, hB.1, hy⟩
    have hsep := subset_sUnion_components_or_disjoint (isPreconnected_eBall (hpos B hB.1)) hBs hC
    rw [sUnion_singleton] at hsep
    refine ⟨hBs hxB, ?_⟩
    exact hsep.elim (fun h => (hB.2 h).elim) (fun h => Set.disjoint_left.mp h hxB)
  · rintro ⟨hx, hxD⟩
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp hx
    exact mem_ballsUnion_iff.mpr ⟨B, ⟨hB, fun h => hxD (h hxB)⟩, hxB⟩

private theorem union_other_holes {H : Set (Label d)} {D : Hole d}
    (hD : D ∈ holeSet H)
    (hcomp : Hole.carrier '' holeSet H = components (ballsUnion (obstacleBalls 2.50 (holeList H))))
    (hinj : InjOn Hole.carrier (holeSet H)) :
    (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier) =
      ballsUnion (obstacleBalls 2.50 (holeList H)) \ D.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨D', ⟨hD', hne⟩, hxD'⟩ := mem_iUnion₂.mp hx
    refine ⟨component_subset hD'.1 hxD', fun hxD => ?_⟩
    exact hne (hinj hD' hD ((component_eq_at hD'.1 hxD').symm.trans (component_eq_at hD.1 hxD)))
  · rintro ⟨hx, hxD⟩
    have hmem : connectedComponentIn (ballsUnion (obstacleBalls 2.50 (holeList H))) x ∈
        Hole.carrier '' holeSet H := hcomp ▸ ⟨x, hx, rfl⟩
    obtain ⟨D', hD', he⟩ := hmem
    have hxD' : x ∈ D'.carrier := he ▸ mem_connectedComponentIn hx
    exact mem_iUnion₂_of_mem (show D' ∈ {D' ∈ holeSet H | D' ≠ D} from
      ⟨hD', fun h => hxD (h ▸ hxD')⟩) hxD'

/-- The deletion in Section 11 gives a fixed obstacle disjoint
from the distinguished hole, for the extension in Section 11. -/
theorem patch_fixed_exterior_obstacle (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ)
        (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        ∃ Bs : Set (Label d), IsFixedObstacleBalls p n Bs ∧
          obstacleSet Bs = closure (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier) ∧
          Disjoint D.carrier (obstacleSet Bs) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (fixed_delete_components hd)
    (holes_are_components hd))
  intro K α S ⟨hdelete, hholes⟩ E η Lam n H hH D hD
  let L := holeList H
  let L' := {c ∈ L | ¬ eBall c.center (2.50 * c.radius) ⊆ D.carrier}
  have hA : 1 ≤ 1.2 * cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hattach := ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hA' : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hA, hattach]
  have hL : IsRescaledList H (1.2 * cRad d) L := patch_holeList_rescaled hH
  have hL' : IsRescaledList H (1.2 * cRad d) L' :=
    ⟨hL.1.mono fun _ h => h.1, fun B hB => hL.2 B hB.1⟩
  have hC : {D.carrier} ⊆ components (fixedObstacle 2.50 L) :=
    singleton_subset_iff.mpr hD.1
  have hdel := hdelete n H hH _ hA hA' L hL 2.50 (by norm_num) le_rfl {D.carrier} hC
  rw [sUnion_singleton] at hdel
  have hK : obstacleSet (retainedLabels 2.50 L') =
      closure (ballsUnion (obstacleBalls 2.50 L) \ D.carrier) := by
    rw [obstacleSet, ballsSet_retainedLabels, hdel,
      union_remove_component hD.1 (fun _ h => retained_member_pos hd hH hL
        (by norm_num) le_rfl h)]
  obtain ⟨⟨hcomp, hinj⟩, _⟩ := hholes n H hH
  have hother := union_other_holes hD hcomp hinj
  refine ⟨retainedLabels 2.50 L', ⟨H, hH, _, 2.50, L', hA', hA, hL',
    by norm_num, le_rfl, rfl⟩, hK.trans (congrArg closure hother.symm), ?_⟩
  have hopen : IsOpen D.carrier := by
    obtain ⟨x, _, hD'⟩ := hD.1
    rw [← hD']
    exact (isOpen_ballsUnion _).connectedComponentIn
  rw [hK]
  exact disjoint_sdiff_right.closure_right hopen

end IsotropicDrift.Foundations.PatchCore
