/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Deletion
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.Attached
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Geometry for the annular lift

The retained balls meeting the larger annulus have smaller generation
than the distinguished root, as used in Section 11.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem rescaled_hole_list {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) :
    IsRescaledList H (1.2 * cRad d) (holeList H) := by
  let A := 1.2 * cRad d
  have hA : 1 ≤ A := by
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    dsimp only [A, cRad]
    linarith only [h]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨β, hβ, rfl⟩
    have hp := (hH.1.1 β hβ).1
    change β ∈ H ∧ β.radius ≤ 1.2 * (cRad d * β.radius) ∧
      1.2 * (cRad d * β.radius) ≤ A * β.radius ∧
      vecEuclideanNorm (β.center - β.center) ≤ A * β.radius
    rw [← mul_assoc, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact ⟨hβ, le_mul_of_one_le_left hp.le hA, le_rfl,
      mul_nonneg (zero_le_one.trans hA) hp.le⟩

private theorem root_at_holeGen {H : Set (Label d)} {D : Hole d} (hD : D ∈ holeSet H) :
    HasRootGeneration (obstacleBalls 2.50 (holeList H)) D (holeRootGen H D) := by
  obtain ⟨B, hB, hc, hr⟩ := hD.2
  change sInf {j | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D j} ∈
    {j | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D j}
  exact Nat.sInf_mem ⟨B.label.generation, B, hB, hc, hr, rfl⟩

private theorem annulus_plus_open (x : Vec d) (R : ℝ) : IsOpen (clearAplus x R) := by
  have hc : Continuous (fun y : Vec d => vecEuclideanNorm (y - x)) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The hypotheses on the obstacle, generation and scale in
Section 8 hold for each annulus of Section 11.
In addition, balls meeting its padded annulus have radius at most `g R`,
as used in Section 11. -/
theorem patch_clearHyp (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        IsFixedObstacleBalls p n (holeBalls p H) ∧
        ClearHyp p n (holeBalls p H) D.rootCenter D.rootRadius (holeGen p H D) ∧
        ∀ β ∈ holeBalls p H,
          (closure (eBall β.center β.radius) ∩ clearAplus D.rootCenter D.rootRadius).Nonempty →
            β.radius ≤ gHole S * D.rootRadius := by
  have hscale : ForHierarchyScales d fun K α S => 100 ≤ K.tau α * S.mBase :=
    forHierarchyScales_fixed_geometry fun _ _ _ _ hm _ _ => hm
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
      (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
        (ForHierarchyScales.and (fixed_obstacle_attached hd)
          (ForHierarchyScales.and (attached_root_structure hd) hscale)))))
  intro K α S ⟨hRoots, hComp, hNear, hFixed, hStructure, hm⟩ E η Lam n H hH D hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  let L := holeList H
  let Bs := obstacleBalls 2.50 L
  have hA : 1 ≤ 1.2 * cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hCA := ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hAb : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hCA, hA]
  have hL : IsRescaledList H (1.2 * cRad d) L := rescaled_hole_list hH
  have hab := (hFixed n H hH _ hA hAb L hL 2.50 (by norm_num) le_rfl).2.2.1
  have hstruct := (hStructure n H hH 0 le_rfl (by unfold varthetaD; positivity) Bs hab.1 hab.2.1).1
  obtain ⟨R, hR, _, hRr, hRk⟩ := root_at_holeGen hD
  have hNom := retained_member_bounds hd hH hL hAb (by norm_num) le_rfl hR.1
  have hp := (hH.1.1 R.label hNom.1).1
  have hRpos := retained_member_pos hd hH hL (by norm_num) le_rfl hR.1
  have hGeneration {B : LBall d} (hB : B ∈ Bs)
      (hMeet : (closure B.ball ∩ clearAplus D.rootCenter D.rootRadius).Nonempty) :
      B.label.generation < R.label.generation := by
    obtain ⟨x, hxB, hxA⟩ := hMeet
    obtain ⟨y, hyA, hyB⟩ :=
      (mem_closure_iff.mp hxB) _ (annulus_plus_open _ _) hxA
    have hy : y ∈ ballsUnion Bs := mem_ballsUnion_iff.mpr ⟨B, hB, hyB⟩
    have hyComp : connectedComponentIn (ballsUnion Bs) y ∈ components (fixedObstacle 2.50 L) :=
      ⟨y, hy, rfl⟩
    rw [← (hComp n H hH).1.1] at hyComp
    obtain ⟨D', hD', hD'y⟩ := hyComp
    have hyD' : y ∈ D'.carrier := hD'y ▸ mem_connectedComponentIn hy
    have hne : D' ≠ D := by
      intro he
      have hyD := (hRoots n H hH D hD).2.2.2 (he ▸ hyD')
      change 1.08 * D.rootRadius < vecEuclideanNorm (y - D.rootCenter) ∧ _ at hyA
      change vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius at hyD
      linarith only [hyA.1, hyD, hRr ▸ hRpos]
    have hyBig : y ∈ eBall D.rootCenter (2.2 * D.rootRadius) :=
      eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hRr ▸ hRpos).le) hyA.2
    have hlt := (hNear n H hH D hD D' hD' hne ⟨y, hyD', hyBig⟩).1
    obtain ⟨T, hT, _, _, hTk⟩ := root_at_holeGen hD'
    have hBsub : B.ball ⊆ D'.carrier :=
      preconnected_subset_component hD'.1
        (isPreconnected_eBall (retained_member_pos hd hH hL (by norm_num) le_rfl hB))
        (fun _ z => mem_ballsUnion_iff.mpr ⟨B, hB, z⟩) hyB hyD'
    exact ((hstruct D'.carrier hD'.1 T hT).1 B hB hBsub).trans_lt
      (hTk.trans_lt (hlt.trans_eq hRk.symm))
  refine ⟨⟨H, hH, _, 2.50, L, hAb, hA, hL, by norm_num, le_rfl, rfl⟩, ?_, ?_⟩
  · change ClearHyp p n _ _ _ (holeRootGen H D)
    rw [← hRk]
    refine ⟨hRr ▸ hRpos, (hH.1.1 _ hNom.1).2.1, ((hH.1.1 _ hNom.1).2.2).trans (Nat.le_succ _),
      ?_, ?_⟩
    · rw [hRr]
      exact (hH.2.2.1 _ hNom.1).1.trans
        ((le_mul_of_one_le_left hp.le (by norm_num)).trans hNom.2.1)
    · rintro _ ⟨B, hB, rfl⟩ hge
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge hge) (hGeneration hB ⟨x, hx⟩)
  · rintro _ ⟨B, hB, rfl⟩ hMeet
    change B.radius ≤ _
    rw [hRr]
    exact retained_radius_gap hd hH hL hAb (by norm_num) le_rfl hm hB hR.1
      (hGeneration hB hMeet)

end IsotropicDrift.Foundations.PatchCore
