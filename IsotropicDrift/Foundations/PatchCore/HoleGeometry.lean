/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.Attached
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometry near one hole

The relative root generation and radii of the holes meeting a patch ball
(Section 11).
-/

public section

open Set

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem hole_list_rescaled {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) :
    IsRescaledList H (1.2 * cRad d) (holeList H) := by
  have hrad : (1 : ℝ) ≤ 1.2 * cRad d := by
    unfold cRad
    have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [h]
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    have hpos := (hH.1.1 a ha).1
    have hmul : 1.2 * (cRad d * a.radius) = (1.2 * cRad d) * a.radius :=
      (mul_assoc _ _ _).symm
    refine ⟨ha, ?_, hmul.le, ?_⟩
    · change a.radius ≤ 1.2 * (cRad d * a.radius)
      rw [hmul]
      exact le_mul_of_one_le_left hpos.le hrad
    · change vecEuclideanNorm (a.center - a.center) ≤ _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hrad) hpos.le

private theorem hole_root_gen_eq {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {H : Set (Label d)} {D : Hole d} {R : LBall d}
    (hII : AttachedClauseII S (obstacleBalls 2.50 (holeList H))) (hD : D ∈ holeSet H)
    (hR : IsRootIn (obstacleBalls 2.50 (holeList H)) D.carrier R)
    (hc : D.rootCenter = R.center) (hr : D.rootRadius = R.radius) :
    holeRootGen H D = R.label.generation := by
  obtain ⟨T, hT, huniq⟩ := (hII.1 D.carrier hD.1).1
  have hs : {k | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k} =
      {R.label.generation} := by
    ext k
    constructor
    · rintro ⟨B, hB, _, _, hk⟩
      have hBR := (huniq B hB).trans (huniq R hR).symm
      exact hk.symm.trans (congrArg (fun b : LBall d => b.label.generation) hBR)
    · intro hk
      exact ⟨R, hR, hc, hr, (Set.mem_singleton_iff.mp hk).symm⟩
  rw [holeRootGen, hs, csInf_singleton]

private theorem exists_close_point_in_root_ball {c y : Vec d} {R : ℝ}
    (hR : 0 < R) (hy : y ∈ eBall c (2.2 * R)) :
    ∃ x ∈ eBall c R, vecEuclideanNorm (y - x) < 1.3 * R := by
  let s := vecEuclideanNorm (y - c)
  by_cases hs : s ≤ 0.9 * R
  · exact ⟨c, eBall_center_mem hR, by change s < _; linarith only [hs, hR]⟩
  have hs₀ : 0 < s := (mul_pos (by norm_num) hR).trans (lt_of_not_ge hs)
  let a := 0.9 * R / s
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) hR.le) hs₀.le
  have ha' : a ≤ 1 := (div_le_one hs₀).2 (le_of_not_ge hs)
  have hm : a * s = 0.9 * R := div_mul_cancel₀ _ hs₀.ne'
  let x := c + a • (y - c)
  refine ⟨x, ?_, ?_⟩
  · change vecEuclideanNorm (x - c) < R
    have hx : x - c = a • (y - c) := add_sub_cancel_left _ _
    rw [hx, vecEuclideanNorm_smul, abs_of_nonneg ha]
    change a * s < R
    linarith only [hm, hR]
  · have hx : y - x = (1 - a) • (y - c) := by
      rw [sub_smul, one_smul]
      exact sub_add_eq_sub_sub _ _ _
    rw [hx, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr ha')]
    change (1 - a) * s < _
    change s < 2.2 * R at hy
    rw [sub_mul, one_mul, hm]
    linarith only [hy]

/-- The neighborhood bound of Section 11. Every other hole meeting
the ball of radius 2.2 times the root radius has lower root generation
and root radius at most g times the reference root radius. -/
theorem hole_gen_lt_and_radius_le_of_meets_patch_ball (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D →
        (D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius)).Nonempty →
        holeRootGen H D' < holeRootGen H D ∧ D'.rootRadius ≤ gHole S * D.rootRadius := by
  have hscales : ForHierarchyScales d fun K α S =>
      gHole S ≤ 1 / 1000000 ∧ 100 ≤ K.tau α * S.mBase :=
    forHierarchyScales_fixed_geometry fun _ _ _ _ hm hg hsmall => ⟨small_gHole hg hsmall, hm⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (fixed_obstacle_attached hd)
    (ForHierarchyScales.and (attached_root_structure hd) hscales))
  intro K α S ⟨hfixed, hstructure, hg, hm⟩ n H hH D hD D' hD' hne hmeet
  have hc : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hcr : (5 : ℝ) ≤ cRad d := by
    unfold cRad
    have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hA : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hc, hcr]
  have hL := hole_list_rescaled hH
  obtain ⟨hlist, hI, hII⟩ := (hfixed n H hH _ (by linarith only [hcr]) hA
    _ hL 2.50 (by norm_num) le_rfl).2.2.1
  have hsep := (hstructure n H hH 0 le_rfl (by unfold varthetaD; positivity)
    _ hlist hI).2
  obtain ⟨hDc, R, hR, hcR, hrR⟩ := hD
  obtain ⟨hD'c, T, hT, hcT, hrT⟩ := hD'
  have hcar : D'.carrier ≠ D.carrier := by
    intro he
    have hT' : IsRootIn (obstacleBalls 2.50 (holeList H)) D.carrier T := he ▸ hT
    obtain ⟨B, _, hB⟩ := (hII.1 D.carrier hDc).1
    have heq := (hB T hT').trans (hB R hR).symm
    have hcc : D'.rootCenter = D.rootCenter := hcT.trans (heq ▸ hcR.symm)
    have hrr : D'.rootRadius = D.rootRadius := hrT.trans (heq ▸ hrR.symm)
    apply hne
    cases D
    cases D'
    cases he
    cases hcc
    cases hrr
    rfl
  have hp : 0 < R.radius := retained_member_pos hd hH hL (by norm_num) le_rfl hR.1
  have hk : T.label.generation < R.label.generation := by
    by_contra! h
    obtain ⟨y, hy, hyB⟩ := hmeet
    rw [hcR, hrR] at hyB
    obtain ⟨x, hx, hxy⟩ := exists_close_point_in_root_ball hp hyB
    have hs := hsep D'.carrier hD'c D.carrier hDc hcar T R hT hR h y hy x (hR.2.2 hx)
    have hb : 1.3 ≤ 1.4 - 6 * gHole S := by linarith only [hg]
    exact hxy.not_ge ((mul_le_mul_of_nonneg_right hb hp.le).trans hs)
  have hgT := hole_root_gen_eq hII (show D' ∈ holeSet H from ⟨hD'c, T, hT, hcT, hrT⟩) hT hcT hrT
  have hgR := hole_root_gen_eq hII (show D ∈ holeSet H from ⟨hDc, R, hR, hcR, hrR⟩) hR hcR hrR
  rw [hgT, hgR, hrT, hrR]
  exact ⟨hk, retained_radius_gap hd hH hL hA (by norm_num) le_rfl hm hT.1 hR.1 hk⟩

/-- The containment of the smaller cutoff balls at Section 11.
The other holes are those meeting the ball of radius 1.4 times the reference radius. -/
theorem neighbor_ball_subset_of_meets_patch_ball (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D →
        (D'.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty →
        vecEuclideanNorm (D'.rootCenter - D.rootCenter) <
            1.4 * D.rootRadius + 1.01 * D'.rootRadius ∧
        eBall D'.rootCenter (1.7 * D'.rootRadius) ⊆
          eBall D.rootCenter (1.41 * D.rootRadius) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and
    (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
    (ForHierarchyScales.and (hole_roots hd)
      (holeScale_small (show (0 : ℝ) < 1 / 1000000 by norm_num))))
  intro K α S ⟨hnear, hroots, hg, _⟩ n H hH D hD D' hD' hne ⟨y, hyD', hyD⟩
  obtain ⟨⟨β, hβ, _, hR, _⟩, _, _, _⟩ := hroots n H hH D hD
  have hRpos : 0 < D.rootRadius := by
    rw [hR]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hy₂ : y ∈ eBall D.rootCenter (2.2 * D.rootRadius) :=
    eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hRpos.le) hyD
  have hr := (hnear n H hH D hD D' hD' hne ⟨y, hyD', hy₂⟩).2
  have hy' := (hroots n H hH D' hD').2.2.2 hyD'
  change vecEuclideanNorm (y - D'.rootCenter) < 1.01 * D'.rootRadius at hy'
  change vecEuclideanNorm (y - D.rootCenter) < 1.4 * D.rootRadius at hyD
  have hcenters := euclidean_dist_triangle D'.rootCenter y D.rootCenter
  rw [vecEuclideanNorm_sub_comm D'.rootCenter y] at hcenters
  have hcenter : vecEuclideanNorm (D'.rootCenter - D.rootCenter) <
      1.4 * D.rootRadius + 1.01 * D'.rootRadius := by
    linarith only [hcenters, hy', hyD]
  refine ⟨hcenter, fun x hx => ?_⟩
  change vecEuclideanNorm (x - D'.rootCenter) < 1.7 * D'.rootRadius at hx
  change vecEuclideanNorm (x - D.rootCenter) < 1.41 * D.rootRadius
  have hsmall := hr.trans (mul_le_mul_of_nonneg_right hg.le hRpos.le)
  linarith only [euclidean_dist_triangle x D'.rootCenter D.rootCenter, hx, hcenter, hsmall, hRpos]

end IsotropicDrift.Foundations.PatchCore
