/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.Attached
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The balls `B_{1.65 r_D}(x_D)` of one root generation are disjoint (Section 11)

Two distinct holes of one root generation are `(1.4 - 6g) max{r_D, r_{D'}}`-apart
(`attached_root_structure`), while two overlapping balls of radii `1.65 r_D`, `1.65 r_{D'}` have
centres at distance `< 1.65 (r_D + r_{D'})`; points of the root balls at the fraction `0.6` of the
way to a common point of the two balls are then at distance `< 1.32 max{r_D, r_{D'}}`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem hole165_list_rescaled {K : DimensionalConstants d} {α : ℝ}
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

private theorem hole165_root_gen_eq {K : DimensionalConstants d} {α : ℝ}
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

/-- The balls `B_{1.65 r_D}(x_D)` of two distinct holes of one root generation are disjoint. -/
theorem same_generation_balls_disjoint_165 (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D → holeRootGen H D' = holeRootGen H D →
        Disjoint (eBall D.rootCenter (1.65 * D.rootRadius))
          (eBall D'.rootCenter (1.65 * D'.rootRadius)) := by
  have hscales : ForHierarchyScales d fun K α S =>
      gHole S ≤ 1 / 1000000 ∧ 100 ≤ K.tau α * S.mBase :=
    forHierarchyScales_fixed_geometry fun _ _ _ _ hm hg hsmall => ⟨small_gHole hg hsmall, hm⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (fixed_obstacle_attached hd)
    (ForHierarchyScales.and (attached_root_structure hd)
    (ForHierarchyScales.and hscales (hole_roots hd))))
  intro K α S ⟨hfixed, hstructure, ⟨hg, hm⟩, hroots⟩ n H hH D hD D' hD' hne hgen
  have hc : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
      (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hcr : (5 : ℝ) ≤ cRad d := by
    unfold cRad
    have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hA : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hc, hcr]
  have hL := hole165_list_rescaled hH
  obtain ⟨hlist, hI, hII⟩ := (hfixed n H hH _ (by linarith only [hcr]) hA _ hL 2.50
    (by norm_num) le_rfl).2.2.1
  have hsep := (hstructure n H hH 0 le_rfl (by unfold varthetaD; positivity) _ hlist hI).2
  obtain ⟨-, -, hinD, -⟩ := hroots n H hH D hD
  obtain ⟨-, -, hinD', -⟩ := hroots n H hH D' hD'
  have hDm := hD
  have hD'm := hD'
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
  have hgT := hole165_root_gen_eq hII hD'm hT hcT hrT
  have hgR := hole165_root_gen_eq hII hDm hR hcR hrR
  have hge : T.label.generation = R.label.generation := by rw [← hgT, ← hgR]; exact hgen
  have hp : 0 < R.radius := retained_member_pos hd hH hL (by norm_num) le_rfl hR.1
  have hp' : 0 < T.radius := retained_member_pos hd hH hL (by norm_num) le_rfl hT.1
  have hgs : (1.39 : ℝ) ≤ 1.4 - 6 * gHole S := by linarith only [hg]
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have hz1 : vecEuclideanNorm (z - D.rootCenter) < 1.65 * D.rootRadius := hz
  have hz2 : vecEuclideanNorm (z - D'.rootCenter) < 1.65 * D'.rootRadius := hz'
  rw [hrR] at hz1
  rw [hrT] at hz2
  set c := D.rootCenter with hc0
  set c' := D'.rootCenter with hc0'
  let x := c + (0.6 : ℝ) • (z - c)
  let y := c' + (0.6 : ℝ) • (z - c')
  have hx : x ∈ D.carrier := by
    apply hinD
    change vecEuclideanNorm (x - D.rootCenter) < D.rootRadius
    have : x - c = (0.6 : ℝ) • (z - c) := add_sub_cancel_left _ _
    rw [hrR, this, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6)]
    linarith only [hz1, hp]
  have hy : y ∈ D'.carrier := by
    apply hinD'
    change vecEuclideanNorm (y - D'.rootCenter) < D'.rootRadius
    have : y - c' = (0.6 : ℝ) • (z - c') := add_sub_cancel_left _ _
    rw [hrT, this, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6)]
    linarith only [hz2, hp']
  have hxy : x - y = (0.4 : ℝ) • (c - c') := by
    funext i
    simp only [x, y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcc : vecEuclideanNorm (c - c') < 1.65 * (R.radius + T.radius) := by
    have h1 := euclidean_dist_triangle c z c'
    rw [vecEuclideanNorm_sub_comm c z] at h1
    linarith only [h1, hz1, hz2]
  have hxyn : vecEuclideanNorm (x - y) < 0.66 * (R.radius + T.radius) := by
    rw [hxy, vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4)]
    linarith only [hcc]
  have hs1 := hsep D'.carrier hD'c D.carrier hDc hcar T R hT hR hge.ge y hy x hx
  have hs2 := hsep D.carrier hDc D'.carrier hD'c hcar.symm R T hR hT hge.le x hx y hy
  rw [vecEuclideanNorm_sub_comm] at hs1
  nlinarith only [hs1, hs2, hxyn, hgs, hp, hp']
