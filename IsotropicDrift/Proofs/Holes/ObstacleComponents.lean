/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hole components and the old obstacle
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)}

private theorem cRad_lower : (5 : ℝ) ≤ cRad d := by
  unfold cRad
  have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
  linarith only [this]

private theorem cAttach_lower (hd : 3 ≤ d) : cRad d ≤ cAttach d :=
  ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le

private theorem nominal_rescaled (hH : IsAdmissibleHierarchy S n H) :
    IsRescaledList H 1 (nominalList H) := by
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨ha, le_rfl, by rw [one_mul], ?_⟩
    rw [sub_self, one_mul, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact (hH.1.1 a ha).1.le

private theorem holeList_rescaled (hH : IsAdmissibleHierarchy S n H) :
    IsRescaledList H (1.2 * cRad d) (holeList H) := by
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    have hp := (hH.1.1 a ha).1
    have hm : 1 ≤ 1.2 * cRad d := by linarith only [cRad_lower (d := d)]
    have he : 1.2 * (cRad d * a.radius) = (1.2 * cRad d) * a.radius := by ring
    refine ⟨ha, ?_, he.le, ?_⟩
    · change a.radius ≤ 1.2 * (cRad d * a.radius)
      rw [he]
      exact le_mul_of_one_le_left hp.le hm
    · change PDE.vecEuclideanNorm (a.center - a.center) ≤ _
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hm) hp.le

private theorem nominal_bound (hd : 3 ≤ d) : (1 : ℝ) ≤ 2 * cAttach d := by
  linarith only [cAttach_lower hd, cRad_lower (d := d)]

private theorem holeList_bounds (hd : 3 ≤ d) :
    1 ≤ 1.2 * cRad d ∧ 1.2 * cRad d ≤ 2 * cAttach d := by
  constructor <;> linarith only [cAttach_lower hd, cRad_lower (d := d)]

private theorem rootedComponents_carriers {Bs : Set (LBall d)}
    (h : AttachedClauseII S Bs) :
    Hole.carrier '' rootedComponents Bs = components (ballsUnion Bs) ∧
      Set.InjOn Hole.carrier (rootedComponents Bs) := by
  constructor
  · ext D
    constructor
    · rintro ⟨E, hE, rfl⟩
      exact hE.1
    · intro hD
      obtain ⟨R, hR, _⟩ := (h.1 D hD).1
      exact ⟨⟨D, R.center, R.radius⟩, ⟨hD, R, hR, rfl, rfl⟩, rfl⟩
  · rintro ⟨D, x, r⟩ ⟨hD, R, hR, hx, hr⟩ ⟨E, y, s⟩ ⟨_, T, hT, hy, hs⟩ hEq
    change D = E at hEq
    subst E
    obtain ⟨Q, _, hu⟩ := (h.1 D hD).1
    have he : R = T := (hu R hR).trans (hu T hT).symm
    subst T
    cases hx
    cases hr
    cases hy
    cases hs
    rfl

private theorem rootedComponents_cover {Bs : Set (LBall d)} (h : AttachedClauseII S Bs) :
    ballsUnion Bs ⊆ ⋃ D ∈ rootedComponents Bs, D.carrier := by
  intro x hx
  have hc : connectedComponentIn (ballsUnion Bs) x ∈ components (ballsUnion Bs) :=
    ⟨x, hx, rfl⟩
  obtain ⟨D, hD, he⟩ := (rootedComponents_carriers h).1.symm ▸ hc
  exact mem_iUnion.mpr ⟨D, mem_iUnion.mpr
    ⟨hD, he.symm ▸ mem_connectedComponentIn hx⟩⟩

private theorem ballUnion_mono_factor (hH : IsAdmissibleHierarchy S n H)
    {a b : ℝ} (hab : a ≤ b) : ballUnion a H ⊆ ballUnion b H := by
  intro x hx
  obtain ⟨β, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr
    ⟨hβ, eBall_mono_radius _ (mul_le_mul_of_nonneg_right hab (hH.1.1 β hβ).1.le) hx⟩⟩

private theorem nominal_union (t : ℝ) : listUnion t (nominalList H) = ballUnion t H := by
  ext x
  simp only [listUnion, ballUnion, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, hx⟩
    exact ⟨β, hβ, hx⟩
  · rintro ⟨β, hβ, hx⟩
    exact ⟨_, ⟨β, hβ, rfl⟩, hx⟩

private theorem large_ball_in_holeList {β : Label d} (hβ : β ∈ H) :
    eBall β.center (3 * (cRad d * β.radius)) ⊆ listUnion 2.50 (holeList H) := by
  intro x hx
  refine mem_iUnion.mpr ⟨⟨β, β.center, 1.2 * (cRad d * β.radius)⟩,
    mem_iUnion.mpr ⟨⟨β, hβ, rfl⟩, ?_⟩⟩
  convert hx using 2
  ring

private theorem ballUnion_in_bigObstacle (hH : IsAdmissibleHierarchy S n H)
    (hs : listUnion 2.50 (holeList H) ⊆ fixedObstacle 2.50 (holeList H)) :
    ballUnion 2.6 H ⊆ fixedObstacle 2.50 (holeList H) := by
  intro x hx
  obtain ⟨β, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
  have hp := (hH.1.1 β hβ).1
  have hrad : 2.6 * β.radius ≤ 3 * (cRad d * β.radius) := by
    have hm := mul_le_mul_of_nonneg_right (cRad_lower (d := d)) hp.le
    linarith only [hm, hp]
  exact hs (large_ball_in_holeList hβ (eBall_mono_radius _ hrad hx))

private theorem sqrt_g_small (hg : gHole S < 1 / 1000000) :
    1 + 10 * Real.sqrt (gHole S) ≤ 1.01 := by
  have hs := Real.sqrt_le_sqrt hg.le
  rw [show (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq
    (by norm_num : (0 : ℝ) ≤ 1 / 1000)] at hs
  linarith only [hs]

/-- From `fixed_obstacle_attached` (Section 7): the carriers of the holes are exactly the components of the fixed
obstacle, and a hole is determined by its carrier; likewise for the old obstacle. -/
theorem holes_are_components_of_fixed_obstacle_attached (hd : 3 ≤ d)
    (hAttached : ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅)) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      (Hole.carrier '' holeSet H = components (fixedObstacle 2.50 (holeList H)) ∧
        Set.InjOn Hole.carrier (holeSet H)) ∧
      Hole.carrier '' oldComponents H = components (oldObstacleSet H) ∧
        Set.InjOn Hole.carrier (oldComponents H) := by
  apply hAttached.mono
  intro K α S hF n H hH
  have hn := hF n H hH 1 le_rfl (nominal_bound hd) _ (nominal_rescaled hH) 2.50
    (by norm_num) le_rfl
  have hb := hF n H hH _ (holeList_bounds hd).1 (holeList_bounds hd).2 _
    (holeList_rescaled hH) 2.50 (by norm_num) le_rfl
  exact ⟨rootedComponents_carriers hb.2.2.1.2.2, rootedComponents_carriers hn.2.2.1.2.2⟩

/-- Conditional on `fixed_obstacle_attached` (unproved):
**`d.bigobstacle`, roots of the holes** (Section 7). -/
theorem hole_roots_of_fixed_obstacle_attached (hd : 3 ≤ d)
    (hAttached : ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅)) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      (∃ β ∈ H, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius) ∧
        HasRootGeneration (obstacleBalls 2.50 (holeList H)) D β.generation) ∧
      D.rootRadius ≤ S.r n ∧ eBall D.rootCenter D.rootRadius ⊆ D.carrier ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
  apply (hAttached.and (holeScale_small (by norm_num : (0 : ℝ) < 1 / 1000000))).mono
  intro K α S ⟨hF, hg, hw⟩ n H hH D hD
  have hb := hF n H hH _ (holeList_bounds hd).1 (holeList_bounds hd).2 _
    (holeList_rescaled hH) 2.50 (by norm_num) le_rfl
  obtain ⟨hD, R, hR, hc, hr⟩ := hD
  obtain ⟨Q, hQ, hQR⟩ := hR.1
  obtain ⟨c, hcL, he⟩ := ((hb.2.2.2 Q hQ).1.mp (hQR ▸ hR.2.1))
  obtain ⟨β, hβ, rfl⟩ := hcL
  have hRC : R.center = β.center := congrArg LBall.center (hQR.symm.trans he)
  have hRR : R.radius = 3 * (cRad d * β.radius) := by
    rw [← hQR, he]
    change 2.50 * (1.2 * (cRad d * β.radius)) = _
    ring
  have hgen : R.label.generation = β.generation :=
    congrArg (fun B : LBall d => B.label.generation) (hQR.symm.trans he)
  refine ⟨⟨β, hβ, hc.trans hRC, hr.trans hRR, R, hR, hc, hr, hgen⟩, ?_, ?_, ?_⟩
  · rw [hr, hRR]
    have hr₀ : (0 : ℝ) < S.r 0 := by unfold ScaleParameters.r; positivity
    have hτ := hierarchy_tau_pos (K := K) S.one_lt_alpha
    have hle := Real.rpow_le_rpow_of_nonpos hr₀ (holeScale_radius_mono S (Nat.zero_le
      (β.generation - 1))) (neg_nonpos.mpr (by positivity : 0 ≤ 2.25 * K.tau α))
    have hpos : 0 ≤ S.r β.generation := by unfold ScaleParameters.r; positivity
    have h₁ := (hH.2.2.1 β hβ).2
    calc
      _ ≤ 3 * (S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation) :=
        mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ ≤ 3 * ((1 / 3) * S.r β.generation) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle.trans hw.le) hpos)
          (by norm_num)
      _ = S.r β.generation := by ring
      _ ≤ S.r n := holeScale_radius_mono S (hH.1.1 β hβ).2.2
  · rw [hc, hr]
    exact hR.2.2
  · rw [hc, hr]
    have hp := (hH.1.1 β hβ).1
    have hRpos : 0 ≤ R.radius := by
      rw [hRR]
      exact mul_nonneg (by norm_num)
        (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 5).trans cRad_lower) hp.le)
    exact ((hb.2.2.1.2.2).1 _ hD).2 R hR |>.trans
      (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (sqrt_g_small hg) hRpos))

/-- Conditional on `fixed_obstacle_attached` and `fixed_sandwich` (unproved):
**`d.bigobstacle`, nesting** (Section 7): `B_{2.50}[ℋ] ⊆ 𝒦(ℋ) ⊆ B_{2.6}[ℋ] ⊆ ⋃𝒟(ℋ)`. -/
theorem obstacle_nesting_of_fixed_obstacle_attached_and_fixed_sandwich (hd : 3 ≤ d)
    (hAttached : ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅))
    (hSandwich : ForFixedLists d fun _ _ S _ _ _ L t =>
      listUnion t L ⊆ fixedObstacle t L ∧
        fixedObstacle t L ⊆ listUnion ((1 + 10 * Real.sqrt (gHole S)) * t) L) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ballUnion 2.50 H ⊆ oldObstacleSet H ∧ oldObstacleSet H ⊆ ballUnion 2.6 H ∧
        ballUnion 2.6 H ⊆ ⋃ D ∈ holeSet H, D.carrier := by
  apply (hAttached.and (hSandwich.and (holeScale_small (by norm_num : (0 : ℝ) < 1 / 1000000)))).mono
  intro K α S ⟨hA, hF, hg, _⟩ n H hH
  have hn := hF n H hH 1 le_rfl (nominal_bound hd) _ (nominal_rescaled hH) 2.50
    (by norm_num) le_rfl
  have hb := hF n H hH _ (holeList_bounds hd).1 (holeList_bounds hd).2 _
    (holeList_rescaled hH) 2.50 (by norm_num) le_rfl
  dsimp only at hn
  rw [nominal_union, nominal_union] at hn
  have hcap : (1 + 10 * Real.sqrt (gHole S)) * 2.50 ≤ 2.6 := by
    linarith only [sqrt_g_small hg]
  refine ⟨hn.1, hn.2.trans (ballUnion_mono_factor hH hcap), ?_⟩
  have ha := hA n H hH _ (holeList_bounds hd).1 (holeList_bounds hd).2 _
    (holeList_rescaled hH) 2.50 (by norm_num) le_rfl
  exact (ballUnion_in_bigObstacle hH hb.1).trans (rootedComponents_cover ha.2.2.1.2.2)

/-- Conditional on `fixed_obstacle_attached` and `fixed_sandwich` (unproved):
**`d.bigobstacle`, components of the old obstacle** (Section 7). -/
theorem old_component_in_hole_of_fixed_obstacle_attached_and_fixed_sandwich (hd : 3 ≤ d)
    (hAttached : ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅))
    (hSandwich : ForFixedLists d fun _ _ S _ _ _ L t =>
      listUnion t L ⊆ fixedObstacle t L ∧
        fixedObstacle t L ⊆ listUnion ((1 + 10 * Real.sqrt (gHole S)) * t) L) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ E ∈ oldComponents H,
      (∃! D : Hole d, D ∈ holeSet H ∧ E.carrier ⊆ D.carrier) ∧
      (∃ β ∈ H, E.rootCenter = β.center ∧ E.rootRadius = 2.50 * β.radius) ∧
      ∀ D ∈ holeSet H, E.carrier ⊆ D.carrier →
        closedEBall E.rootCenter (1.7 * E.rootRadius) ⊆ D.carrier ∧
          D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
  have hRoots := hole_roots_of_fixed_obstacle_attached hd hAttached
  have hNest := obstacle_nesting_of_fixed_obstacle_attached_and_fixed_sandwich hd hAttached hSandwich
  apply (hAttached.and (hSandwich.and (hRoots.and hNest))).mono
  intro K α S ⟨hA, hF, hR, hN⟩ n H hH E hE
  have hb := hA n H hH _ (holeList_bounds hd).1 (holeList_bounds hd).2 _
    (holeList_rescaled hH) 2.50 (by norm_num) le_rfl
  have hn := hA n H hH 1 le_rfl (nominal_bound hd) _ (nominal_rescaled hH) 2.50
    (by norm_num) le_rfl
  have hS := hF n H hH _ (holeList_bounds hd).1 (holeList_bounds hd).2 _
    (holeList_rescaled hH) 2.50 (by norm_num) le_rfl
  obtain ⟨hEc, R, hER, hC, hRad⟩ := hE
  obtain ⟨Q, hQ, hQR⟩ := hER.1
  obtain ⟨c, hc, he⟩ := (hn.2.2.2 Q hQ).1.mp (hQR ▸ hER.2.1)
  obtain ⟨β, hβ, rfl⟩ := hc
  have hcenter : E.rootCenter = β.center :=
    hC.trans (congrArg LBall.center (hQR.symm.trans he))
  have hradius : E.rootRadius = 2.50 * β.radius :=
    hRad.trans (congrArg LBall.radius (hQR.symm.trans he))
  have hp := (hH.1.1 β hβ).1
  have hpoint : β.center ∈ E.carrier := by
    apply hER.2.2
    change β.center ∈ eBall R.center R.radius
    rw [← hC, hcenter, ← hRad, hradius]
    exact eBall_center_mem (mul_pos (by norm_num) hp)
  have hsub : E.carrier ⊆ fixedObstacle 2.50 (holeList H) :=
    (component_subset hEc).trans ((hN n H hH).2.1.trans (ballUnion_in_bigObstacle hH hS.1))
  let W := fixedObstacle 2.50 (holeList H)
  have hcomp : connectedComponentIn W β.center ∈ components W :=
    ⟨β.center, hsub hpoint, rfl⟩
  have hcov := (rootedComponents_carriers hb.2.2.1.2.2).1
  have hmem : connectedComponentIn W β.center ∈ Hole.carrier '' holeSet H := by
    rw [show Hole.carrier '' holeSet H = components W from hcov]
    exact hcomp
  obtain ⟨D, hD, hEq⟩ := hmem
  have hDE : E.carrier ⊆ D.carrier :=
    hEq ▸ (component_preconnected hEc).subset_connectedComponentIn hpoint hsub
  refine ⟨⟨D, ⟨hD, hDE⟩, ?_⟩, ⟨β, hβ, hcenter, hradius⟩, ?_⟩
  · rintro D' ⟨hD', hED'⟩
    apply (rootedComponents_carriers hb.2.2.1.2.2).2 hD' hD
    exact (component_eq_at hD'.1 (hED' hpoint)).symm.trans hEq.symm
  · intro D' hD' hED'
    refine ⟨?_, (hR n H hH D' hD').2.2.2⟩
    have hbig := large_ball_in_holeList hβ
    have hs := hbig.trans hS.1
    have hbpos : 0 < 3 * (cRad d * β.radius) :=
      mul_pos (by norm_num) (mul_pos ((by norm_num : (0 : ℝ) < 5).trans_le cRad_lower) hp)
    have hbigD := preconnected_subset_component hD'.1 (eBall_preconnected _ _) hs
      (eBall_center_mem hbpos) (hED' hpoint)
    intro x hx
    apply hbigD
    change PDE.vecEuclideanNorm (x - β.center) < _
    change PDE.vecEuclideanNorm (x - E.rootCenter) ≤ _ at hx
    rw [hcenter, hradius] at hx
    have hcoef := mul_le_mul_of_nonneg_right (cRad_lower (d := d)) hp.le
    linarith only [hx, hp, hcoef]

/-- Conditional on `enlargement_inclusions` (unproved):
**`d.bigobstacle`, the removed set** (Section 7): `𝒰_n ⊆ B_{1.51}[ℋ] ⊆ ⋃𝒟(ℋ)`. -/
theorem removed_subset_holes_of_fixed_obstacle_attached_fixed_sandwich_enlargement_inclusions (hd : 3 ≤ d)
    (hAttached : ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅))
    (hSandwich : ForFixedLists d fun _ _ S _ _ _ L t =>
      listUnion t L ⊆ fixedObstacle t L ∧
        fixedObstacle t L ⊆ listUnion ((1 + 10 * Real.sqrt (gHole S)) * t) L)
    (hInclusions : ForEnlargement d fun _ _ _ n H =>
      wSet n H 4 ⊆ ballUnion 1.51 (upTo H n) ∧
        ballUnion 1.10 (upTo H (n + 1) \ upTo H n) ⊆ wSet n H 6 ∧
        ballUnion 1.50 (upTo H (n + 1)) ⊆ wSet n H 7 ∧
        wSet n H 7 ⊆ ballUnion 1.51 (upTo H (n + 1))) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ballsUnion (removedBalls H n) ⊆ ballUnion 1.51 H ∧
        ballUnion 1.51 H ⊆ ⋃ D ∈ holeSet H, D.carrier := by
  have hNest := obstacle_nesting_of_fixed_obstacle_attached_and_fixed_sandwich hd hAttached hSandwich
  apply (hInclusions.and hNest).mono
  intro K α S ⟨hI, hN⟩ n H hH
  refine ⟨?_, (ballUnion_mono_factor hH (by norm_num : (1.51 : ℝ) ≤ 2.6)).trans
    (hN n H hH).2.2⟩
  cases n with
  | zero =>
    intro x hx
    obtain ⟨B, hB, _⟩ := mem_ballsUnion_iff.mp hx
    exact hB.elim
  | succ n =>
    exact (hI n H hH).2.2.2.trans (by
      intro x hx
      obtain ⟨β, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ.1, hx⟩⟩)

end IsotropicDrift.Construction

end
