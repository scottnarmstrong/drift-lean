/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Support of the hole cutoffs

The support estimate of Section 11 uses the paid-length inequality
for a family of balls whose radii satisfy the lower-generation bound globally.
-/

public section

open Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem paidLength_antitone {F G : Set (Vec d × ℝ)} (hFG : F ⊆ G)
    (P : List (Vec d)) : paidLength G P ≤ paidLength F P := by
  classical
  induction P with
  | nil => rfl
  | cons a P ih =>
    cases P with
    | nil => rfl
    | cons b P =>
      rw [paidLength_cons_cons, paidLength_cons_cons]
      refine add_le_add ?_ ih
      split_ifs with hG hF hF
      · rfl
      · exact vecEuclideanNorm_nonneg _
      · obtain ⟨B, hB, ha, hb⟩ := hF
        exact False.elim (hG ⟨B, hFG hB, ha, hb⟩)
      · rfl

private theorem exists_hole_root_at_generation {H : Set (Label d)} {D : Hole d}
    (hD : D ∈ holeSet H) :
    HasRootGeneration (obstacleBalls 2.50 (holeList H)) D (holeRootGen H D) := by
  obtain ⟨B, hB, hc, hr⟩ := hD.2
  change sInf {k | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k} ∈
    {k | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k}
  exact Nat.sInf_mem ⟨B.label.generation, B, hB, hc, hr, rfl⟩

private theorem holeList_isRescaledList {K : DimensionalConstants d} {α : ℝ}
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

private theorem holeCutoff_zero_of_quotient_dist {p : ConstructionParams d}
    {H : Set (Label d)} {D : Hole d} (hR : 0 < D.rootRadius) {x : Vec d}
    (hx : 1.37 * D.rootRadius ≤ quotientDistBalls
      {q | ∃ E ∈ holes p H, holeGen p H E < holeGen p H D ∧
        q = (E.rootCenter, 1.65 * E.rootRadius)} x D.rootCenter) :
    holeCutoff p H D x = 0 := by
  unfold holeCutoff Construction.ramp
  have ht := (le_div_iff₀ hR).mpr hx
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by norm_num)))

/-- The topological support of the cutoff from Section 11 is inside
the ball of radius `1.39 R` in Section 11. -/
theorem holeCutoff_tsupport_subset (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ)
        (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H,
        tsupport (holeCutoff ⟨K, E, α, S, η, Lam⟩ H D) ⊆
          eBall D.rootCenter (1.39 * D.rootRadius) := by
  have hscales : ForHierarchyScales d fun K α S =>
      gHole S ≤ 1 / 1000000 ∧ 100 ≤ K.tau α * S.mBase :=
    forHierarchyScales_fixed_geometry fun _ _ _ _ hm hg hsmall => ⟨small_gHole hg hsmall, hm⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (quotientDist_paid_lower_bound hd) hscales))
  intro K α S ⟨hroots, hpaid, hg, hm⟩ E η Lam n H hH D hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hcRad : 5 ≤ cRad d := by
    unfold cRad
    have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hattach : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hlist := holeList_isRescaledList hH
  have hbound : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hcRad, hattach]
  obtain ⟨B, hB, _, hBR, hBg⟩ := exists_hole_root_at_generation hD
  have hR : 0 < D.rootRadius := hBR ▸
    retained_member_pos hd hH hlist (by norm_num) le_rfl hB.1
  let A : ℝ := 1.65 * (3 * cRad d)
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hcRad]
  have hAu : A ≤ 2 * cRad d * cAttach d := by
    have hC : 1.65 * 3 ≤ 2 * cAttach d := by linarith only [hcRad, hattach]
    dsimp [A]
    calc
      _ = (1.65 * 3) * cRad d := by ring
      _ ≤ (2 * cAttach d) * cRad d :=
        mul_le_mul_of_nonneg_right hC (cRad_pos d).le
      _ = _ := by ring
  let L : Set (LBall d) := (fun β : Label d => (⟨β, β.center, A * β.radius⟩ : LBall d)) ''
    {β ∈ H | A * β.radius ≤ 1.65 * (gHole S * D.rootRadius)}
  have hL : IsRescaledList H A L := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
      cases he
      rfl
    · rintro _ ⟨β, hβ, rfl⟩
      have hp := (hH.1.1 β hβ.1).1
      refine ⟨hβ.1, le_mul_of_one_le_left hp.le hA, le_rfl, ?_⟩
      change vecEuclideanNorm (β.center - β.center) ≤ A * β.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hA) hp.le
  let F : Set (Vec d × ℝ) :=
    {q | ∃ D' ∈ holes p H, holeGen p H D' < holeGen p H D ∧
      q = (D'.rootCenter, 1.65 * D'.rootRadius)}
  have hFL : F ⊆ ballsOfList L := by
    rintro _ ⟨D', hD', hgen, rfl⟩
    obtain ⟨B', hB', _, hB'R, hB'g⟩ := exists_hole_root_at_generation hD'
    change holeRootGen H D' < holeRootGen H D at hgen
    have hgap := retained_radius_gap hd hH hlist hbound (by norm_num) le_rfl hm
      hB'.1 hB.1 (hB'g.trans_lt (hgen.trans_eq hBg.symm))
    rw [← hB'R, ← hBR] at hgap
    obtain ⟨⟨β, hβ, hc, hr, _⟩, _⟩ := hroots n H hH D' hD'
    have hAr : A * β.radius = 1.65 * D'.rootRadius := by rw [hr]; dsimp [A]; ring
    refine ⟨⟨β, β.center, A * β.radius⟩, ?_, ?_⟩
    · exact ⟨β, ⟨hβ, hAr ▸ mul_le_mul_of_nonneg_left hgap (by norm_num)⟩, rfl⟩
    · exact Prod.ext hc.symm hAr
  have hmeet : meetingRadius (ballsOfList L) univ ≤
      ENNReal.ofReal (1.65 * (gHole S * D.rootRadius)) := by
    refine iSup₂_le fun _ hq => iSup_le fun _ => ?_
    obtain ⟨_, ⟨β, hβ, rfl⟩, rfl⟩ := hq
    exact ENNReal.ofReal_le_ofReal hβ.2
  have hclosed : IsClosed (closedEBall D.rootCenter (1.385 * D.rootRadius)) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  refine (closure_minimal ?_ hclosed).trans ?_
  · intro x hx
    by_contra hxclose
    change ¬ (vecEuclideanNorm (x - D.rootCenter) ≤ 1.385 * D.rootRadius) at hxclose
    have hdist := lt_of_not_ge hxclose
    have hsmall : 1000 * meetingRadius (ballsOfList L) univ ≤
        ENNReal.ofReal (vecEuclideanNorm (x - D.rootCenter)) := by
      refine (mul_le_mul_of_nonneg_left hmeet (show (0 : ℝ≥0∞) ≤ 1000 from bot_le)).trans ?_
      rw [show (1000 : ℝ≥0∞) = ENNReal.ofReal 1000 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      apply ENNReal.ofReal_le_ofReal
      have hgR := mul_le_mul_of_nonneg_right hg hR.le
      linarith only [hgR, hR, hdist]
    apply hx
    apply holeCutoff_zero_of_quotient_dist hR
    change 1.37 * D.rootRadius ≤ quotientDistBalls F x D.rootCenter
    apply le_quotientDistBalls F
    intro P hP
    have hlower := (hpaid n H hH A hA hAu L hL univ isClosed_univ x D.rootCenter P hP
      ⟨fun _ _ => mem_univ _, fun _ _ => subset_univ _⟩).2 hsmall
    exact (by linarith only [hdist, hR] : 1.37 * D.rootRadius ≤
      0.99 * vecEuclideanNorm (x - D.rootCenter)).trans
        (hlower.trans (paidLength_antitone hFL P))
  · intro x hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.39 * D.rootRadius
    change vecEuclideanNorm (x - D.rootCenter) ≤ 1.385 * D.rootRadius at hx
    linarith only [hx, hR]

end IsotropicDrift.Foundations.PatchCore
