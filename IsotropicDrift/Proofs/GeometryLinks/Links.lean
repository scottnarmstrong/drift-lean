/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Links between the integrated geometry objects

The fixed obstacle construction gives the almost-everywhere exterior identity
and the characterization of the root generation used by repair.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem centeredList_rescaled {H : Set (Label d)} {A : ℝ}
    (rad : Label d → ℝ) (hpos : ∀ β ∈ H, 0 < β.radius)
    (hlower : ∀ β ∈ H, β.radius ≤ rad β)
    (hupper : ∀ β ∈ H, rad β ≤ A * β.radius) :
    IsRescaledList H A ((fun β : Label d => (⟨β, β.center, rad β⟩ : LBall d)) '' H) := by
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨β, hβ, rfl⟩
    refine ⟨hβ, hlower β hβ, hupper β hβ, ?_⟩
    change PDE.vecEuclideanNorm (β.center - β.center) ≤ A * β.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact (hpos β hβ).le.trans ((hlower β hβ).trans (hupper β hβ))

private theorem ae_compl_closure_ballsUnion {Bs : Set (LBall d)}
    (hloc : LocallyFinite fun B : Bs => B.val.ball)
    (hpos : ∀ B ∈ Bs, 0 < B.radius) :
    (closure (ballsUnion Bs))ᶜ =ᵐ[volume] (ballsUnion Bs)ᶜ := by
  have hne (B : Bs) : B.val.ball.Nonempty := by
    refine ⟨B.val.center, ?_⟩
    change PDE.vecEuclideanNorm (B.val.center - B.val.center) < B.val.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hpos B.val B.property
  let : Encodable Bs := hloc.encodable hne
  have hball (B : Bs) : ∀ᵐ x ∂volume, x ∉ frontier B.val.ball := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    change volume (frontier (eBall B.val.center B.val.radius)) = 0
    rw [Foundations.HarnackCore.eBall_eq_euclideanBall _ (hpos B.val B.property)]
    exact (PDE.convex_euclideanBall _ _).addHaar_frontier volume
  have hu : ballsUnion Bs = ⋃ B : Bs, B.val.ball :=
    (iUnion_subtype (· ∈ Bs) (fun B => B.val.ball)).symm
  filter_upwards [ae_all_iff.mpr hball] with x hx
  apply propext
  change (x ∉ closure (ballsUnion Bs)) ↔ x ∉ ballsUnion Bs
  refine ⟨fun hc hm => hc (subset_closure hm), ?_⟩
  intro hm hc
  rw [hu, hloc.closure_iUnion] at hc
  obtain ⟨B, hB⟩ := mem_iUnion.mp hc
  apply hx B
  change x ∈ frontier (eBall B.val.center B.val.radius)
  rw [(isOpen_eBall B.val.center B.val.radius).frontier_eq]
  exact ⟨hB, fun hb => hm (mem_ballsUnion.mpr ⟨B.val, B.property, hb⟩)⟩

/-- `V_ext` and the complement of the open balls of the old obstacle agree almost everywhere:
the boundary of the old obstacle is null (Section 7(e)), so in a.e. norms the two readings of
`V_ext` give the same quantities. -/
theorem Vext_ae_eq_compl_oldObstacle (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → (closure (oldObstacleSet H))ᶜ =ᵐ[volume] (oldObstacleSet H)ᶜ := by
  apply (fixed_obstacle_attached hd).mono
  intro K α S hF n H hH
  have hL : IsRescaledList H 1 (nominalList H) :=
    centeredList_rescaled Label.radius (fun β hβ => (hH.1.1 β hβ).1)
      (fun _ _ => le_rfl) (fun β _ => (one_mul β.radius).ge)
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have ht : (1.05 : ℝ) ≤ 2.50 := by norm_num
  have hF' := hF n H hH 1 le_rfl hA _ hL 2.50 ht le_rfl
  have hinj := hF'.2.2.1.1.1
  exact ae_compl_closure_ballsUnion
    (locallyFinite_retained_of_injOn hd hH hL hA ht le_rfl Subset.rfl hinj)
    (fun _ hB => retained_member_pos hd hH hL ht le_rfl hB)

/-- `𝒲_i` (`wSet`) is the union of the balls of `dilatedBalls` (the form read by Sections 8,
11, 13; Section 7). -/
theorem dilatedSet_eq_wSet (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    dilatedSet p n H i = wSet n H i := by
  simp only [dilatedSet, ballsSet, dilatedBalls, wSet, ballsUnion, biUnion_image, LBall.toLabel,
    LBall.ball]

/-- The root generation `k_D` of a hole `D` of `𝒟(ℋ)` (Section 7): `holeRootGen` is a root generation of
`D`, and the only one. -/
theorem holeGen_spec (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      HasRootGeneration (obstacleBalls 2.50 (holeList H)) D (holeRootGen H D) ∧
        ∀ k, HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k → k = holeRootGen H D := by
  apply (fixed_obstacle_attached hd).mono
  intro K α S hF n H hH D hD
  have hrad : (5 : ℝ) ≤ cRad d := by
    unfold cRad
    have hpow : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [hpow]
  have hAttach : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hlow : (1 : ℝ) ≤ 1.2 * cRad d := by linarith only [hrad]
  have hupp : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hrad, hAttach]
  have hL : IsRescaledList H (1.2 * cRad d) (holeList H) := by
    apply centeredList_rescaled (fun β => 1.2 * (cRad d * β.radius))
      (fun β hβ => (hH.1.1 β hβ).1)
    · intro β hβ
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hH.1.1 β hβ).1.le hlow
    · intro β _
      rw [← mul_assoc]
  have hF' := hF n H hH _ hlow hupp _ hL 2.50 (by norm_num) le_rfl
  obtain ⟨R, hR, hu⟩ := (hF'.2.2.1.2.2.1 D.carrier hD.1).1
  obtain ⟨T, hT, hc, hr⟩ := hD.2
  have heq (k : ℕ) (hk : HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k) :
      k = R.label.generation := by
    obtain ⟨B, hB, _, _, hk'⟩ := hk
    exact hk'.symm.trans (congrArg (fun C : LBall d => C.label.generation) (hu B hB))
  have hgen : HasRootGeneration (obstacleBalls 2.50 (holeList H)) D R.label.generation :=
    ⟨R, hR, (hu T hT) ▸ hc, (hu T hT) ▸ hr, rfl⟩
  have hsingleton :
      {k | HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k} = {R.label.generation} := by
    ext k
    exact ⟨heq k, fun hk => (mem_singleton_iff.mp hk).symm ▸ hgen⟩
  have hchoice : holeRootGen H D = R.label.generation := by
    rw [holeRootGen, hsingleton, csInf_singleton]
  rw [hchoice]
  exact ⟨hgen, heq⟩

/-- Truncating the next hierarchy to generation `n` recovers the old hierarchy
(Section 7, Section 13). -/
theorem RepairCtx.upTo_nextLabels (c : RepairCtx d) (n : ℕ) (h : IsHierarchy n (c.st n).labels) :
    upTo (c.nextLabels n) n = (c.st n).labels := by
  ext β
  constructor
  · rintro ⟨hβ | hβ, hgen⟩
    · exact hβ
    · obtain ⟨γ, _, α, _, rfl⟩ := hβ
      exact (Nat.not_succ_le_self n hgen).elim
  · intro hβ
    exact ⟨Or.inl hβ, (h.1 β hβ).2.2⟩

end IsotropicDrift.Construction

end
