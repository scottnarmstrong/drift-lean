/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The admissible pair in the patch gradient estimate

The fixed pair of Section 11 contains the removed set on its
inner side and lies inside the old obstacle on its outer side.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem patch_nominal_rescaled {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) :
    IsRescaledList H 1 (nominalList H) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨β, hβ, rfl⟩
    refine ⟨hβ, le_rfl, (one_mul _).ge, ?_⟩
    change vecEuclideanNorm (β.center - β.center) ≤ 1 * β.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, one_mul]
    exact (hH.1.1 β hβ).1.le

private theorem patch_nominal_union (t : ℝ) (H : Set (Label d)) :
    listUnion t (nominalList H) = ballUnion t H := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨β, hβ, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂_of_mem hβ hx
  · intro hx
    obtain ⟨β, hβ, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂_of_mem (show (⟨β, β.center, β.radius⟩ : LBall d) ∈ nominalList H from
      ⟨β, hβ, rfl⟩) hx

private theorem patch_fixed_union (t : ℝ) (L : Set (LBall d)) :
    ballsSet (retainedLabels t L) = fixedObstacle t L := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp hx
    exact mem_iUnion₂_of_mem (show B.toLabel ∈ retainedLabels t L from ⟨B, hB, rfl⟩) hx

private theorem patch_dilated_union (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) (i : Fin 8) :
    ballsSet (dilatedBalls p n H i) = wSet n H i := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp hx
    exact mem_iUnion₂_of_mem (show B.toLabel ∈ dilatedBalls p n H i from ⟨B, hB, rfl⟩) hx

/-- The fixed pair of Section 11 is admissible for t.gradient(i)
and has the inclusions used to read its bounds on `Vext`. -/
theorem patch_gradient_admissible_pair (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        let Us := dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩
        let Bs₁ := retainedLabels 1.60 (nominalList H)
        let Bs₂ := retainedLabels 2.05 (nominalList H)
        IsAdmissiblePairBalls p n Bs₁ Bs₂ ∧ ballsSet Us ⊆ obstacleSet Bs₁ ∧
          Vext p H ⊆ (obstacleSet Bs₂)ᶜ := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (fixed_sandwich hd)
    (ForHierarchyScales.and (fixed_buffer hd)
      (ForHierarchyScales.and (enlargement_inclusions hd) (enlargement_chain hd))))
  intro K α S ⟨hSand, hBuffer, hIncl, hChain⟩ E η Lam n H hH tr htr p Us Bs₁ Bs₂
  let L := nominalList H
  have hL : IsRescaledList H 1 L := patch_nominal_rescaled hH
  have hA : 1 ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have hH' : IsAdmissibleHierarchy S (n + 1) H :=
    ⟨⟨fun β hβ => ⟨(hH.1.1 β hβ).1, (hH.1.1 β hβ).2.1, (hH.1.1 β hβ).2.2.trans (Nat.le_succ _)⟩,
      hH.1.2⟩, hH.2⟩
  refine ⟨⟨H, hH, 1, 1.60, 2.05, L, hA, le_rfl, hL, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, rfl⟩, ?_, ?_⟩
  · have hs : ballsSet Us ⊆ ballUnion 1.51 (upTo H n) := by
      have hStep := (hChain n H hH').2.1
      have hfour := (hIncl n H hH').1
      dsimp only [Us]
      rw [patch_dilated_union]
      rcases htr with rfl | rfl
      · exact (hStep 0).trans ((hStep 1).trans ((hStep 2).trans ((hStep 3).trans hfour)))
      · exact (hStep 2).trans ((hStep 3).trans hfour)
    have hnom : ballUnion 1.51 (upTo H n) ⊆ listUnion 1.60 L := by
      rw [show listUnion 1.60 L = ballUnion 1.60 H from patch_nominal_union _ _]
      intro x hx
      obtain ⟨β, hβ, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂_of_mem hβ.1
        (eBall_mono_radius β.center
          (mul_le_mul_of_nonneg_right (by norm_num) (hH.1.1 β hβ.1).1.le) hx)
    have hK := (hSand n H hH 1 le_rfl hA L hL 1.60 (by norm_num) (by norm_num)).1
    change ballsSet Us ⊆ closure (ballsSet (retainedLabels 1.60 L))
    rw [patch_fixed_union]
    exact hs.trans (hnom.trans (hK.trans subset_closure))
  · change (closure (fixedObstacle 2.50 L))ᶜ ⊆
      (closure (ballsSet (retainedLabels 2.05 L)))ᶜ
    rw [patch_fixed_union]
    apply compl_subset_compl.mpr
    apply closure_mono
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_ballsUnion_iff.mp hx
    have hR := retained_member_pos hd hH hL (by norm_num : (1.05 : ℝ) ≤ 2.05)
      (by norm_num : (2.05 : ℝ) ≤ 2.50) hB
    exact hBuffer n H hH 1 le_rfl hA L hL 2.05 (by norm_num) (by norm_num)
      2.50 (by norm_num) le_rfl (by norm_num) B hB
      (eBall_mono_radius B.center (le_mul_of_one_le_left hR.le (by norm_num)) hxB)

end IsotropicDrift.Foundations.PatchCore
