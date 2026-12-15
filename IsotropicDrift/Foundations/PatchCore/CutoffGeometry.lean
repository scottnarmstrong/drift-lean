/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Constancy and separation of the hole cutoffs

Geometric consequences of the cutoff formula in Section 11.
-/

public section

open Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

private theorem holeCutoff_zero_of_nonlower_ne (p : ConstructionParams d) {H : Set (Label d)}
    {D D' : Hole d} (hR : 0 < D.rootRadius)
    (hsupp : tsupport (holeCutoff p H D) ⊆ eBall D.rootCenter (1.39 * D.rootRadius))
    (hne : D' ≠ D) (hgen : holeGen p H D ≤ holeGen p H D')
    (hnear : D' ≠ D → (D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius)).Nonempty →
      holeGen p H D' < holeGen p H D) :
    EqOn (holeCutoff p H D) (fun _ => 0) D'.carrier := by
  intro x hx
  by_contra hn
  have hmem := hsupp (subset_closure (show x ∈ Function.support (holeCutoff p H D) from hn))
  have hmem' := eBall_mono_radius D.rootCenter
    (mul_le_mul_of_nonneg_right (by norm_num : (1.39 : ℝ) ≤ 2.2) hR.le) hmem
  exact (not_lt_of_ge hgen) (hnear hne ⟨x, hx, hmem'⟩)

/-- The cutoff equals one on its own hole, is constant on every other hole,
and vanishes there when the other root generation is at least its own (Section 11). -/
theorem holeCutoff_eqOn_holes (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ)
        (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        EqOn (holeCutoff p H D) (fun _ => 1) D.carrier ∧
        ∀ D' ∈ holeSet H, D' ≠ D →
          EqOn (holeCutoff p H D) (fun _ => holeCutoff p H D D'.rootCenter) D'.carrier ∧
          (holeGen p H D ≤ holeGen p H D' →
            EqOn (holeCutoff p H D) (fun _ => 0) D'.carrier) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
      (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)))
  intro K α S ⟨hroots, hsupp, hnear⟩ E η Lam n H hH D hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  obtain ⟨⟨β, hβ, _, hR, _⟩, _, _, hDouter⟩ := hroots n H hH D hD
  have hRpos : 0 < D.rootRadius := by
    rw [hR]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  refine ⟨?_, ?_⟩
  · intro x hx
    apply holeCutoff_eq_one_of_mem_eBall hRpos
    exact eBall_mono_radius D.rootCenter
      (mul_le_mul_of_nonneg_right (by norm_num : (1.01 : ℝ) ≤ 1.21) hRpos.le) (hDouter hx)
  · intro D' hD' hne
    obtain ⟨⟨β', hβ', _, hR', _⟩, _, hD'inner, hD'outer⟩ := hroots n H hH D' hD'
    have hR'pos : 0 < D'.rootRadius := by
      rw [hR']
      exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β' hβ').1)
    have hzero (hgen : holeGen p H D ≤ holeGen p H D') :=
      holeCutoff_zero_of_nonlower_ne p hRpos (hsupp E η Lam n H hH D hD) hne hgen
        (fun _ hmeet => (hnear n H hH D hD D' hD' hne hmeet).1)
    refine ⟨?_, hzero⟩
    intro x hx
    rcases lt_or_ge (holeGen p H D') (holeGen p H D) with hgen | hgen
    · apply holeCutoff_eq_of_mem_lower_closedEBall hD' hgen
      · change vecEuclideanNorm (x - D'.rootCenter) ≤ 1.65 * D'.rootRadius
        exact (show vecEuclideanNorm (x - D'.rootCenter) < 1.01 * D'.rootRadius from
          hD'outer hx).le.trans (mul_le_mul_of_nonneg_right (by norm_num) hR'pos.le)
      · change vecEuclideanNorm (D'.rootCenter - D'.rootCenter) ≤ _
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        positivity
    · exact (hzero hgen hx).trans (hzero hgen (hD'inner (eBall_center_mem hR'pos))).symm

/-- The cutoff of a higher-generation hole is constant on the support of
a lower-generation cutoff, as used to form the weights in Section 11. -/
theorem holeCutoff_eqOn_tsupport_lower (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ)
        (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D' ∈ holeSet H, let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        ∀ D : Hole d, holeGen p H D' < holeGen p H D →
          EqOn (holeCutoff p H D) (fun _ => holeCutoff p H D D'.rootCenter)
            (tsupport (holeCutoff p H D')) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (holeCutoff_tsupport_subset hd))
  intro K α S ⟨hroots, hsupp⟩ E η Lam n H hH D' hD' p D hgen x hx
  obtain ⟨⟨β, hβ, _, hR', _⟩, _, _, _⟩ := hroots n H hH D' hD'
  have hR'pos : 0 < D'.rootRadius := by
    rw [hR']
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  apply holeCutoff_eq_of_mem_lower_closedEBall hD' hgen
  · change vecEuclideanNorm (x - D'.rootCenter) ≤ 1.65 * D'.rootRadius
    exact (show vecEuclideanNorm (x - D'.rootCenter) < 1.39 * D'.rootRadius from
      hsupp E η Lam n H hH D' hD' hx).le.trans (mul_le_mul_of_nonneg_right (by norm_num) hR'pos.le)
  · change vecEuclideanNorm (D'.rootCenter - D'.rootCenter) ≤ _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity

end IsotropicDrift.Foundations.PatchCore
