/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.PatchCore.GradientPairs
import IsotropicDrift.Foundations.PatchCore.ObstacleBoundary
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# The obstacles of the trial estimates

For the trials of Section 11: the removed set `𝒰_n` lies in the closed inner
obstacle `closure K^{(1.60)}`, which lies in the closed old obstacle `closure 𝒦_n`; the pair
`(closure K^{(1.60)}, closure K^{(2.50)})` is admissible for `t.gradient`(i); and a function
vanishing on `⋃𝒟_n` vanishes a.e. on `closure 𝒦_n`.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The geometry of the two obstacles of Section 11 at a large base scale:
`𝒰_n ⊆ closure K^{(1.60)} ⊆ closure 𝒦_n`, the pair is admissible, and a.e. point of
`closure 𝒦_n` lies in a hole. -/
theorem trialCap_obstacles (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let K₁ := obstacleSet (retainedLabels 1.60 (nominalList st.labels))
      let K₂ := obstacleSet (oldBalls p st.labels)
      IsAdmissiblePairBalls p n (retainedLabels 1.60 (nominalList st.labels))
          (oldBalls p st.labels) ∧
        removedSet p n st.labels ⊆ K₁ ∧ K₁ ⊆ K₂ ∧
        ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ K₂ → x ∈ holeUnion p st := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and
    (Foundations.PatchCore.patch_gradient_admissible_pair hd)
    (ForHierarchyScales.and (fixed_buffer hd)
    (ForHierarchyScales.and (Foundations.PatchCore.patch_fixedObstacle_ae_open hd)
    (ForHierarchyScales.and (oldObstacle_subset_root_inner_balls hd)
      (updRes_geometry hd)))))
  intro K α T ⟨hpair, hbuffer, hopen, hroots, hgeo⟩ E η Λ n st hH p K₁ K₂
  have hL : IsRescaledList st.labels 1 (nominalList st.labels) :=
    nominalList_isRescaledList hH.1
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  refine ⟨⟨st.labels, hH, 1, 1.60, 2.50, nominalList st.labels, hA, le_rfl, hL, by norm_num,
    by norm_num, le_rfl, by norm_num, rfl, rfl⟩, ?_, ?_, ?_⟩
  · have h := (hpair E η Λ n st.labels hH 0 (Or.inl rfl)).2.1
    have he : ballsSet (dilatedBalls p n st.labels 0) = removedSet p n st.labels := by
      change dilatedSet p n st.labels 0 = _
      rw [dilatedSet_eq_wSet]
      rfl
    exact he ▸ h
  · apply closure_minimal _ isClosed_closure
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    obtain ⟨B, hB, rfl⟩ := hβ
    have h := hbuffer n st.labels hH 1 le_rfl hA (nominalList st.labels) hL 1.60 (by norm_num)
      (by norm_num) 2.50 (by norm_num) le_rfl (by norm_num) B hB
    have hr : 0 < B.radius := by
      have hne : B.ball.Nonempty := ⟨x, hxβ⟩
      obtain ⟨y, hy⟩ := hne
      exact (vecEuclideanNorm_nonneg _).trans_lt (show vecEuclideanNorm (y - B.center) < _ from hy)
    have hxB : x ∈ eBall B.center (1.02 * B.radius) :=
      (show vecEuclideanNorm (x - B.center) < B.radius from hxβ).trans_le
        (le_mul_of_one_le_left hr.le (by norm_num))
    change x ∈ closure (ballsSet (oldBalls p st.labels))
    rw [show closure (ballsSet (oldBalls p st.labels)) = closure (oldObstacle p st.labels) from
      obstacleSet_oldBalls p st]
    exact subset_closure (h hxB)
  · have hfix := oldBalls_isFixedObstacleBalls p n st hH
    filter_upwards [hopen E η Λ n _ hfix] with x hx hxK
    have hxW : x ∈ oldObstacle p st.labels := by
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (hx hxK)
      obtain ⟨B, hB, rfl⟩ := hβ
      exact mem_ballsUnion_iff.mpr ⟨B, hB, hxβ⟩
    obtain ⟨i, hi, hir, hxi⟩ := hroots n st hH p x hxW
    have hG : UpdResGeom p n st := hgeo E η Λ n st hH
    obtain ⟨D, hD, hsub⟩ := (hG.root i hi).2.1
    refine mem_iUnion₂.mpr ⟨D, hD, hsub ?_⟩
    change vecEuclideanNorm (x - i.center) ≤ 1.7 * i.radius
    exact (show vecEuclideanNorm (x - i.center) < 1.15 * i.radius from hxi).le.trans
      (by linarith only [hir])

end IsotropicDrift.Construction

end
