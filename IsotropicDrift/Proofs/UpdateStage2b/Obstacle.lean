/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# The old obstacle `𝒦_n` inside the holes and the plateaux (Section 11)

Almost every point of `closure 𝒦_n` lies in `⋃ 𝒟_n` and in `H(3.20)`; `⋃ 𝒟_n ⊆ H(3.20)`; and
`⋃_β B_{1.60 r̃_β}(x_β) ⊆ 𝒦_n`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

private theorem s2b_one_le_cRad (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have h : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [h]

/-- The containments of the old obstacle (Section 7). -/
theorem s2b_obstacle_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (∀ᵐ x ∂volume, x ∈ closure (oldObstacle p st.labels) →
        x ∈ holeUnion p st ∧ x ∈ fillBalls st.labels 3.20) ∧
      ballUnion 1.60 st.labels ⊆ closure (oldObstacle p st.labels) ∧
      holeUnion p st ⊆ fillBalls st.labels 3.20 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (oldObstacle_closure_ae_subset hd)
    (ForHierarchyScales.and (obstacle_nesting hd) (hole_roots hd)))
  intro K α T ⟨hae, hnest, hroots⟩ E η Λ n st hH p
  obtain ⟨h1, h2, h3⟩ := hnest n st.labels hH
  have hholes : holeUnion p st = ⋃ D ∈ holeSet st.labels, D.carrier := rfl
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · filter_upwards [hae n st hH p] with x hx hxZ
    have hxK : x ∈ oldObstacleSet st.labels := hx hxZ
    have h26 := h2 hxK
    refine ⟨hholes ▸ h3 h26, ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp h26
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hr := (hH.1.1 β hβ).1
    have h := mul_le_mul_of_nonneg_right (s2b_one_le_cRad d) hr.le
    have hx' : vecEuclideanNorm (x - β.center) < 2.6 * β.radius := hxβ
    change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
    linarith only [hx', h, hr]
  · refine subset_closure (h1 ?_)
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have hr := (hH.1.1 β hβ).1
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hx' : vecEuclideanNorm (x - β.center) < 1.60 * β.radius := hxβ
    change vecEuclideanNorm (x - β.center) < 2.50 * β.radius
    linarith only [hx', hr]
  · intro x hx
    rw [hholes] at hx
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx
    obtain ⟨⟨β, hβ, hc, hr, -⟩, -, -, hsub⟩ := hroots n st.labels hH D hD
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hx' : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hsub hxD
    have hpos := Foundations.ConstitutiveCore.expanded_radius_pos (p := p) hH hβ
    rw [hc, hr] at hx'
    change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
    linarith only [hx', hpos]

/-- `⋃ 𝒟_n` is open. -/
theorem s2b_isOpen_holeUnion (p : ConstructionParams d) (st : State d) :
    IsOpen (holeUnion p st) := by
  refine isOpen_biUnion fun D hD => ?_
  obtain ⟨x, _, hx⟩ := hD.1
  rw [← hx]
  exact (isOpen_ballsUnion _).connectedComponentIn

/-- Everywhere: `closure 𝒦_n ⊆ H(3.20)` and `𝒦_n ⊆ ⋃ 𝒟_n`. -/
theorem s2b_obstacle_subsets (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      closure (oldObstacle p st.labels) ⊆ fillBalls st.labels 3.20 ∧
        oldObstacle p st.labels ⊆ holeUnion p st := by
  apply ForHierarchyScales.mono (obstacle_nesting hd)
  intro K α T hnest E η Λ n st hH p
  obtain ⟨-, h2, h3⟩ := hnest n st.labels hH
  refine ⟨fun x hx => ?_, fun x hx => h3 (h2 hx)⟩
  have hfin := Foundations.ConstitutiveCore.finite_labels_meeting_ten (p := p) hH
    (Metric.isBounded_ball (x := x) (r := 1))
  set J := {β ∈ st.labels |
    (eBall β.center (10 * (cRad d * β.radius)) ∩ Metric.ball x 1).Nonempty} with hJ
  have hcl : x ∈ closure (⋃ β ∈ J, eBall β.center (2.6 * β.radius)) := by
    refine mem_closure_iff.mpr fun W hW hxW => ?_
    obtain ⟨y, ⟨hyW, hy1⟩, hy2⟩ := mem_closure_iff.mp hx (W ∩ Metric.ball x 1)
      (hW.inter Metric.isOpen_ball) ⟨hxW, Metric.mem_ball_self one_pos⟩
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp (h2 hy2)
    have hr := (hH.1.1 β hβ).1
    have hc := mul_le_mul_of_nonneg_right (s2b_one_le_cRad d) hr.le
    have hy10 : y ∈ eBall β.center (10 * (cRad d * β.radius)) := by
      have hy' : vecEuclideanNorm (y - β.center) < 2.6 * β.radius := hyβ
      change vecEuclideanNorm (y - β.center) < 10 * (cRad d * β.radius)
      linarith only [hy', hc, hr]
    exact ⟨y, hyW, mem_iUnion₂.mpr ⟨β, ⟨hβ, y, hy10, hy1⟩, hyβ⟩⟩
  rw [hfin.closure_biUnion] at hcl
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hcl
  have hr := (hH.1.1 β hβ.1).1
  have hc := mul_le_mul_of_nonneg_right (s2b_one_le_cRad d) hr.le
  have hle : vecEuclideanNorm (x - β.center) ≤ 2.6 * β.radius :=
    closure_minimal (t := {y | vecEuclideanNorm (y - β.center) ≤ 2.6 * β.radius})
      (fun y hy => le_of_lt (show vecEuclideanNorm (y - β.center) < 2.6 * β.radius from hy))
      (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const) hxβ
  refine mem_iUnion₂.mpr ⟨β, hβ.1, ?_⟩
  change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
  linarith only [hle, hc, hr]

end IsotropicDrift.UpdateStage2b

end
