/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Attachment
import IsotropicDrift.Proofs.Enlargement.Trials

/-! # Pointwise enlargement geometry for the gradient estimate -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The enlargement rescaling and buffer at a common base-scale threshold
(Section 7, Section 8). -/
theorem gradient_enlargement_geometry (hd : 3 ≤ d)
    (hSep : 100000002 * (2 * cRad d * cAttach d) ≤ K.rSep) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
        (∀ i : Fin 8, IsRescaledList H (1.51 * cAttach d) (wBalls n H i)) ∧
        ∀ i j : Fin 8, i.val + 1 = j.val →
          ballsUnion (wBalls n H i) ⊆ ballsUnion (wBalls n H j) ∧
          ∀ B ∈ wBalls n H i,
            eBall B.center ((1 + muStage d n / 4) * B.radius) ⊆ ballsUnion (wBalls n H j) := by
  obtain ⟨N, hN⟩ := enlargement_attachment_threshold hd hSep hα
  refine ⟨N, ?_⟩
  intro S hS n H hH
  obtain ⟨hPhase, hAttach, _⟩ := hN S hS n H hH
  have hRes (i : Fin 8) : IsRescaledList H (1.51 * cAttach d) (wBalls n H i) := by
    refine ⟨(hAttach i).1.1.1, ?_⟩
    intro B hB
    have h := ((hAttach i).2 B hB).1
    have hpos := (hH.1.1 _ h.label_mem).1
    exact ⟨h.label_mem, (le_mul_of_one_le_left hpos.le (by norm_num)).trans h.radius_lower,
      h.radius_upper, h.center_bound.le.trans h.radius_upper⟩
  refine ⟨hRes, ?_⟩
  intro i j hij
  let k : Fin 7 := ⟨i.val, by have := j.isLt; omega⟩
  have hki : k.castSucc = i := Fin.ext rfl
  have hkj : k.succ = j := Fin.ext hij
  have hBuf (B : LBall d) (hB : B ∈ wBalls n H i) :
      eBall B.center ((1 + muStage d n / 4) * B.radius) ⊆ ballsUnion (wBalls n H j) := by
    have h := (hPhase n k).buffer
    rw [hki, hkj] at h
    exact (h B hB).trans (iUnion₂_mono' fun C hC => ⟨C, hC.1, subset_rfl⟩)
  refine ⟨?_, hBuf⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
  apply hBuf B hB
  have hBdata := (hRes i).2 B hB
  have hBpos := ((hH.1.1 _ hBdata.1).1).trans_le hBdata.2.1
  have hδ := mul_nonneg (div_nonneg (muStage_nonneg d n) (by norm_num : (0 : ℝ) ≤ 4)) hBpos.le
  change vecEuclideanNorm (x - B.center) < B.radius at hxB
  change vecEuclideanNorm (x - B.center) < (1 + muStage d n / 4) * B.radius
  rw [add_mul, one_mul]
  exact hxB.trans_le (le_add_of_nonneg_right hδ)

end IsotropicDrift.Construction
