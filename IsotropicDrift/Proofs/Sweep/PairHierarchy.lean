/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Sweep.PairFacts
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.Stages

/-!
# The balls of an increasing pair form a hierarchy

The balls of `𝒲_i`, with their generations and actual radii, form a hierarchy at stage `n + 1`
(Section 7; used at Section 8).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem toLabel_radius (C : LBall d) : C.toLabel.radius = C.radius := rfl

private theorem toLabel_center (C : LBall d) : C.toLabel.center = C.center := rfl

private theorem toLabel_generation (C : LBall d) : C.toLabel.generation = C.label.generation :=
  rfl

private theorem label_center_norm_le {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S (n + 1) H) {C : LBall d} (hb : EnlargementBallBounds H C) :
    ‖C.label.center‖ ≤ ‖C.center‖ + 1.51 * cAttach d * S.r (n + 1) := by
  have h1 : ‖C.label.center‖ ≤ ‖C.center‖ + ‖C.center - C.label.center‖ := by
    have := norm_sub_le C.center (C.center - C.label.center)
    rwa [sub_sub_cancel] at this
  have h2 : ‖C.center - C.label.center‖ ≤ 1.51 * cAttach d * S.r (n + 1) :=
    calc ‖C.center - C.label.center‖
        ≤ PDE.vecEuclideanNorm (C.center - C.label.center) := PDE.norm_le_vecEuclideanNorm _
      _ ≤ C.radius := hb.center_bound.le
      _ ≤ 1.51 * cAttach d * C.label.radius := hb.radius_upper
      _ ≤ 1.51 * cAttach d * S.r (n + 1) :=
        mul_le_mul_of_nonneg_left (enlargement_label_radius_le hH hb.label_mem)
          (mul_nonneg (by norm_num) (zero_le_one.trans (enlargement_cAttach_one_le d)))
  linarith only [h1, h2]

/-- The balls of `𝒲_i` with their generations form a hierarchy at stage `n + 1`. -/
theorem sweepPair_isHierarchy {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S (n + 1) H) (hF : SweepPairFacts S n H) (i : Fin 8) :
    IsHierarchy (n + 1) (LBall.toLabel '' wBalls n H i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    have hb := hF.bounds i C hC
    have hlab := hH.1.1 C.label hb.label_mem
    refine ⟨?_, hlab.2.1, ?_⟩
    · rw [toLabel_radius]
      exact lt_of_lt_of_le (mul_pos (by norm_num) hlab.1) hb.radius_lower
    · rw [toLabel_generation]
      refine (enlargement_generation_le n H i C hC).trans ?_
      split_ifs <;> omega
  · intro T hT
    obtain ⟨R, hR⟩ := hT.subset_closedBall (0 : PDE.Vec d)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1.51 * cAttach d * S.r (n + 1) := ⟨_, rfl⟩
    have hG : {β ∈ H | β.center ∈ Metric.closedBall (0 : PDE.Vec d) (R + ρ)}.Finite :=
      hH.1.2 _ Metric.isBounded_closedBall
    have hWf : {C ∈ wBalls n H i | C.center ∈ T}.Finite := by
      refine Set.Finite.of_finite_image (f := LBall.label) (hG.subset ?_) ((hF.attached i).1.1.mono
        (fun C hC => hC.1))
      rintro _ ⟨C, ⟨hC, hCT⟩, rfl⟩
      have hb := hF.bounds i C hC
      refine ⟨hb.label_mem, ?_⟩
      rw [mem_closedBall_zero_iff]
      have := label_center_norm_le hH hb
      have hCn : ‖C.center‖ ≤ R := by simpa using hR hCT
      linarith only [this, hCn, hρ]
    refine (hWf.image LBall.toLabel).subset ?_
    rintro _ ⟨⟨C, hC, rfl⟩, hCT⟩
    exact ⟨C, ⟨hC, hCT⟩, rfl⟩

end IsotropicDrift.Construction

end
