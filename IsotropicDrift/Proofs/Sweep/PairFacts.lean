/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Proofs.Enlargement.PhaseInduction
public import IsotropicDrift.Proofs.Enlargement.Lifetime
import IsotropicDrift.Proofs.Enlargement.Attachment
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
public import IsotropicDrift.Proofs.Enlargement.Stages

/-!
# Geometry of an increasing pair: the facts used by `p.sweep`

For an admissible hierarchy at stage `n + 1` and parameters beyond the thresholds of
`p.enlargement`, the families `𝒲_0, …, 𝒲_7` carry the phase facts of the construction, are
attached unions with ball bounds, and balls of one generation are far apart. These are the
(threshold forms of the) library theorems `enlargement_attachment_threshold` and
`enlargement_stage_threshold`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The outcomes of `p.enlargement` and `l.hierarchy` used by `p.sweep` (Section 7). -/
structure SweepPairFacts {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (n : ℕ) (H : Set (Label d)) : Prop where
  phase : ∀ (m : ℕ) (i : Fin 7), EnlargementPhaseFacts H
    (enlargementDilationBudget d m i.succ.val) m (phaseTopGen m i) (wBalls m H i.castSucc)
    (wBalls m H i.succ)
  attached : ∀ i : Fin 8, IsAttachedUnion S H (varthetaD d) (wBalls n H i)
  bounds : ∀ (i : Fin 8), ∀ B ∈ wBalls n H i, EnlargementBallBounds H B
  radius_pos : ∀ (i : Fin 8), ∀ B ∈ wBalls n H i, 0 < B.radius
  separated : ∀ A C : LBall d, EnlargementBallBounds H A → EnlargementBallBounds H C →
    A.label ≠ C.label → A.label.generation = C.label.generation →
    100000000 * (A.radius + C.radius) ≤ PDE.vecEuclideanNorm (A.center - C.center)

/-- Threshold form of the geometric consequences of `p.enlargement` used by `p.sweep`. -/
theorem sweepPairFacts_threshold (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hSep : 100000002 * (2 * cRad d * cAttach d) ≤ K.rSep) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S (n + 1) H → SweepPairFacts S n H := by
  obtain ⟨M₁, h₁⟩ := enlargement_attachment_threshold hd hSep hα
  obtain ⟨M₂, h₂⟩ := enlargement_stage_threshold hd hSep hα
  refine ⟨max M₁ M₂, fun S hS n H hH => ?_⟩
  obtain ⟨hP, hA, -⟩ := h₁ S ((le_max_left _ _).trans hS) n H hH
  obtain ⟨-, -, hC, -⟩ := h₂ S ((le_max_right _ _).trans hS) n H hH
  exact ⟨hP, fun i => (hA i).1, fun i B hB => ((hA i).2 B hB).1,
    fun i B hB => lt_of_lt_of_le (mul_pos (by norm_num) (hH.1.1 _ ((hA i).2 B hB).1.label_mem).1)
      ((hA i).2 B hB).1.radius_lower, fun A C hA' hC' hne hg =>
    (hC A C hA' hC').2 hne hg⟩

end IsotropicDrift.Construction

end
