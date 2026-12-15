/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Labels carried by the enlargement phases
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem rebuildPhase_label {n N : ℕ} {top prev : Set (LBall d)} {H : Set (Label d)}
    (htop : ∀ B ∈ top, B.label ∈ H) (hprev : ∀ B ∈ prev, B.label ∈ H)
    {B : LBall d} (hB : B ∈ rebuildPhase n N top prev) : B.label ∈ H := by
  have steps (k : ℕ) : ∀ C ∈ rebuildSteps n N top prev k, C.label ∈ H := by
    induction k with
    | zero => exact htop
    | succ k ih =>
      intro C hC
      rcases (show C ∈ rebuildSteps n N top prev k ∪ _ from hC) with hC | hC
      · exact ih C hC
      · obtain ⟨P, hp, _, _, heq, _⟩ := hC
        exact heq.symm ▸ hprev P hp
  exact steps N B hB

private theorem dilate_label {n : ℕ} {prev : Set (LBall d)} {H : Set (Label d)}
    (hprev : ∀ B ∈ prev, B.label ∈ H) :
    ∀ B ∈ dilateTop n prev, B.label ∈ H := by
  rintro _ ⟨B, hB, rfl⟩
  exact hprev B hB.1

private theorem newTop_label {n : ℕ} {H : Set (Label d)} {c : ℝ} :
    ∀ B ∈ newTop n H c, B.label ∈ upTo H (n + 1) := by
  rintro _ ⟨β, hβ, rfl⟩
  exact ⟨hβ.1, hβ.2.le⟩

private theorem enlargementPhases_label {n : ℕ} {H : Set (Label d)} {W : Set (LBall d)}
    (hW : ∀ B ∈ W, B.label ∈ upTo H (n + 1)) (i : Fin 8) :
    ∀ B ∈ enlargementPhases n H W i, B.label ∈ upTo H (n + 1) := by
  have h₁ := fun B hB => rebuildPhase_label (n := n) (N := n) (dilate_label (n := n) hW) hW (B := B) hB
  have h₂ := fun B hB => rebuildPhase_label (n := n) (N := n) (dilate_label (n := n) h₁) h₁ (B := B) hB
  have h₃ := fun B hB => rebuildPhase_label (n := n) (N := n) (dilate_label (n := n) h₂) h₂ (B := B) hB
  have h₄ := fun B hB => rebuildPhase_label (n := n) (N := n) (dilate_label (n := n) h₃) h₃ (B := B) hB
  have h₅ := fun B hB => rebuildPhase_label (n := n) (N := n) (dilate_label (n := n) h₄) h₄ (B := B) hB
  have h₆ := fun B hB => rebuildPhase_label (n := n) (N := n + 1) (newTop_label (n := n) (H := H) (c := 1.10)) h₅ (B := B) hB
  have h₇ := fun B hB => rebuildPhase_label (n := n) (N := n + 1) (newTop_label (n := n) (H := H) (c := 1.50)) h₆ (B := B) hB
  fin_cases i
  · exact hW
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

private theorem removed_label (H : Set (Label d)) (n : ℕ) :
    ∀ B ∈ removedBalls H n, B.label ∈ upTo H n := by
  induction n with
  | zero => simp only [removedBalls, Set.mem_empty_iff_false, false_implies, implies_true]
  | succ n ih =>
    apply enlargementPhases_label (i := 7)
    intro B hB
    obtain ⟨hmem, hgen⟩ := ih B hB
    exact ⟨hmem, hgen.step⟩

/-- Conditional on `enlargement_attached` (unproved):
**`l.closure`, moreover** (Section 7): the balls of each `𝒲_i` form a
`1.51 C_attach`-rescaled list of `ℋ_{n+1}`. -/
theorem closure_wBalls_rescaled_of_enlargement_attached (_hd : 3 ≤ d)
    (hAttached : ForEnlargement d fun _ _ S n H => ∀ i : Fin 8,
      IsAttachedUnion S H (varthetaD d) (wBalls n H i) ∧
        ∀ B ∈ wBalls n H i, 1.10 * B.label.radius ≤ B.radius ∧
          B.radius ≤ 1.51 * cAttach d * B.label.radius ∧
          PDE.vecEuclideanNorm (B.center - B.label.center) < B.radius) :
    ForEnlargement d fun _ _ _ n H => ∀ i : Fin 8,
      IsRescaledList (upTo H (n + 1)) (1.51 * cAttach d) (wBalls n H i) := by
  apply hAttached.mono
  intro K α S h n H hH i
  have ⟨ha, hr⟩ := h n H hH i
  refine ⟨ha.1.1, ?_⟩
  intro B hB
  obtain ⟨hlow, hupp, hcen⟩ := hr B hB
  have hl := enlargementPhases_label (W := removedBalls H n)
    (fun C hC => ⟨(removed_label H n C hC).1, (removed_label H n C hC).2.step⟩) i B hB
  have hpos := (hH.1.1 B.label hl.1).1
  exact ⟨hl, by linarith only [hlow, hpos], hupp, hcen.le.trans hupp⟩

end IsotropicDrift.Construction

end
