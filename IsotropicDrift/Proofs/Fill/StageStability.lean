/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.GenerationAdjoint

/-!
# Stability of the generation composition past the last generation

Generations beyond the largest occupied one change nothing, so a composition
through any larger number of generations equals the one through the occupied ones.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The generation-sum of a generation above all labels is the identity. -/
theorem fillGeneration_eq_of_lt {E : Type*} [AddCommGroup E] (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (N j : ℕ)
    (hN : ∀ β ∈ I, β.generation < N) (hj : N ≤ j) (w : Vec d → E) :
    fillGeneration I step j w = w := by
  funext x
  rw [fillGeneration, Finset.sum_eq_zero, add_zero]
  intro β hβ
  obtain ⟨hI, hg⟩ := Finset.mem_filter.mp hβ
  exact absurd (hg ▸ hN β hI) (not_lt.mpr hj)

/-- Forward composition through more generations than occupied ones. -/
theorem fillThrough_stage {E : Type*} [AddCommGroup E] (I : Finset (Label d))
    (step : Label d → (Vec d → E) → Vec d → E) (N : ℕ)
    (hN : ∀ β ∈ I, β.generation < N) {j : ℕ} (hj : N ≤ j) (w : Vec d → E) :
    fillThrough I step j w = fillThrough I step N w := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [fillThrough, fillGeneration_eq_of_lt I step N j hN hj, ih]

/-- Reverse composition through more generations than occupied ones. -/
theorem fillAdjointThrough_stage (I : Finset (Label d))
    (step : Label d → (Vec d → Vec d) → Vec d → Vec d) (N : ℕ)
    (hN : ∀ β ∈ I, β.generation < N) {j : ℕ} (hj : N ≤ j) (w : Vec d → Vec d) :
    fillAdjointThrough I step j w = fillAdjointThrough I step N w := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [fillAdjointThrough, fillGeneration_eq_of_lt I step N j hN hj, ih]

end IsotropicDrift.Construction

end
