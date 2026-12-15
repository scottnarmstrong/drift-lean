/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.Counting

/-!
# The cells of a weight family lie near one point (Section 11)

A cell with a nonzero weight in either family is selected by `z'` or `z₀`, with `|z' - z₀| ≤ 2.1 S`
in the first family, so its centre lies within sup-distance `9 S` of `z₀`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

theorem cell_near_aux (p : ConstructionParams d) {n ν : ℕ} {z : Fin d → ℤ}
    {c : Vec d} {k : Fin d → ℤ} (hs : inSelector p n ν c (cellCenter p n z k)) (i : Fin d) :
    |cellCenter p n z k i - c i| < 6 * substepScale p n (ν + 1) := by
  have h := selected_cell_near p hs i
  have h3 : cellCenter p n z k i - c i = p.rShifted (n + 1) * k i - (c i - z i) := by
    simp [cellCenter, latticePoint]
    ring
  rwa [h3]

/-- **The support of a weight family lies in a ball of radius `9 S`** (Section 11). -/
theorem weight_support_near (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d)
    (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ)
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1))
    {a : (Fin d → ℤ) → Vec d} (h : IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) :
    ∃ c : Vec d, ∀ k, a k ≠ 0 → ∀ i,
      |cellCenter p n z k i - c i| ≤ 9 * substepScale p n (ν + 1) := by
  have hS := weights_substepScale_pos p n (ν + 1)
  rcases h with h | h
  · obtain ⟨z₀, z', x, -, hzz, -, -, hform⟩ := h.exists_formula p
    refine ⟨latticePoint z₀, fun k hk i => ?_⟩
    rw [hform k] at hk
    by_cases h' : inSelector p n ν (latticePoint z') (cellCenter p n z k)
    · have h1 := cell_near_aux p h' i
      have h2 := abs_apply_le_vecEuclideanNorm (latticePoint z' - latticePoint z₀) i
      have h2' : |latticePoint z' i - latticePoint z₀ i| ≤ 21 / 10 * substepScale p n (ν + 1) :=
        h2.trans hzz
      have h3 : cellCenter p n z k i - latticePoint z₀ i =
          (cellCenter p n z k i - latticePoint z' i) + (latticePoint z' i - latticePoint z₀ i) := by
        ring
      rw [h3]
      calc _ ≤ |cellCenter p n z k i - latticePoint z' i| +
            |latticePoint z' i - latticePoint z₀ i| := abs_add_le _ _
        _ ≤ _ := by linarith
    by_cases h₀ : inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
    · have := cell_near_aux p h₀ i
      linarith
    · exfalso
      refine hk ?_
      unfold greenWeightFormula greenCellDiff
      unfold inSelector at h' h₀
      simp [h', h₀]
  · obtain ⟨z₀, x, i, -, -, -, -, hform⟩ := h.exists_formula p kit hΦ hd hSH
    refine ⟨latticePoint z₀, fun k hk j => ?_⟩
    rw [hform k] at hk
    by_cases h₀ : inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
    · have := cell_near_aux p h₀ j
      linarith
    · exfalso
      refine hk ?_
      funext j
      simp [currentWeight, h₀]

end IsotropicDrift.UpdateD

end
