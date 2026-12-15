/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentBound
public import IsotropicDrift.Proofs.UpdateWeights.GreenWeight
public import IsotropicDrift.Proofs.UpdateWeights.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# p.update, Step 3: the weights (Section 11) at large base scale

`|a_W| ≤ C S^{1-d}` and `|∇_x a_W| ≤ C S^{-d}` in both families, with `C` depending on `d` and the
fixed mollifier `Φ = kit.mollifier` only, for every large enough base scale.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **Weights bound (Section 11).** `C` is outermost; the scale margin is a large-base-scale statement. -/
theorem update_weights_bound (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ) (z : Fin d → ℤ) (a : (Fin d → ℤ) → Vec d),
        (IsGreenWeight (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν z a ∨
          IsCurrentWeight (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) kit n ν z a) →
        ∀ k, vecEuclideanNorm (a k) ≤
          C * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) ^ (1 - (d : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := greenWeight_bound d hd
  obtain ⟨C₂, hC₂, h₂⟩ := currentWeight_bound kit hΦ hd
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, weights_scale_margin.mono fun K α T hm E η Λ n ν z a h k => ?_⟩
  have hS : 0 ≤ substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) ^ (1 - (d : ℝ)) :=
    Real.rpow_nonneg (weights_substepScale_pos _ n (ν + 1)).le _
  rcases h with h | h
  · exact (h₁ _ n ν z a (hm E η Λ n ν) h k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
  · exact (h₂ _ n ν z a (hm E η Λ n ν) h k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)

/-- **Lipschitz dependence on the pole** (Section 11, `|∇_x a_W| ≤ C S^{-d}`) in both families, at large
base scale: the formulas of `greenWeightFormula` (centres fixed) and `currentWeight` (centre fixed)
are `C S^{-d}`-Lipschitz in `x ∈ B̄_{2S}(z₀)`. -/
theorem update_weights_lipschitz (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ) (z z₀ z' : Fin d → ℤ) (i : Fin d)
        (k : Fin d → ℤ),
        ∀ x ∈ euclideanClosedBall (latticePoint z₀)
            (2 * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1)),
        ∀ x' ∈ euclideanClosedBall (latticePoint z₀)
            (2 * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1)),
        (vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤
            21 / 10 * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) →
          vecEuclideanNorm (greenWeightFormula (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν
              z z₀ z' k x' -
            greenWeightFormula (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν z z₀ z' k x) ≤
          C * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) ^ (-(d : ℝ)) *
            vecEuclideanNorm (x' - x)) ∧
        vecEuclideanNorm
            (currentWeight kit.mollifier
                (substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1))
                (latticePoint z₀)
                (cube (cellCenter (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n z k)
                  (1.5 * (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).rShifted (n + 1)))
                (inSelector (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν (latticePoint z₀)
                  (cellCenter (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n z k)) i x' -
              currentWeight kit.mollifier
                (substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1))
                (latticePoint z₀)
                (cube (cellCenter (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n z k)
                  (1.5 * (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).rShifted (n + 1)))
                (inSelector (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν (latticePoint z₀)
                  (cellCenter (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n z k)) i x) ≤
          C * substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) ^ (-(d : ℝ)) *
            vecEuclideanNorm (x' - x) := by
  obtain ⟨C₁, hC₁, h₁⟩ := greenWeightFormula_lipschitz d hd
  obtain ⟨C₂, hC₂, h₂⟩ := currentWeight_lipschitz kit hΦ hd
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, weights_scale_margin.mono fun K α T hm E η Λ n ν z z₀ z' i k x hx x' hx' => ?_⟩
  have hS : 0 ≤ substepScale (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n (ν + 1) ^ (-(d : ℝ)) :=
    Real.rpow_nonneg (weights_substepScale_pos _ n (ν + 1)).le _
  have hn := vecEuclideanNorm_nonneg (x' - x)
  refine ⟨fun hz => (h₁ _ n ν z z₀ z' k (hm E η Λ n ν) hz x hx x' hx').trans ?_,
    (h₂ _ n ν z z₀ i k x hx x' hx').trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) hn
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hS) hn

end IsotropicDrift.Construction

end
