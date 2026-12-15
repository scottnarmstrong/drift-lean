/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.MoveCost
public import IsotropicDrift.Proofs.UpdateOverlapDual.Rounding
public import IsotropicDrift.Proofs.UpdateWeights.GreenWeight

/-!
# The sum `Σ_W a_W(x)·Y_W` at every point of `V₂`

Section 11: the sum is at most `e_ov` at a point of `𝒩(z₀, S) ∩ B_{2S}(z₀)`; moving
`x ∈ V₂` to such a point costs `(sup |∇_x a_W|) |x - x'| Σ_W |Y_W|`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- **The sum at every point of `V₂`**: if the sum is at most `e` at the net points of `V₂`, the
weights are `L`-Lipschitz on the closed ball, vanish off the finite set `T` of cells, with
`Σ_{k ∈ T} Σ_j |Y_{k,j}| ≤ M`, and every point of `V₂` is within `δ` of a net point of `V₂`, then
the sum is at most `e + L δ M` on `V₂`. -/
theorem sum_weights_le_of_net (p : ConstructionParams d) (n ν : ℕ) (z z₀ z' : Fin d → ℤ)
    (Y : (Fin d → ℤ) → Vec d) (T : Finset (Fin d → ℤ)) {e L δ M : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hnet : ∀ x ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
      ∃ x' ∈ latticeNet (latticePoint z₀) (substepScale p n (ν + 1)) (substepRatio p n ν),
        x' ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)) ∧
          vecEuclideanNorm (x - x') ≤ δ)
    (htest : ∀ x' ∈ latticeNet (latticePoint z₀) (substepScale p n (ν + 1)) (substepRatio p n ν),
      x' ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)) →
        |∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x') (Y k)| ≤ e)
    (hlip : ∀ x ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
      ∀ x' ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)), ∀ k,
        vecEuclideanNorm (greenWeightFormula p n ν z z₀ z' k x -
          greenWeightFormula p n ν z z₀ z' k x') ≤ L * vecEuclideanNorm (x - x'))
    (hsupp : ∀ x ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)), ∀ k ∉ T,
      greenWeightFormula p n ν z z₀ z' k x = 0)
    (hM : ∑ k ∈ T, ∑ j, |Y k j| ≤ M) :
    ∀ x ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
      |∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)| ≤ e + L * δ * M := by
  intro x hx
  obtain ⟨x', hx'net, hx'ball, hxx'⟩ := hnet x hx
  have hM0 : 0 ≤ ∑ k ∈ T, ∑ j, |Y k j| :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 := finsum_vecDot_sub_le T (fun k => greenWeightFormula p n ν z z₀ z' k x)
    (fun k => greenWeightFormula p n ν z z₀ z' k x') Y (ε := L * vecEuclideanNorm (x - x'))
    (fun k hk => hsupp x hx k hk) (fun k hk => hsupp x' hx'ball k hk)
    (fun k _ => hlip x hx x' hx'ball k)
  have h2 : L * vecEuclideanNorm (x - x') * ∑ k ∈ T, ∑ j, |Y k j| ≤ L * δ * M := by
    have : L * vecEuclideanNorm (x - x') ≤ L * δ := mul_le_mul_of_nonneg_left hxx' hL
    calc _ ≤ L * δ * ∑ k ∈ T, ∑ j, |Y k j| := mul_le_mul_of_nonneg_right this hM0
      _ ≤ L * δ * M := mul_le_mul_of_nonneg_left hM (mul_nonneg hL hδ)
  have h3 := htest x' hx'net hx'ball
  calc |∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)|
      ≤ |∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x') (Y k)| +
        |(∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)) -
          ∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x') (Y k)| := by
        have := abs_add_le (∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x') (Y k))
          ((∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)) -
            ∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x') (Y k))
        rwa [add_sub_cancel] at this
    _ ≤ e + L * δ * M := by linarith only [h1, h2, h3]

end IsotropicDrift.UpdateOverlapDual

end
