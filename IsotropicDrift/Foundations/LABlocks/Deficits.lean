/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.LABlocks.SigmaStar
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.LABlocks.Quadratic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Balanced deficits

For `X` with blocks `a 1`, `μ 1`, `μ 1`, `b 1` and `σ > 0`, put `A = a/σ`, `B = b σ`
(so `B_σ^{-1/2} X B_σ^{-1/2}` has blocks `A, μ, μ, B`), and
`d^± = (A + B)/2 - 1 ± μ`, `t = (A - B)/2` (Section 10 of the source). If
`B_σ^{-1/2} X B_σ^{-1/2} ≥ (1 - z) I` with `z ≥ 0`, then `t² ≤ (d⁺ + z)(d⁻ + z)` and the
largest eigenvalue `ℓ` of `B_σ^{-1/2} X B_σ^{-1/2}` satisfies `ℓ - 1 ≤ d⁺ + d⁻ + z`
(hence `E(X; σ) = [ℓ - 1]₊ ≤ [d⁺ + d⁻ + z]₊`).
-/

public section

open scoped MatrixOrder
open Matrix

namespace IsotropicDrift.Foundations

/-- The deficit `d^ι = (a/σ + σ b)/2 - 1 + ι μ` (`ι = ±1`). -/
@[expose] noncomputable def deficit (a b μ σ ι : ℝ) : ℝ := (a / σ + b * σ) / 2 - 1 + ι * μ

/-- The deficit `t = (a/σ - σ b)/2`. -/
@[expose] noncomputable def deficitT (a b σ : ℝ) : ℝ := (a / σ - b * σ) / 2

/-- A real `2 × 2` form `α u² + 2 μ u w + β w²` that is nonnegative has `μ² ≤ α β`. -/
theorem sq_le_mul_of_quad_nonneg {α β μ : ℝ}
    (h : ∀ u w : ℝ, 0 ≤ α * u ^ 2 + 2 * μ * u * w + β * w ^ 2) : μ ^ 2 ≤ α * β := by
  have hα : 0 ≤ α := by simpa using h 1 0
  have hβ : 0 ≤ β := by simpa using h 0 1
  have h1 := h μ (-α)
  have h2 := h (-β) μ
  rcases hα.eq_or_lt with h0 | hpos
  · rcases hβ.eq_or_lt with h0' | hpos'
    · have := h 1 (-μ)
      rw [← h0, ← h0'] at this ⊢
      nlinarith [sq_nonneg μ]
    · have h3 : 0 ≤ β * (α * β - μ ^ 2) := by nlinarith [h2]
      have := nonneg_of_mul_nonneg_right h3 hpos'
      linarith
  · have h3 : 0 ≤ α * (α * β - μ ^ 2) := by nlinarith [h1]
    have := nonneg_of_mul_nonneg_right h3 hpos
    linarith

/-- Cauchy–Schwarz and the `2 × 2` positivity combine: if `μ² ≤ αβ`, `α, β ≥ 0`, then
`2 μ (p·q) ≤ β |p|² + α |q|²`. -/
private theorem two_mul_le_of_sq_le {d : ℕ} {α β μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hμ : μ ^ 2 ≤ α * β) (p q : Fin d → ℝ) :
    2 * μ * (p ⬝ᵥ q) ≤ β * (p ⬝ᵥ p) + α * (q ⬝ᵥ q) := by
  have hP : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have hQ : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun i _ => mul_self_nonneg (q i)
  have hcs : (p ⬝ᵥ q) ^ 2 ≤ (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
    simpa [dotProduct, sq] using this
  have h1 : (2 * μ * (p ⬝ᵥ q)) ^ 2 ≤ (β * (p ⬝ᵥ p) + α * (q ⬝ᵥ q)) ^ 2 := by
    have e1 : (2 * μ * (p ⬝ᵥ q)) ^ 2 = 4 * (μ ^ 2 * (p ⬝ᵥ q) ^ 2) := by ring
    have e2 : μ ^ 2 * (p ⬝ᵥ q) ^ 2 ≤ (α * β) * ((p ⬝ᵥ p) * (q ⬝ᵥ q)) :=
      mul_le_mul hμ hcs (sq_nonneg _) (mul_nonneg hα hβ)
    nlinarith [sq_nonneg (β * (p ⬝ᵥ p) - α * (q ⬝ᵥ q))]
  have h2 := abs_le_of_sq_le_sq' h1 (by positivity)
  exact h2.2

/-- Balanced deficits (Section 10): see the module docstring. `ℓ` is the largest eigenvalue of
`B_σ^{-1/2} X B_σ^{-1/2}` for `X` with blocks `a, μ, μ, b`. -/
theorem balanced_deficits {d : ℕ} (hd : 0 < d) {σ a b μ z : ℝ} (hσ : 0 < σ)
    (hM : (1 - z) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) ≤
      blockPow σ (-1 / 2) * scalarBlocks a b μ * blockPow σ (-1 / 2)) :
    deficitT a b σ ^ 2 ≤ (deficit a b μ σ 1 + z) * (deficit a b μ σ (-1) + z) ∧
      ∀ ℓ : ℝ, IsLambdaMax (blockPow (d := d) σ (-1 / 2) * scalarBlocks a b μ * blockPow σ (-1 / 2)) ℓ →
        ℓ - 1 ≤ deficit a b μ σ 1 + deficit a b μ σ (-1) + z := by
  rw [blockPow_conj hσ] at hM ⊢
  have hq := dot_mulVec_ge_of_smul_one_le hM
  set A := a / σ with hA
  set B := b * σ with hB
  -- the `2 × 2` form is nonnegative
  let i₀ : Fin d := ⟨0, hd⟩
  let e : Fin d → ℝ := Pi.single i₀ 1
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have h2 : ∀ u w : ℝ, 0 ≤ (A - 1 + z) * u ^ 2 + 2 * μ * u * w + (B - 1 + z) * w ^ 2 := by
    intro u w
    have := hq (Sum.elim (u • e) (w • e))
    rw [quad_scalarBlocks, dot_sumElim] at this
    simp only [dotProduct_smul, smul_dotProduct, hee, smul_eq_mul, mul_one] at this
    nlinarith [this]
  have hμ := sq_le_mul_of_quad_nonneg h2
  have hα : 0 ≤ A - 1 + z := by simpa using h2 1 0
  have hβ : 0 ≤ B - 1 + z := by simpa using h2 0 1
  refine ⟨?_, fun ℓ hℓ => ?_⟩
  · unfold deficit deficitT
    rw [← hA, ← hB]
    nlinarith [hμ]
  · have hup : A + B - 1 + z ∈ {r : ℝ | ∀ v : Fin d ⊕ Fin d → ℝ,
        v ⬝ᵥ scalarBlocks A B μ *ᵥ v ≤ r * (v ⬝ᵥ v)} := by
      intro v
      rw [← Sum.elim_comp_inl_inr v, quad_scalarBlocks, dot_sumElim]
      have := two_mul_le_of_sq_le hα hβ hμ (v ∘ Sum.inl) (v ∘ Sum.inr)
      nlinarith [this]
    have := hℓ.2 hup
    unfold deficit
    rw [← hA, ← hB]
    linarith

end IsotropicDrift.Foundations

end
