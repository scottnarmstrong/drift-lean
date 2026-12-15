/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module

/-!
# The reference scalar `σ_*` minimizes the largest eigenvalue

For `σ > 0` let `B_σ^t = diag(σ^t 1, σ^{-t} 1)` (so `B_σ = B_σ^1`, and `B_σ^{-1/2}` has blocks
`σ^{-1/2}`, `σ^{1/2}`). For `X` with blocks `ξ₁ 1`, `μ 1`, `μ 1`, `ξ₂ 1` (`ξ₁, ξ₂ > 0`) the matrix
`B_σ^{-1/2} X B_σ^{-1/2}` has blocks `(ξ₁/σ) 1`, `μ 1`, `μ 1`, `(ξ₂ σ) 1`. Its largest
eigenvalue (stated without a spectral definition, by `IsLambdaMax`: the least `r` with
`v·Yv ≤ r |v|²` for all `v`) is at least `√(ξ₁ξ₂) + |μ|` for every `σ`, with equality at
`σ_* = √(ξ₁/ξ₂)` (Section 3 of the source).
-/

public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- `B_σ^t = diag(σ^t 1, σ^{-t} 1)` on `Fin d ⊕ Fin d`; `B_σ = blockPow σ 1`. -/
@[expose] noncomputable def blockPow (σ t : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  fromBlocks ((σ ^ t) • 1) 0 0 ((σ ^ (-t)) • 1)

/-- The swap `R (p, q) = (q, p)` of the two blocks of `ℝ^{2d}`. -/
@[expose] def blockSwap : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  fromBlocks 0 1 1 0

/-- `ℓ` is the largest eigenvalue of the symmetric matrix `Y`, as the least upper bound of its
quadratic form on the unit sphere. -/
@[expose] def IsLambdaMax {n : Type*} [Fintype n] (Y : Matrix n n ℝ) (ℓ : ℝ) : Prop :=
  IsLeast {r : ℝ | ∀ v : n → ℝ, v ⬝ᵥ Y *ᵥ v ≤ r * (v ⬝ᵥ v)} ℓ

/-- The scalar-block matrix `[[a, m], [m, b]] ⊗ 1`. -/
@[expose] def scalarBlocks (a b m : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  fromBlocks (a • 1) (m • 1) (m • 1) (b • 1)

/-- The quadratic form of `[[a, m], [m, b]] ⊗ 1` on `(p, q)`. -/
theorem quad_scalarBlocks (a b m : ℝ) (p q : Fin d → ℝ) :
    Sum.elim p q ⬝ᵥ scalarBlocks a b m *ᵥ Sum.elim p q =
      a * (p ⬝ᵥ p) + 2 * m * (p ⬝ᵥ q) + b * (q ⬝ᵥ q) := by
  unfold scalarBlocks
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct_comm q p]
  ring

theorem dot_sumElim (p q : Fin d → ℝ) :
    Sum.elim p q ⬝ᵥ Sum.elim p q = p ⬝ᵥ p + q ⬝ᵥ q := sumElim_dotProduct_sumElim ..

private theorem dot_self_nonneg'' (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem abs_two_dot_le (p q : Fin d → ℝ) : |2 * (p ⬝ᵥ q)| ≤ p ⬝ᵥ p + q ⬝ᵥ q := by
  have h1 := dot_self_nonneg'' (p - q)
  have h2 := dot_self_nonneg'' (p + q)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h1 h2
  rw [dotProduct_comm q p] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Upper bound for the matrix with equal diagonal scalars `c`: `λ_max ≤ c + |m|`. -/
private theorem quad_le_of_equal_diag (c m : ℝ) (v : Fin d ⊕ Fin d → ℝ) :
    v ⬝ᵥ scalarBlocks c c m *ᵥ v ≤ (c + |m|) * (v ⬝ᵥ v) := by
  rw [← Sum.elim_comp_inl_inr v, quad_scalarBlocks, dot_sumElim]
  have h := abs_two_dot_le (v ∘ Sum.inl) (v ∘ Sum.inr)
  have h2 : 2 * m * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)) ≤
      |m| * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) := by
    calc 2 * m * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)) = m * (2 * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr))) := by
          ring
      _ ≤ |m * (2 * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)))| := le_abs_self _
      _ = |m| * |2 * ((v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr))| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  nlinarith [h2]

/-- Every valid upper bound `r` for `[[a, m], [m, b]] ⊗ 1` satisfies `(a + b)/2 + |m| ≤ r`. -/
private theorem lower_of_quad_le (hd : 0 < d) {a b m r : ℝ}
    (h : ∀ v : Fin d ⊕ Fin d → ℝ, v ⬝ᵥ scalarBlocks a b m *ᵥ v ≤ r * (v ⬝ᵥ v)) :
    (a + b) / 2 + |m| ≤ r := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e : Fin d → ℝ := Pi.single i₀ 1
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℝ, s * s = 1 ∧ s * m = |m| := by
    rcases le_total 0 m with hm | hm
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg hm]; ring⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos hm]; ring⟩
  have h1 := h (Sum.elim e (s • e))
  rw [quad_scalarBlocks, dot_sumElim] at h1
  simp only [dotProduct_smul, smul_dotProduct, hee, smul_eq_mul, mul_one] at h1
  have h2 : 2 * m * s = 2 * |m| := by rw [← hs]; ring
  rw [hs1, h2] at h1
  linarith

/-- `λ_max` of `[[c, m], [m, c]] ⊗ 1` is `c + |m|`. -/
theorem isLambdaMax_scalarBlocks_equal_diag (hd : 0 < d) (c m : ℝ) :
    IsLambdaMax (scalarBlocks (d := d) c c m) (c + |m|) := by
  refine ⟨quad_le_of_equal_diag c m, fun r hr => ?_⟩
  have := lower_of_quad_le hd hr
  have h2 : (c + c) / 2 = c := by ring
  linarith

/-- `B_σ^{-1/2} X B_σ^{-1/2}` for a scalar-block matrix `X` with blocks `ξ₁, μ, μ, ξ₂`. -/
theorem blockPow_conj {σ : ℝ} (hσ : 0 < σ) (ξ₁ ξ₂ μ : ℝ) :
    blockPow (d := d) σ (-1 / 2) * scalarBlocks ξ₁ ξ₂ μ * blockPow σ (-1 / 2) =
      scalarBlocks (ξ₁ / σ) (ξ₂ * σ) μ := by
  have e1 : σ ^ (-1 / 2 : ℝ) * σ ^ (-1 / 2 : ℝ) = σ⁻¹ := by
    rw [← Real.rpow_add hσ]; norm_num [Real.rpow_neg_one]
  have e2 : σ ^ (-(-1 / 2) : ℝ) * σ ^ (-(-1 / 2) : ℝ) = σ := by
    rw [← Real.rpow_add hσ]; norm_num
  have e3 : σ ^ (-1 / 2 : ℝ) * σ ^ (-(-1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hσ]; norm_num
  have e4 : σ ^ (-(-1 / 2) : ℝ) * σ ^ (-1 / 2 : ℝ) = 1 := by rw [mul_comm]; exact e3
  unfold blockPow scalarBlocks
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, smul_zero]
  have h11 : σ ^ (-1 / 2 : ℝ) * (ξ₁ * σ ^ (-1 / 2 : ℝ)) = ξ₁ / σ := by
    calc _ = ξ₁ * (σ ^ (-1 / 2 : ℝ) * σ ^ (-1 / 2 : ℝ)) := by ring
      _ = ξ₁ / σ := by rw [e1, div_eq_mul_inv]
  have h12 : σ ^ (-(-1 / 2) : ℝ) * (μ * σ ^ (-1 / 2 : ℝ)) = μ := by
    calc _ = μ * (σ ^ (-(-1 / 2) : ℝ) * σ ^ (-1 / 2 : ℝ)) := by ring
      _ = μ := by rw [e4, mul_one]
  have h21 : σ ^ (-1 / 2 : ℝ) * (μ * σ ^ (-(-1 / 2) : ℝ)) = μ := by
    calc _ = μ * (σ ^ (-1 / 2 : ℝ) * σ ^ (-(-1 / 2) : ℝ)) := by ring
      _ = μ := by rw [e3, mul_one]
  have h22 : σ ^ (-(-1 / 2) : ℝ) * (ξ₂ * σ ^ (-(-1 / 2) : ℝ)) = ξ₂ * σ := by
    calc _ = ξ₂ * (σ ^ (-(-1 / 2) : ℝ) * σ ^ (-(-1 / 2) : ℝ)) := by ring
      _ = ξ₂ * σ := by rw [e2]
  rw [h11, h12, h21, h22]

/-- The reference scalar `σ_* = √(ξ₁/ξ₂)` minimizes `σ ↦ λ_max(B_σ^{-1/2} X B_σ^{-1/2})` for
`X` with blocks `ξ₁ 1`, `μ 1`, `μ 1`, `ξ₂ 1` (`ξ₁, ξ₂ > 0`, `d ≥ 1`): the largest eigenvalue at `σ_*`
is `√(ξ₁ξ₂) + |μ|`, and every `σ > 0` has largest eigenvalue at least that. -/
theorem sigma_star_minimizes (hd : 0 < d) {ξ₁ ξ₂ μ : ℝ} (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hX : X = fromBlocks (ξ₁ • 1) (μ • 1) (μ • 1) (ξ₂ • 1)) :
    IsLambdaMax (blockPow (Real.sqrt (ξ₁ / ξ₂)) (-1 / 2) * X * blockPow (Real.sqrt (ξ₁ / ξ₂)) (-1 / 2))
        (Real.sqrt (ξ₁ * ξ₂) + |μ|) ∧
      ∀ σ : ℝ, 0 < σ → ∀ ℓ : ℝ, IsLambdaMax (blockPow σ (-1 / 2) * X * blockPow σ (-1 / 2)) ℓ →
        Real.sqrt (ξ₁ * ξ₂) + |μ| ≤ ℓ := by
  have hX' : X = scalarBlocks ξ₁ ξ₂ μ := hX
  subst hX'
  have hc : 0 < Real.sqrt (ξ₁ * ξ₂) := Real.sqrt_pos.mpr (mul_pos hξ₁ hξ₂)
  have hs : 0 < Real.sqrt (ξ₁ / ξ₂) := Real.sqrt_pos.mpr (div_pos hξ₁ hξ₂)
  have hprod : Real.sqrt (ξ₁ * ξ₂) * Real.sqrt (ξ₁ / ξ₂) = ξ₁ := by
    rw [← Real.sqrt_mul (mul_pos hξ₁ hξ₂).le]
    have : ξ₁ * ξ₂ * (ξ₁ / ξ₂) = ξ₁ ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hξ₁.le]
  have hsq : Real.sqrt (ξ₁ / ξ₂) ^ 2 = ξ₁ / ξ₂ := Real.sq_sqrt (div_pos hξ₁ hξ₂).le
  have h1 : ξ₁ / Real.sqrt (ξ₁ / ξ₂) = Real.sqrt (ξ₁ * ξ₂) := by
    rw [div_eq_iff hs.ne']; exact hprod.symm
  have h2 : ξ₂ * Real.sqrt (ξ₁ / ξ₂) = Real.sqrt (ξ₁ * ξ₂) := by
    rw [← h1]
    field_simp
    rw [hsq]
    field_simp
  refine ⟨?_, fun σ hσ ℓ hℓ => ?_⟩
  · rw [blockPow_conj hs, h1, h2]
    exact isLambdaMax_scalarBlocks_equal_diag hd _ _
  · rw [blockPow_conj hσ] at hℓ
    have := lower_of_quad_le hd hℓ.1
    have hab : Real.sqrt (ξ₁ * ξ₂) ≤ (ξ₁ / σ + ξ₂ * σ) / 2 := by
      have hprod' : ξ₁ / σ * (ξ₂ * σ) = ξ₁ * ξ₂ := by field_simp
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (ξ₁ / σ - ξ₂ * σ), hprod']
    linarith

end IsotropicDrift.Foundations

end
