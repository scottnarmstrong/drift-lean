/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj

/-!
# The excess is invariant under conjugation by `diag(R, R)`

The paper, `l.cg`(d) and 10 (proof of (H1)): `diag(O, O)` commutes with `B_σ`,
hence preserves `λ_max(B_σ^{-1/2} X B_σ^{-1/2})` and the excess `matrixExcess X σ`.
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private theorem eigen_conj_of_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℝ}
    (hQP : Q * P = 1) (N : Matrix ι ι ℝ) {μ : ℝ}
    (h : ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec N v = μ • v) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec (P * N * Q) v = μ • v := by
  obtain ⟨v, hv, hN⟩ := h
  have hQv : ∀ w : ι → ℝ, Q *ᵥ (P *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, hQP, one_mulVec]
  refine ⟨P *ᵥ v, fun h0 => hv ?_, ?_⟩
  · rw [← hQv v, h0, mulVec_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hQv, hN, mulVec_smul]

/-- `λ_max` is invariant under orthogonal conjugation. -/
theorem lambdaMax_conj_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q N : Matrix ι ι ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) : lambdaMax (P * N * Q) = lambdaMax N := by
  have hset : {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec (P * N * Q) v = μ • v} =
      {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec N v = μ • v} := by
    ext μ
    refine ⟨fun h => ?_, eigen_conj_of_mul hQP N⟩
    have := eigen_conj_of_mul (P := Q) (Q := P) hPQ (P * N * Q) h
    have e : Q * (P * N * Q) * P = N := by
      calc Q * (P * N * Q) * P = (Q * P) * N * (Q * P) := by simp only [Matrix.mul_assoc]
        _ = N := by rw [hQP]; simp
    rwa [e] at this
  unfold lambdaMax
  rw [hset]

theorem bSigmaInvSqrt_mul_diagBlock (σ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    bSigmaInvSqrt σ * diagBlock R = diagBlock R * bSigmaInvSqrt σ := by
  unfold bSigmaInvSqrt diagBlock
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- **The excess is invariant under `X ↦ diag(Rᵗ, Rᵗ) X diag(R, R)`** for orthogonal `R`. -/
theorem matrixExcess_conj_diagBlock {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1)
    (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (σ : ℝ) :
    matrixExcess (diagBlock Rᵀ * X * diagBlock R) σ = matrixExcess X σ := by
  unfold matrixExcess
  have hD := diagBlock_mul_transpose_self hR
  have hD' := diagBlock_transpose_mul_self hR
  rw [diagBlock_transpose] at hD hD'
  have h : bSigmaInvSqrt (d := d) σ * (diagBlock Rᵀ * X * diagBlock R) * bSigmaInvSqrt σ =
      diagBlock Rᵀ * (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) * diagBlock R := by
    have h1 := bSigmaInvSqrt_mul_diagBlock (d := d) σ Rᵀ
    have h2 := bSigmaInvSqrt_mul_diagBlock (d := d) σ R
    calc bSigmaInvSqrt (d := d) σ * (diagBlock Rᵀ * X * diagBlock R) * bSigmaInvSqrt σ
        = (bSigmaInvSqrt σ * diagBlock Rᵀ) * X * (diagBlock R * bSigmaInvSqrt σ) := by
          simp only [Matrix.mul_assoc]
      _ = (diagBlock Rᵀ * bSigmaInvSqrt σ) * X * (bSigmaInvSqrt σ * diagBlock R) := by
          rw [h1, h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h, lambdaMax_conj_of_mul_eq_one hD' hD]

end IsotropicDrift.Foundations
