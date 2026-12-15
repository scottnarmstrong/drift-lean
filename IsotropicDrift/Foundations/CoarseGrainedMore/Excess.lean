/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.BSigmaInvSqrt
public import IsotropicDrift.Frozen.Defs.MatrixExcess
public import IsotropicDrift.Foundations.CoarseGrainedMore.LambdaMax
public import IsotropicDrift.Foundations.CoarseGrained.Transpose
import Mathlib.Algebra.Order.Star.Real

/-!
# The reference matrix `B_σ` and the excess

The paper, Definition `d.cg`, `e.excess.def` (Section 6).  The
definition `bSigma` agrees with the conventions of `Frozen.Defs`; `bSigmaInvSqrt` and `matrixExcess` are those of `Frozen.Defs`.
We prove: `B_σ^{-1/2}` is symmetric with `B^{-1/2} B_σ B^{-1/2} = 1`, the excess is invariant
under conjugation by `D = diag(1, -1)` (`l.cg`(d), second claim) and
`matrixExcess X σ ≤ x ↔ X ≤ (1 + x) B_σ` for symmetric `X` and `x ≥ 0`.
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- `B_σ = diag(σ Id, σ⁻¹ Id)` (Section 6). -/
noncomputable def bSigma (σ : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 (σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem isSymm_bSigmaInvSqrt (σ : ℝ) : (bSigmaInvSqrt (d := d) σ).IsSymm := by
  unfold bSigmaInvSqrt Matrix.IsSymm
  rw [fromBlocks_transpose]
  simp

theorem bSigmaInvSqrt_mul_bSigma_mul (σ : ℝ) (hσ : 0 < σ) :
    bSigmaInvSqrt (d := d) σ * bSigma σ * bSigmaInvSqrt σ = 1 := by
  have h0 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have h1 : (Real.sqrt σ)⁻¹ * (σ * (Real.sqrt σ)⁻¹) = 1 := by
    have := Real.sq_sqrt hσ.le
    field_simp
    exact this.symm
  have h2 : Real.sqrt σ * (σ⁻¹ * Real.sqrt σ) = 1 := by
    have := Real.sq_sqrt hσ.le
    field_simp
    exact this
  unfold bSigmaInvSqrt bSigma
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, add_zero, zero_add, mul_smul_comm, mul_one, smul_smul, h1, h2, one_smul,
    smul_zero]
  exact fromBlocks_one

theorem bSigmaInvSqrt_mul_cgReflection (σ : ℝ) :
    bSigmaInvSqrt (d := d) σ * cgReflection d = cgReflection d * bSigmaInvSqrt σ := by
  unfold bSigmaInvSqrt cgReflection
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem cgReflection_mul_self : cgReflection d * cgReflection d = 1 := by
  unfold cgReflection
  rw [fromBlocks_multiply]
  simp [fromBlocks_one]

private theorem eigen_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q * Q = 1) (N : Matrix ι ι ℝ) {μ : ℝ}
    (h : ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec N v = μ • v) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec (Q * N * Q) v = μ • v := by
  have hQv : ∀ v : ι → ℝ, Q *ᵥ (Q *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, hQ, one_mulVec]
  obtain ⟨v, hv, hN⟩ := h
  refine ⟨Q *ᵥ v, fun h0 => hv ?_, ?_⟩
  · rw [← hQv v, h0, mulVec_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hQv, hN, mulVec_smul]

/-- The eigenvalues are unchanged by conjugation with an involution. -/
theorem lambdaMax_conj_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q N : Matrix ι ι ℝ} (hQ : Q * Q = 1) : lambdaMax (Q * N * Q) = lambdaMax N := by
  have hset : {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec (Q * N * Q) v = μ • v} =
      {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec N v = μ • v} := by
    ext μ
    refine ⟨fun h => ?_, eigen_conj hQ N⟩
    have := eigen_conj hQ (Q * N * Q) h
    have e : Q * (Q * N * Q) * Q = N := by
      simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]
      rw [Matrix.mul_assoc N Q Q, hQ, Matrix.mul_one]
    rwa [e] at this
  unfold lambdaMax
  rw [hset]

/-- **Excess is invariant under transposition** (`l.cg`(d), second claim). -/
theorem matrixExcess_conj_reflection (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (σ : ℝ) :
    matrixExcess (cgReflection d * X * cgReflection d) σ = matrixExcess X σ := by
  unfold matrixExcess
  have h : bSigmaInvSqrt (d := d) σ * (cgReflection d * X * cgReflection d) * bSigmaInvSqrt σ =
      cgReflection d * (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) * cgReflection d := by
    have hBD := bSigmaInvSqrt_mul_cgReflection (d := d) σ
    calc bSigmaInvSqrt (d := d) σ * (cgReflection d * X * cgReflection d) * bSigmaInvSqrt σ
        = (bSigmaInvSqrt σ * cgReflection d) * X * (cgReflection d * bSigmaInvSqrt σ) := by
          simp only [Matrix.mul_assoc]
      _ = (cgReflection d * bSigmaInvSqrt σ) * X * (bSigmaInvSqrt σ * cgReflection d) := by
          rw [hBD]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h, lambdaMax_conj_involution cgReflection_mul_self]

theorem lambdaMax_le_iff_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : N.IsSymm) {t : ℝ} (ht : 0 ≤ t) :
    lambdaMax N ≤ t ↔ ((t • (1 : Matrix ι ι ℝ)) - N).PosSemidef := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : lambdaMax N = 0 := by
      have he : {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec N v = μ • v} = ∅ :=
        Set.eq_empty_of_forall_notMem fun μ ⟨v, hv, _⟩ => hv (Subsingleton.elim _ _)
      rw [lambdaMax, he, Real.sSup_empty]
    rw [this]
    refine iff_of_true ht ?_
    exact ⟨Matrix.isHermitian_iff_isSymm.2 (by ext i; exact isEmptyElim i), fun x => by
      have : x = 0 := Subsingleton.elim _ _
      simp [this]⟩
  | inr h => exact lambdaMax_le_iff hN t

/-- **Monotonicity**: `𝓔(X; σ) ≤ x ↔ X ≤ (1 + x) B_σ` (Loewner order) for symmetric `X`. -/
theorem matrixExcess_le_iff {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hX : X.IsSymm)
    {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    matrixExcess X σ ≤ x ↔ (((1 + x) • bSigma σ) - X).PosSemidef := by
  set B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := bSigmaInvSqrt σ with hB
  have hBs : B.IsSymm := isSymm_bSigmaInvSqrt σ
  have hBB : B * bSigma σ * B = 1 := bSigmaInvSqrt_mul_bSigma_mul σ hσ
  have hN : (B * X * B).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, hBs.eq, hX.eq, Matrix.mul_assoc]
  have hunit : IsUnit B := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := bSigma σ * B) ?_)
    rw [← Matrix.mul_assoc]
    exact hBB
  have hconj : ((1 + x) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) - B * X * B =
      star B * (((1 + x) • bSigma σ) - X) * B := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hBs.eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hBB]
  unfold matrixExcess
  rw [max_le_iff, and_iff_left hx, tsub_le_iff_right,
    lambdaMax_le_iff_of_nonneg hN (by linarith), add_comm x 1, hconj]
  exact hunit.posSemidef_star_left_conjugate_iff

end IsotropicDrift.Foundations
