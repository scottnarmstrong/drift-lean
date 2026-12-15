/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Inversion inequality: the matrix part

The paper, Lemma `l.cg`(c), Section 6.  Let `R(p, q) = (q, p)`.
For a symmetric matrix `X` with nonnegative quadratic form (the coarse-grained matrix, or
its expectation) such that `|P · R P'|² ≤ (P · X P)(P' · X P')` for all `P, P'`, the
matrix `X` is positive definite and `X ≥ R X⁻¹ R`; hence for `σ > 0`,
`M = B_σ^{-1/2} X B_σ^{-1/2}` satisfies `M ≥ R M⁻¹ R`, and `λ_max(M) ≤ 1 + x` implies
`M ≥ (1 + x)⁻¹ 1`.

The hypothesis `0 ≤ P · X P` cannot be dropped: `X = -1` satisfies the displayed bound.
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The block swap `R(p, q) = (q, p)` as a matrix. -/
def cgSwap (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ).submatrix Sum.swap id

theorem cgSwap_mulVec (v : Fin d ⊕ Fin d → ℝ) : cgSwap d *ᵥ v = v ∘ Sum.swap := by
  ext α
  simp [cgSwap, mulVec, dotProduct, Matrix.one_apply]

theorem cgSwap_mul_mul (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    cgSwap d * M * cgSwap d = M.submatrix Sum.swap Sum.swap := by
  ext α β
  cases α <;> cases β <;> simp [cgSwap, Matrix.mul_apply, Matrix.one_apply]

theorem cgSwap_mul_self : cgSwap d * cgSwap d = 1 := by
  have := cgSwap_mul_mul (d := d) 1
  rw [Matrix.mul_one] at this
  rw [this]
  ext α β
  cases α <;> cases β <;> simp [Matrix.one_apply]

theorem isSymm_cgSwap : (cgSwap d).IsSymm := by
  unfold Matrix.IsSymm
  ext α β
  cases α <;> cases β <;> simp [cgSwap, Matrix.one_apply, eq_comm]

theorem bSigma_conj_cgSwap (σ : ℝ) :
    cgSwap d * bSigma σ * cgSwap d = bSigma σ⁻¹ := by
  rw [cgSwap_mul_mul]
  unfold bSigma
  rw [fromBlocks_submatrix_sum_swap_sum_swap]
  simp

section Quadratic

variable {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}

/-- Positive semidefiniteness from the quadratic form. -/
theorem posSemidef_of_quadratic {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (h : ∀ P : ι → ℝ, 0 ≤ P ⬝ᵥ (M *ᵥ P)) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 hM) fun P => by
    simpa using h P

theorem quadratic_of_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (P : ι → ℝ) : 0 ≤ P ⬝ᵥ (M *ᵥ P) := by
  simpa using hM.dotProduct_mulVec_nonneg P

/-- The hypothesis `|P · R P'|² ≤ (P · X P)(P' · X P')`. -/
def SwapBound (X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Prop :=
  ∀ P P' : Fin d ⊕ Fin d → ℝ,
    (P ⬝ᵥ (cgSwap d *ᵥ P')) ^ 2 ≤ (P ⬝ᵥ (X *ᵥ P)) * (P' ⬝ᵥ (X *ᵥ P'))

/-- **`X` is positive definite.** -/
theorem SwapBound.posDef (hb : SwapBound X) (hX : X.IsSymm)
    (hpsd : ∀ P, 0 ≤ P ⬝ᵥ (X *ᵥ P)) : X.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 hX) fun P hP => ?_
  rw [star_trivial]
  refine lt_of_le_of_ne (hpsd P) fun h0 => hP ?_
  have h := hb P (cgSwap d *ᵥ P)
  rw [cgSwap_mulVec, cgSwap_mulVec] at h
  have hsw : (P ∘ Sum.swap) ∘ Sum.swap = P := by
    funext α; cases α <;> rfl
  rw [hsw, ← h0, zero_mul] at h
  have h2 : P ⬝ᵥ P = 0 := by
    have : (P ⬝ᵥ P) ^ 2 ≤ 0 := h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  exact dotProduct_self_eq_zero.1 h2

/-- `R X⁻¹ R` is symmetric when `X` is positive definite. -/
theorem isSymm_swap_inv_swap (hX : X.PosDef) : (cgSwap d * X⁻¹ * cgSwap d).IsSymm := by
  have h : (cgSwap d * X⁻¹ * cgSwap d).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul (cgSwap d) hX.inv.isHermitian
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_cgSwap.eq] at this
  exact isHermitian_iff_isSymm.1 h

/-- **`R X⁻¹ R ≤ X`** in the Loewner order. -/
theorem SwapBound.swap_inv_le (hb : SwapBound X) (hX : X.PosDef) :
    (X - cgSwap d * X⁻¹ * cgSwap d).PosSemidef := by
  have hsymm : (X - cgSwap d * X⁻¹ * cgSwap d).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_sub, (isSymm_swap_inv_swap hX).eq]
    congr 1
    exact (isHermitian_iff_isSymm.1 hX.isHermitian).eq
  refine posSemidef_of_quadratic hsymm fun P => ?_
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).1 hX.isUnit
  set P' : Fin d ⊕ Fin d → ℝ := X⁻¹ *ᵥ (cgSwap d *ᵥ P) with hP'
  have hAP' : X *ᵥ P' = cgSwap d *ᵥ P := by
    rw [hP', mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  set y : ℝ := P ⬝ᵥ (cgSwap d *ᵥ P') with hy
  have hy' : y = (cgSwap d *ᵥ P) ⬝ᵥ P' := by
    rw [hy, cgSwap_mulVec, cgSwap_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.swap_inl, Sum.swap_inr]
    exact add_comm _ _
  have hquad : P' ⬝ᵥ (X *ᵥ P') = y := by
    rw [hAP', hy', dotProduct_comm]
  have hy0 : 0 ≤ y := by
    rw [← hquad]
    simpa using hX.posSemidef.dotProduct_mulVec_nonneg P'
  have hle := hb P P'
  rw [hquad] at hle
  have hmul : (cgSwap d * X⁻¹ * cgSwap d) *ᵥ P = cgSwap d *ᵥ P' := by
    rw [hP', ← mulVec_mulVec, ← mulVec_mulVec]
  have hmain : y ≤ P ⬝ᵥ (X *ᵥ P) := by
    rcases hy0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hX.posSemidef.dotProduct_mulVec_nonneg P
    · refine le_of_mul_le_mul_right ?_ h0
      nlinarith only [hle]
  rw [sub_mulVec, dotProduct_sub, hmul]
  linarith only [hmain]

end Quadratic

end IsotropicDrift.Foundations
