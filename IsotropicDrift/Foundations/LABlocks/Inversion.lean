/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.LABlocks.SigmaStar
public import Mathlib.Analysis.Matrix.Order
import IsotropicDrift.Foundations.LABlocks.Spectral
import IsotropicDrift.Foundations.LABlocks.Quadratic
import IsotropicDrift.Foundations.LABlocks.InvDominance
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# The inversion inequality of Lemma l.cg(c)

With `R (p, q) = (q, p)` and `B_σ^t = diag(σ^t 1, σ^{-t} 1)` (so `R B_σ^t R = B_σ^{-t}`):

* if `R X⁻¹ R ≤ X` for a positive definite `X` then `M := B_σ^{-1/2} X B_σ^{-1/2}`
  satisfies `R M⁻¹ R ≤ M`;
* if moreover `M ≤ (1 + x) 1` then `(1 + x)⁻¹ 1 ≤ M`, hence
  `(1 + x)⁻¹ B_σ ≤ X ≤ (1 + x) B_σ` (Section 6 and Section 3 of the source).
-/

public section

open scoped MatrixOrder
open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

theorem blockSwap_mul_self : (blockSwap : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) * blockSwap = 1 := by
  unfold blockSwap
  simp [fromBlocks_multiply]

theorem blockSwap_transpose :
    (blockSwap : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)ᵀ = blockSwap := by
  unfold blockSwap
  simp [fromBlocks_transpose]

theorem blockPow_mul {σ : ℝ} (hσ : 0 < σ) (t u : ℝ) :
    blockPow (d := d) σ t * blockPow σ u = blockPow σ (t + u) := by
  unfold blockPow
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_zero]
  rw [← Real.rpow_add hσ, ← Real.rpow_add hσ, neg_add, add_comm u t, add_comm (-u) (-t)]

theorem blockPow_zero {σ : ℝ} : blockPow (d := d) σ 0 = 1 := by
  unfold blockPow
  simp [fromBlocks_one]

theorem blockPow_transpose (σ t : ℝ) : (blockPow (d := d) σ t)ᵀ = blockPow σ t := by
  unfold blockPow
  simp [fromBlocks_transpose]

theorem blockSwap_mul_blockPow_mul_blockSwap (σ t : ℝ) :
    blockSwap * blockPow (d := d) σ t * blockSwap = blockPow σ (-t) := by
  unfold blockSwap blockPow
  simp [fromBlocks_multiply]

theorem blockPow_inv {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (blockPow (d := d) σ t)⁻¹ = blockPow σ (-t) := by
  apply Matrix.inv_eq_right_inv
  rw [blockPow_mul hσ, add_neg_cancel, blockPow_zero]

/-- Lemma l.cg(c), first part: `R X⁻¹ R ≤ X` implies `R M⁻¹ R ≤ M` for
`M = B_σ^{-1/2} X B_σ^{-1/2}`. -/
theorem blockSwap_inv_le_conj {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (h : blockSwap * X⁻¹ * blockSwap ≤ X) :
    blockSwap * (blockPow σ (-1 / 2) * X * blockPow σ (-1 / 2))⁻¹ * blockSwap ≤
      blockPow σ (-1 / 2) * X * blockPow σ (-1 / 2) := by
  set R : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := blockSwap with hR
  set B := blockPow (d := d) σ (-1 / 2) with hB
  have hRR : R * R = 1 := blockSwap_mul_self
  have hBinv : B⁻¹ = blockPow σ (1 / 2) := by
    rw [hB, blockPow_inv hσ]; norm_num
  have hRBR : R * blockPow σ (1 / 2) * R = B := by
    rw [hR, blockSwap_mul_blockPow_mul_blockSwap, hB]; norm_num
  have hBt : Bᵀ = B := blockPow_transpose _ _
  have hM : (B * X * B)⁻¹ = blockPow σ (1 / 2) * X⁻¹ * blockPow σ (1 / 2) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hBinv, Matrix.mul_assoc]
  have key : R * (B * X * B)⁻¹ * R = B * (R * X⁻¹ * R) * B := by
    rw [hM]
    calc R * (blockPow σ (1 / 2) * X⁻¹ * blockPow σ (1 / 2)) * R
        = (R * blockPow σ (1 / 2) * R) * (R * X⁻¹ * R) * (R * blockPow σ (1 / 2) * R) := by
          have e : ∀ Y : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ, R * (R * Y) = Y :=
            fun Y => by rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
          simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [hRBR]
  rw [key, Matrix.le_iff]
  have := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same B
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hBt] at this
  convert this using 1
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- Lemma l.cg(c), second part, in abstract form: if `R` is a symmetric involution,
`R M⁻¹ R ≤ M` and `M ≤ c 1`, then `c⁻¹ 1 ≤ M`. -/
theorem inv_smul_one_le_of_swap {n : Type*} [Fintype n] [DecidableEq n] {M R : Matrix n n ℝ}
    (hM : M.PosDef) (hRR : R * R = 1) (hRt : Rᵀ = R) (h : R * M⁻¹ * R ≤ M) {c : ℝ}
    (hc : M ≤ c • 1) : c⁻¹ • 1 ≤ M := by
  have h1 : c⁻¹ • (1 : Matrix n n ℝ) ≤ M⁻¹ := inv_smul_one_le_inv hM hc
  have h2 := (Matrix.le_iff.mp h1).conjTranspose_mul_mul_same R
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR] at h2
  refine le_trans ?_ h
  rw [Matrix.le_iff]
  exact h2

/-- Lemma l.cg(c) and Section 3: if `R X⁻¹ R ≤ X`, `X` is positive definite, and
`M = B_σ^{-1/2} X B_σ^{-1/2} ≤ (1 + x) 1`, then `(1 + x)⁻¹ B_σ ≤ X ≤ (1 + x) B_σ`. -/
theorem excess_two_sided {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hX : X.PosDef)
    (h : blockSwap * X⁻¹ * blockSwap ≤ X) {x : ℝ}
    (hM : blockPow σ (-1 / 2) * X * blockPow σ (-1 / 2) ≤ (1 + x) • 1) :
    (1 + x)⁻¹ • blockPow σ 1 ≤ X ∧ X ≤ (1 + x) • blockPow σ 1 := by
  set B := blockPow (d := d) σ (-1 / 2) with hB
  set B' := blockPow (d := d) σ (1 / 2) with hB'
  have hBt : Bᵀ = B := blockPow_transpose _ _
  have hB't : B'ᵀ = B' := blockPow_transpose _ _
  have hBB' : B * B' = 1 := by
    rw [hB, hB', blockPow_mul hσ]; norm_num [blockPow_zero]
  have hB'B : B' * B = 1 := by
    rw [hB, hB', blockPow_mul hσ]; norm_num [blockPow_zero]
  have hB'B' : B' * B' = blockPow σ 1 := by
    rw [hB', blockPow_mul hσ]; norm_num
  have hXM : X = B' * (B * X * B) * B' := by
    calc X = (B' * B) * X * (B * B') := by rw [hB'B, hBB', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdetB : IsUnit B := isUnit_iff_exists.mpr ⟨B', hBB', hB'B⟩
  have hMpd : (B * X * B).PosDef := by
    have := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := X) hdetB).mpr hX
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hBt] at this
  have hlow := inv_smul_one_le_of_swap hMpd (blockSwap_mul_self) blockSwap_transpose
    (blockSwap_inv_le_conj hσ h) hM
  have e1 : B' * (B * X * B - (1 + x)⁻¹ • 1) * B' = X - (1 + x)⁻¹ • blockPow σ 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hXM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hB'B']
  have e2 : B' * ((1 + x) • 1 - B * X * B) * B' = (1 + x) • blockPow σ 1 - X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hXM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hB'B']
  constructor
  · have := (Matrix.le_iff.mp hlow).conjTranspose_mul_mul_same B'
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB't, e1] at this
    exact Matrix.le_iff.mpr this
  · have := (Matrix.le_iff.mp hM).conjTranspose_mul_mul_same B'
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB't, e2] at this
    exact Matrix.le_iff.mpr this

/-- The same with the excess expressed through the largest eigenvalue: if `ℓ` is the largest
eigenvalue of `M = B_σ^{-1/2} X B_σ^{-1/2}` and `ℓ ≤ 1 + x` (that is, `[ℓ - 1]₊ ≤ x` for
`x ≥ 0`), then `(1 + x)⁻¹ B_σ ≤ X ≤ (1 + x) B_σ`. -/
theorem excess_two_sided_of_isLambdaMax {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hX : X.PosDef)
    (h : blockSwap * X⁻¹ * blockSwap ≤ X) {x ℓ : ℝ}
    (hℓ : IsLambdaMax (blockPow σ (-1 / 2) * X * blockPow σ (-1 / 2)) ℓ) (hx : ℓ ≤ 1 + x) :
    (1 + x)⁻¹ • blockPow σ 1 ≤ X ∧ X ≤ (1 + x) • blockPow σ 1 := by
  refine excess_two_sided hσ hX h (le_smul_one_of_dot_mulVec_le ?_ fun v => ?_)
  · have hBH : (blockPow (d := d) σ (-1 / 2))ᴴ = blockPow σ (-1 / 2) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact blockPow_transpose _ _
    have hXH : Xᴴ = X := hX.isHermitian.eq
    show (blockPow σ (-1 / 2) * X * blockPow σ (-1 / 2))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hBH, hXH, Matrix.mul_assoc]
  · have := hℓ.1 v
    have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    nlinarith [this, hv]

end IsotropicDrift.Foundations

end
