/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
public import IsotropicDrift.Foundations.CoarseGrainedMore.LambdaMax
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Inversion inequality after conjugation by `B_σ^{-1/2}`

The paper, Lemma `l.cg`(c) (Section 6): with
`M = B_σ^{-1/2} X B_σ^{-1/2}`, `M ≥ R M⁻¹ R`, and `λ_max(M) ≤ 1 + x` gives `M ≥ (1 + x)⁻¹ 1`.
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

section InvBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- If `M` is positive definite with `λ_max(M) ≤ t`, then `M⁻¹ ≥ t⁻¹ 1`. -/
theorem posSemidef_inv_sub_inv_smul_one (hM : M.PosDef) {t : ℝ}
    (hlam : lambdaMax M ≤ t) : (M⁻¹ - t⁻¹ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact posSemidef_of_quadratic (by ext i; exact isEmptyElim i) fun P => by
      have : P = 0 := Subsingleton.elim _ _
      simp [this]
  | inr h =>
  have hH : M.IsHermitian := hM.isHermitian
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i => hM.eigenvalues_pos i
  have hle : ∀ i, hH.eigenvalues i ≤ t := fun i =>
    ((le_csSup (bddAbove_eigenvalueSet hH) (eigenvalue_mem hH i)).trans hlam)
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hs : M = U * diagonal hH.eigenvalues * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have hinv : M⁻¹ = U * diagonal (fun i => (hH.eigenvalues i)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * (U * diagonal (fun i => (hH.eigenvalues i)⁻¹) * star U)
        = (U * diagonal hH.eigenvalues * star U) *
            (U * diagonal (fun i => (hH.eigenvalues i)⁻¹) * star U) :=
          congrArg (· * (U * diagonal (fun i => (hH.eigenvalues i)⁻¹) * star U)) hs
      _ = U * (diagonal hH.eigenvalues * (star U * U) * diagonal (fun i => (hH.eigenvalues i)⁻¹)) *
            star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUU', Matrix.mul_one, diagonal_mul_diagonal]
          have : (fun i => hH.eigenvalues i * (hH.eigenvalues i)⁻¹) = fun _ => (1 : ℝ) :=
            funext fun i => mul_inv_cancel₀ (hpos i).ne'
          rw [this, diagonal_one, Matrix.mul_one, hUU]
  have hdiff : M⁻¹ - t⁻¹ • (1 : Matrix ι ι ℝ) =
      U * diagonal (fun i => (hH.eigenvalues i)⁻¹ - t⁻¹) * star U := by
    have hd : t⁻¹ • (1 : Matrix ι ι ℝ) = U * (t⁻¹ • (1 : Matrix ι ι ℝ)) * star U := by
      rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hUU]
    have hdiag : diagonal (fun i => (hH.eigenvalues i)⁻¹ - t⁻¹) =
        diagonal (fun i => (hH.eigenvalues i)⁻¹) - t⁻¹ • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hinv, hdiag, Matrix.mul_sub, Matrix.sub_mul, ← hd]
  rw [hdiff]
  have h := (Matrix.PosSemidef.diagonal (d := fun i => (hH.eigenvalues i)⁻¹ - t⁻¹)
    (fun i => sub_nonneg.2 (inv_anti₀ (hpos i) (hle i)))).conjTranspose_mul_mul_same (star U)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    ← Matrix.star_eq_conjTranspose] at h
  exact h

end InvBound

/-- `B_σ^{1/2} = diag(σ^{1/2} Id, σ^{-1/2} Id)`. -/
noncomputable def bSigmaSqrt (σ : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (Real.sqrt σ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
    ((Real.sqrt σ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem bSigmaInvSqrt_mul_bSigmaSqrt {σ : ℝ} (hσ : 0 < σ) :
    bSigmaInvSqrt (d := d) σ * bSigmaSqrt σ = 1 := by
  have h0 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  unfold bSigmaInvSqrt bSigmaSqrt
  rw [fromBlocks_multiply]
  simp [h0, fromBlocks_one]

theorem bSigmaSqrt_mul_bSigmaInvSqrt {σ : ℝ} (hσ : 0 < σ) :
    bSigmaSqrt (d := d) σ * bSigmaInvSqrt σ = 1 := by
  have h0 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  unfold bSigmaInvSqrt bSigmaSqrt
  rw [fromBlocks_multiply]
  simp [h0, fromBlocks_one]

theorem cgSwap_conj_bSigmaSqrt (σ : ℝ) :
    cgSwap d * bSigmaSqrt σ * cgSwap d = bSigmaInvSqrt σ := by
  rw [cgSwap_mul_mul]
  unfold bSigmaSqrt bSigmaInvSqrt
  rw [fromBlocks_submatrix_sum_swap_sum_swap]

theorem isUnit_bSigmaInvSqrt {σ : ℝ} (hσ : 0 < σ) : IsUnit (bSigmaInvSqrt (d := d) σ) :=
  (Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.isUnit_det_of_right_inverse (bSigmaInvSqrt_mul_bSigmaSqrt hσ))

theorem conj_mul_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : R * R = 1) (P Q S : Matrix ι ι ℝ) :
    R * (P * Q * S) * R = (R * P * R) * (R * Q * R) * (R * S * R) := by
  calc R * (P * Q * S) * R = R * P * (R * R) * Q * (R * R) * S * R := by
        rw [hR]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

variable {X : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}

/-- `B_σ^{-1/2} X B_σ^{-1/2}` is positive definite and satisfies `M ≥ R M⁻¹ R`. -/
theorem SwapBound.conj_swap_inv_le (hb : SwapBound X) (hX : X.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ).PosDef ∧
      ((bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) -
        cgSwap d * (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ)⁻¹ * cgSwap d).PosSemidef := by
  set B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := bSigmaInvSqrt σ with hB
  set C : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := bSigmaSqrt σ with hC
  have hBs : B.IsSymm := isSymm_bSigmaInvSqrt σ
  have hBC : B * C = 1 := bSigmaInvSqrt_mul_bSigmaSqrt hσ
  have hCB : C * B = 1 := bSigmaSqrt_mul_bSigmaInvSqrt hσ
  have hstar : star B = B := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hBs.eq]
  have hM : (B * X * B).PosDef := by
    have := (isUnit_bSigmaInvSqrt hσ).posDef_star_left_conjugate_iff (x := X)
    rw [← hB, hstar] at this
    exact this.2 hX
  refine ⟨hM, ?_⟩
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).1 hX.isUnit
  have hinv : (B * X * B)⁻¹ = C * X⁻¹ * C := by
    refine Matrix.inv_eq_right_inv ?_
    calc B * X * B * (C * X⁻¹ * C) = B * X * (B * C) * X⁻¹ * C := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hBC, Matrix.mul_one, Matrix.mul_assoc B X, mul_nonsing_inv _ hdet, Matrix.mul_one, hBC]
  have hRC : cgSwap d * C * cgSwap d = B := cgSwap_conj_bSigmaSqrt σ
  have hR : cgSwap d * cgSwap d = 1 := cgSwap_mul_self
  have hrw : cgSwap d * (B * X * B)⁻¹ * cgSwap d = B * (cgSwap d * X⁻¹ * cgSwap d) * B := by
    rw [hinv, ← hRC]
    exact conj_mul_conj hR C X⁻¹ C
  have hdiff : B * X * B - cgSwap d * (B * X * B)⁻¹ * cgSwap d =
      star B * (X - cgSwap d * X⁻¹ * cgSwap d) * B := by
    rw [hrw, hstar, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  have := (hb.swap_inv_le hX).conjTranspose_mul_mul_same B
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hBs.eq] at this
  rw [hstar]
  exact this

/-- **`λ_max(M) ≤ 1 + x` implies `M ≥ (1 + x)⁻¹ 1`** (`l.cg`(c)), for `M = B_σ^{-1/2} X B_σ^{-1/2}`. -/
theorem SwapBound.conj_ge_inv_smul_one (hb : SwapBound X) (hX : X.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {x : ℝ} (hlam : lambdaMax (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) ≤ 1 + x) :
    ((bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) -
      (1 + x)⁻¹ • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).PosSemidef := by
  obtain ⟨hM, hle⟩ := hb.conj_swap_inv_le hX hσ
  set M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := bSigmaInvSqrt σ * X * bSigmaInvSqrt σ
  have h1 := posSemidef_inv_sub_inv_smul_one hM hlam
  have h2 := h1.conjTranspose_mul_mul_same (cgSwap d)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_cgSwap.eq, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, cgSwap_mul_self] at h2
  have h3 := hle.add h2
  convert h3 using 1
  abel

/-- The same, from `𝓔(X; σ) ≤ x`. -/
theorem SwapBound.conj_ge_inv_smul_one_of_excess (hb : SwapBound X) (hX : X.PosDef) {σ : ℝ}
    (hσ : 0 < σ) {x : ℝ} (hex : matrixExcess X σ ≤ x) :
    ((bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) -
      (1 + x)⁻¹ • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).PosSemidef :=
  hb.conj_ge_inv_smul_one hX hσ (by
    have := (max_le_iff.1 hex).1
    linarith only [this])

end IsotropicDrift.Foundations
