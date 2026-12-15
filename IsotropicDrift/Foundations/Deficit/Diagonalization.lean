/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.LABlocks.Deficits
public import IsotropicDrift.Frozen.Defs.MatrixExcess
import IsotropicDrift.Foundations.CoarseGrainedMore.LambdaMax
import IsotropicDrift.Foundations.LABlocks.Quadratic
import Mathlib.Tactic.Ring

/-!
# Balanced deficits

The paper, Section 10 (`e.deficit`).
The columns of the orthogonal basis matrix are the normalized sums and differences
of matching coordinate vectors.
-/

public section

open Matrix
open scoped MatrixOrder

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The columns indexed by `inl i` and `inr i` are respectively
`(eᵢ, eᵢ)/√2` and `(eᵢ, -eᵢ)/√2`. -/
@[expose] noncomputable def balancedBasis (d : ℕ) : Mat2 d :=
  (Real.sqrt 2)⁻¹ • scalarBlocks 1 (-1) 1

private theorem inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem scalarBlocks_transpose (a b μ : ℝ) :
    (scalarBlocks (d := d) a b μ)ᵀ = scalarBlocks a b μ := by
  simp [scalarBlocks, fromBlocks_transpose]

/-- The basis in the manuscript (Section 10) is orthonormal. -/
theorem balancedBasis_transpose_mul (d : ℕ) :
    (balancedBasis d)ᵀ * balancedBasis d = 1 := by
  rw [balancedBasis, transpose_smul, scalarBlocks_transpose, smul_mul_smul,
    inv_sqrt_two_mul_self]
  simp only [scalarBlocks, fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← add_smul]
  norm_num [fromBlocks_smul, smul_smul, fromBlocks_one]

private theorem bSigmaInvSqrt_eq_blockPow {σ : ℝ} (hσ : 0 < σ) :
    bSigmaInvSqrt (d := d) σ = blockPow σ (-1 / 2) := by
  unfold bSigmaInvSqrt blockPow
  rw [Real.sqrt_eq_rpow]
  have he : (-1 / 2 : ℝ) = -(1 / 2) := by ring
  rw [he, neg_neg, Real.rpow_neg hσ.le]

private theorem scalarBlocks_sub_one (a b μ : ℝ) :
    scalarBlocks (d := d) a b μ - 1 = scalarBlocks (a - 1) (b - 1) μ := by
  rw [← fromBlocks_one]
  unfold scalarBlocks
  rw [sub_smul, sub_smul, one_smul]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

private theorem balancedBasis_conj_scalarBlocks (A B μ : ℝ) :
    (balancedBasis d)ᵀ * scalarBlocks A B μ * balancedBasis d =
      scalarBlocks ((A + B) / 2 + μ) ((A + B) / 2 - μ) ((A - B) / 2) := by
  rw [balancedBasis, transpose_smul, scalarBlocks_transpose, smul_mul_assoc, smul_mul_smul,
    inv_sqrt_two_mul_self]
  simp only [scalarBlocks, fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← add_smul, fromBlocks_smul, smul_smul]
  congr 2 <;> ring

/-- The normalized matrix minus the identity has the blocks from `e.deficit`
in the orthonormal basis `balancedBasis` (Section 10). -/
theorem balancedBasis_conj_normalized_sub_one {σ : ℝ} (hσ : 0 < σ) (a b μ : ℝ) :
    (balancedBasis d)ᵀ *
        (bSigmaInvSqrt σ * scalarBlocks a b μ * bSigmaInvSqrt σ - 1) * balancedBasis d =
      scalarBlocks (deficit a b μ σ 1) (deficit a b μ σ (-1)) (deficitT a b σ) := by
  rw [bSigmaInvSqrt_eq_blockPow hσ, blockPow_conj hσ, mul_sub, sub_mul, mul_one,
    balancedBasis_transpose_mul, balancedBasis_conj_scalarBlocks, scalarBlocks_sub_one]
  unfold deficit deficitT
  congr 1 <;> ring

private theorem isLambdaMax_lambdaMax {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) : IsLambdaMax M (lambdaMax M) := by
  refine ⟨?_, fun r hr => ?_⟩
  · exact dot_mulVec_le_of_le_smul_one (Matrix.le_iff.mpr
      ((lambdaMax_le_iff hM _).mp le_rfl))
  · rw [lambdaMax_le_iff hM]
    exact Matrix.le_iff.mp (le_smul_one_of_dot_mulVec_le
      (Matrix.isHermitian_iff_isSymm.mpr hM) hr)

/-- The determinant and excess bounds for the deficits (Section 10). -/
theorem balanced_deficits_matrixExcess (hd : 0 < d) {σ a b μ z : ℝ} (hσ : 0 < σ)
    (_hX : (scalarBlocks (d := d) a b μ).PosDef) (_hz : 0 ≤ z)
    (hM : (1 - z) • (1 : Mat2 d) ≤
      bSigmaInvSqrt σ * scalarBlocks a b μ * bSigmaInvSqrt σ) :
    deficitT a b σ ^ 2 ≤ (deficit a b μ σ 1 + z) * (deficit a b μ σ (-1) + z) ∧
      matrixExcess (scalarBlocks (d := d) a b μ) σ ≤
        max (deficit a b μ σ 1 + deficit a b μ σ (-1) + z) 0 := by
  rw [bSigmaInvSqrt_eq_blockPow hσ] at hM
  obtain ⟨ht, hbound⟩ := balanced_deficits hd hσ hM
  refine ⟨ht, ?_⟩
  have : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, hd⟩⟩
  unfold matrixExcess
  rw [bSigmaInvSqrt_eq_blockPow hσ, blockPow_conj hσ]
  apply max_le_max _ le_rfl
  apply hbound
  rw [blockPow_conj hσ]
  exact isLambdaMax_lambdaMax (scalarBlocks_transpose _ _ _)

end IsotropicDrift.Foundations

end
