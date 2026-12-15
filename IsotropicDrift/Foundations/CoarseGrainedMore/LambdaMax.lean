/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import IsotropicDrift.Frozen.Defs.LambdaMax
import Mathlib.Algebra.Order.Star.Real

/-!
# The largest eigenvalue of a symmetric matrix

`lambdaMax M` (`IsotropicDrift.lambdaMax`) is the supremum of the real eigenvalues of `M`.  For a symmetric matrix on a nonempty index type it is the largest eigenvalue,
and `lambdaMax M ≤ t` holds iff `t • 1 - M` is positive semidefinite (Loewner order).
-/

@[expose] public section

open Matrix

namespace IsotropicDrift.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- If every eigenvalue is at most `t`, then `t • 1 - M` is positive semidefinite. -/
theorem posSemidef_smul_one_sub_of_eigenvalues_le (hM : M.IsHermitian) {t : ℝ}
    (ht : ∀ i, hM.eigenvalues i ≤ t) : ((t • (1 : Matrix ι ι ℝ)) - M).PosSemidef := by
  have h1 : (t • (1 : Matrix ι ι ℝ)) - M =
      (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i => t - hM.eigenvalues i) * star (hM.eigenvectorUnitary : Matrix ι ι ℝ) := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hd : (t • (1 : Matrix ι ι ℝ)) =
        (hM.eigenvectorUnitary : Matrix ι ι ℝ) * (t • (1 : Matrix ι ι ℝ)) *
          star (hM.eigenvectorUnitary : Matrix ι ι ℝ) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2]
    have hdiag : diagonal (fun i => t - hM.eigenvalues i) =
        (t • (1 : Matrix ι ι ℝ)) - diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hdiag, mul_sub, sub_mul, ← hd, ← hs]
  rw [h1]
  have := (Matrix.PosSemidef.diagonal (d := fun i => t - hM.eigenvalues i)
    (fun i => sub_nonneg.2 (ht i))).conjTranspose_mul_mul_same
      (star (hM.eigenvectorUnitary : Matrix ι ι ℝ))
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose] at this

/-- An eigenvalue of a matrix `M` with `t • 1 - M` positive semidefinite is at most `t`. -/
theorem le_of_mulVec_eq_smul {t : ℝ} (hpsd : ((t • (1 : Matrix ι ι ℝ)) - M).PosSemidef)
    {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (hμ : M *ᵥ v = μ • v) : μ ≤ t := by
  have h := hpsd.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hμ, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dotProduct_self_star_nonneg v) (by
    intro h0; exact hv (dotProduct_self_eq_zero.1 h0.symm))
  nlinarith

/-- Each spectral eigenvalue is an eigenvalue in the sense of `lambdaMax`. -/
theorem eigenvalue_mem (hM : M.IsHermitian) (i : ι) :
    hM.eigenvalues i ∈ {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec M v = μ • v} := by
  refine ⟨⇑(hM.eigenvectorBasis i), fun h0 => ?_, hM.mulVec_eigenvectorBasis i⟩
  have h1 := (hM.eigenvectorBasis).orthonormal.1 i
  have h2 : hM.eigenvectorBasis i = 0 := by
    ext j; exact congrFun h0 j
  rw [h2, norm_zero] at h1
  exact zero_ne_one h1

variable [Nonempty ι]

/-- The eigenvalue set of a symmetric matrix is bounded above by its largest spectral value. -/
theorem bddAbove_eigenvalueSet (hM : M.IsHermitian) :
    BddAbove {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec M v = μ • v} := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues, ?_⟩
  rintro μ ⟨v, hv, hμ⟩
  exact le_of_mulVec_eq_smul (posSemidef_smul_one_sub_of_eigenvalues_le hM
    fun i => Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)) hv hμ

/-- **`lambdaMax M ≤ t ↔ M ≤ t • 1`** for a symmetric matrix, in the Loewner order. -/
theorem lambdaMax_le_iff (hM : M.IsSymm) (t : ℝ) :
    lambdaMax M ≤ t ↔ ((t • (1 : Matrix ι ι ℝ)) - M).PosSemidef := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.2 hM
  constructor
  · intro h
    exact posSemidef_smul_one_sub_of_eigenvalues_le hH fun i =>
      (le_csSup (bddAbove_eigenvalueSet hH) (eigenvalue_mem hH i)).trans h
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact csSup_le ⟨_, eigenvalue_mem hH i⟩ fun μ ⟨v, hv, hμ⟩ => le_of_mulVec_eq_smul h hv hμ

/-- The supremum of the eigenvalues is attained: it is the largest eigenvalue. -/
theorem exists_eigenvector_lambdaMax (hM : M.IsSymm) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = lambdaMax M • v := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.2 hM
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) hH.eigenvalues
  have hle : lambdaMax M ≤ hH.eigenvalues j := by
    rw [lambdaMax_le_iff hM]
    exact posSemidef_smul_one_sub_of_eigenvalues_le hH fun k => hj ▸
      Finset.le_sup' hH.eigenvalues (Finset.mem_univ k)
  have hge : hH.eigenvalues j ≤ lambdaMax M :=
    le_csSup (bddAbove_eigenvalueSet hH) (eigenvalue_mem hH j)
  obtain ⟨v, hv, hMv⟩ := eigenvalue_mem hH j
  exact ⟨v, hv, by rw [le_antisymm hle hge]; exact hMv⟩

/-- Every eigenvalue is at most `lambdaMax M`, and `lambdaMax M` is one of them. -/
theorem isGreatest_eigenvalueSet (hM : M.IsSymm) :
    IsGreatest {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec M v = μ • v} (lambdaMax M) :=
  ⟨exists_eigenvector_lambdaMax hM, fun _ hμ =>
    le_csSup (bddAbove_eigenvalueSet (isHermitian_iff_isSymm.2 hM)) hμ⟩

/-- `lambdaMax` is the maximum of the spectral eigenvalues. -/
theorem lambdaMax_eq_sup' (hM : M.IsHermitian) :
    lambdaMax M = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := by
  refine le_antisymm ((lambdaMax_le_iff (isHermitian_iff_isSymm.1 hM) _).2
    (posSemidef_smul_one_sub_of_eigenvalues_le hM fun i =>
      Finset.le_sup' hM.eigenvalues (Finset.mem_univ i))) ?_
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) hM.eigenvalues
  rw [hj]
  exact le_csSup (bddAbove_eigenvalueSet hM) (eigenvalue_mem hM j)

end IsotropicDrift.Foundations
