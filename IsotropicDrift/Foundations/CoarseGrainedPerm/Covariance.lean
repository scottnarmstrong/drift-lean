/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedPerm.Transport
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import Homogenization.Geometry.SignedPermutation
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# Orthogonal and signed-permutation covariance of the coarse-grained matrix

The paper, Definition `d.cg` with `A4` (Sections 3 and 10): for orthogonal `R`
(in particular a signed permutation matrix), `A(Rᵗ U; Rᵗ c(R ·) R) = diag(Rᵗ,Rᵗ) A(U; c) diag(R,R)`.
-/

@[expose] public section

open Matrix PDE

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (Vec d)} {c : Vec d → Matrix (Fin d) (Fin d) ℝ}
  {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}

private theorem diagBlock_mulVec_elim (R : Matrix (Fin d) (Fin d) ℝ) (p q : Vec d) :
    diagBlock R *ᵥ Sum.elim p q = Sum.elim (R *ᵥ p) (R *ᵥ q) := by
  simp [diagBlock, Matrix.fromBlocks_mulVec]

/-- **Orthogonal covariance** of the coarse-grained matrix. -/
theorem IsCoarseGrained.orthogonal (hA : IsCoarseGrained U c A) (hR : Rᵀ * R = 1) :
    IsCoarseGrained ((fun x => Rᵀ *ᵥ x) '' U) (fun x => Rᵀ * c (R *ᵥ x) * R)
      (diagBlock Rᵀ * A * diagBlock R) := by
  refine ⟨?_, fun p q => ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, diagBlock_transpose, hA.1.eq,
      diagBlock_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [cgEnergies_orth hR]
    have h := hA.2 (R *ᵥ p) (R *ᵥ q)
    convert h using 2
    have e1 : (diagBlock Rᵀ * A * diagBlock R) *ᵥ Sum.elim p q =
        diagBlock Rᵀ *ᵥ (A *ᵥ (diagBlock R *ᵥ Sum.elim p q)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [← diagBlock_mulVec_elim, e1, ← diagBlock_transpose R, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]

/-- A signed permutation matrix is orthogonal. -/
theorem signedPermutation_transpose_mul_self (hR : Homogenization.IsSignedPermutationMatrix R) :
    Rᵀ * R = 1 := hR.transpose_mul_self

/-- **Signed-permutation covariance** of the coarse-grained matrix: `A(R⁻¹ U; Rᵗ c(R ·) R) =
diag(Rᵗ, Rᵗ) A(U; c) diag(R, R)` (`R⁻¹ U = Rᵗ U`). -/
theorem IsCoarseGrained.signedPermutation (hA : IsCoarseGrained U c A)
    (hR : Homogenization.IsSignedPermutationMatrix R) :
    IsCoarseGrained ((fun x => Rᵀ *ᵥ x) '' U) (fun x => Rᵀ * c (R *ᵥ x) * R)
      (diagBlock Rᵀ * A * diagBlock R) :=
  hA.orthogonal (signedPermutation_transpose_mul_self hR)

/-- The same for `IsCoarseGrainedMatrix`. -/
theorem isCoarseGrainedMatrix_signedPermutation
    (hA : IsotropicDrift.IsCoarseGrainedMatrix U c A)
    (hR : Homogenization.IsSignedPermutationMatrix R) :
    IsotropicDrift.IsCoarseGrainedMatrix ((fun x => PDE.matVecMul R.transpose x) '' U)
      (fun x => R.transpose * c (PDE.matVecMul R x) * R)
      (Matrix.fromBlocks R.transpose 0 0 R.transpose * A * Matrix.fromBlocks R 0 0 R) :=
  (isCoarseGrainedMatrix_iff_isCoarseGrained _).2
    (((isCoarseGrainedMatrix_iff_isCoarseGrained _).1 hA).signedPermutation hR)

end IsotropicDrift.Foundations
