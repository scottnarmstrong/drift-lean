/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The variational definition of the coarse-grained matrix

The paper, Definition `d.cg` (Section 6).  This file records the
pointwise block matrix `A_c`, the set of energies of admissible fields, and the
property `IsCoarseGrained U c A` which characterises `A(U; c)`.  A symmetric matrix
with that property is unique; existence is proved in `ExistsUnique`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- The pointwise `2d × 2d` block matrix associated with a coefficient matrix `c`. -/
noncomputable def blockMatrix (c : PDE.Mat d) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (PDE.symmPart c +
      (PDE.skewPart c).transpose * (PDE.symmPart c)⁻¹ * PDE.skewPart c)
    (-((PDE.skewPart c).transpose * (PDE.symmPart c)⁻¹))
    (-((PDE.symmPart c)⁻¹ * PDE.skewPart c))
    (PDE.symmPart c)⁻¹

/-- Square integrable fields on `U` which are orthogonal to every `H¹(U)` gradient:
the space of solenoidal fields with vanishing normal trace. -/
def IsSolenoidalZero (U : Set (PDE.Vec d)) (g : PDE.Vec d → PDE.Vec d) : Prop :=
  (∀ i : Fin d, MemLp (fun x => g x i) 2 (volume.restrict U)) ∧
    ∀ ψ : PDE.H1Function U, ∫ x in U, PDE.vecDot (g x) (ψ.grad x) = 0

/-- The averaged energies of the fields in `(p, q) + ∇H¹₀(U) × L²_sol,0(U)`. -/
def cgEnergies (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (p q : PDE.Vec d) : Set ℝ :=
  {e : ℝ | ∃ φ : PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d,
    IsSolenoidalZero U g ∧
      e = ⨍ x in U, (1 / 2 : ℝ) *
        dotProduct (Sum.elim (p + φ.grad x) (q + g x))
          (Matrix.mulVec (blockMatrix (c x)) (Sum.elim (p + φ.grad x) (q + g x)))}

/-- `A` is a coarse-grained matrix of `c` on `U`. -/
def IsCoarseGrained (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d)
    (A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Prop :=
  A.IsSymm ∧ ∀ p q : PDE.Vec d,
    IsLeast (cgEnergies U c p q)
      ((1 / 2 : ℝ) * dotProduct (Sum.elim p q) (Matrix.mulVec A (Sum.elim p q)))

/-- Two symmetric real matrices with the same quadratic form are equal. -/
theorem eq_of_isSymm_of_quadratic_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  have expand : ∀ (M : Matrix ι ι ℝ) (i j : ι),
      (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        M i i + M i j + M j i + M j j := by
    intro M i j
    simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one,
      single_one_dotProduct, col_apply]
    ring
  have diag : ∀ (M : Matrix ι ι ℝ) (i : ι),
      Pi.single i 1 ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
    intro M i
    simp only [mulVec_single_one, single_one_dotProduct, col_apply]
  ext i j
  have hij := h (Pi.single i 1 + Pi.single j 1)
  have hii := h (Pi.single i 1)
  have hjj := h (Pi.single j 1)
  rw [expand, expand] at hij
  rw [diag, diag] at hii hjj
  have h1 : A j i = A i j := hA.apply i j
  have h2 : B j i = B i j := hB.apply i j
  linarith

/-- A coarse-grained matrix is unique. -/
theorem IsCoarseGrained.unique {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    {A B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : IsCoarseGrained U c A) (hB : IsCoarseGrained U c B) : A = B := by
  refine eq_of_isSymm_of_quadratic_eq hA.1 hB.1 fun v => ?_
  have h := (hA.2 (v ∘ Sum.inl) (v ∘ Sum.inr)).unique (hB.2 (v ∘ Sum.inl) (v ∘ Sum.inr))
  rw [Sum.elim_comp_inl_inr] at h
  linarith

end IsotropicDrift.Foundations
