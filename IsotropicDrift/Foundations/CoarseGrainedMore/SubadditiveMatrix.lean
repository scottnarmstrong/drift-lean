/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Subadditivity
public import Mathlib.LinearAlgebra.Matrix.PosDef
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion

/-!
# Subadditivity in the Loewner order

The paper, Lemma `l.cg`(b) (Section 6): the matrix form
`A(U; c) ≤ ∑ᵢ (|Uᵢ|/|U|) A(Uᵢ; c)`, i.e. the difference is positive semidefinite.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}
  {ι : Type*} {V : ι → Set (PDE.Vec d)}

/-- **Subadditivity** (`l.cg`(b)), matrix form: `∑ᵢ (|Uᵢ|/|U|) A(Uᵢ; c) - A(U; c)` is
positive semidefinite. -/
theorem coarseGrained_le_sum_posSemidef [Fintype ι] (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (h : EllipticOn U c μ M) (hVo : ∀ i, IsOpen (V i))
    (hVU : ∀ i, V i ⊆ U) (hdisj : Pairwise (Function.onFun Disjoint V))
    (hfull : volume (U \ ⋃ i, V i) = 0)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {B : ι → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (hB : ∀ i, IsCoarseGrained (V i) c (B i)) :
    ((∑ i, (volume.real (V i) / volume.real U) • B i) - A).PosSemidef := by
  have hsymm : ((∑ i, (volume.real (V i) / volume.real U) • B i) - A).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_sub, transpose_sum, hA.1.eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_smul, (hB i).1.eq]
  refine posSemidef_of_quadratic hsymm fun P => ?_
  have := coarseGrained_quadratic_le_sum hU hUb h hVo hVU hdisj hfull hA hB P
  rw [sub_mulVec, sum_mulVec, dotProduct_sub, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith only [this]

end IsotropicDrift.Foundations
