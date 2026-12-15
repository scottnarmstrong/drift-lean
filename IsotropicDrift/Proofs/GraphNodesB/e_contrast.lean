/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
import IsotropicDrift.Foundations.Params.Contrast
import IsotropicDrift.Foundations.SobolevAdapt.Ellipticity
import IsotropicDrift.Proofs.GraphNodes.e_contrast

/-!
# Graph node `e.contrast`, the bound on `a` itself

Section 3: by `e.ellipticity.sk` with `Λ ≤ 1 + c₀`,
`|a - Id| ≤ 2 c₀^{1/2} ≤ c_eff / 4` almost everywhere.  The bound `|a_n - Id| ≤ c_eff` off the
removed set, from (H3), is `GraphNodes.graphNode_contrast`.
-/

public section

open MeasureTheory PDE Matrix

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- **`e.contrast`**, first display (Section 3): on a realization with
`Λ ≤ 1 + c₀`, `|a - Id| ≤ 2 c₀^{1/2}` almost everywhere, and `2 c₀^{1/2} ≤ c_eff/4`. -/
theorem graphNodeB_e_contrast_realization (K : DimensionalConstants d) {Lam : ℝ}
    (hLam1 : 1 ≤ Lam) (hLam : Lam ≤ 1 + K.c0) {ω : Realization d}
    (hω : InRealizationSpace Lam ω) :
    (∀ᵐ x ∂(volume : Measure (Vec d)),
        Foundations.MatOpNormLE (ω.a x - 1) (2 * Real.sqrt K.c0)) ∧
      2 * Real.sqrt K.c0 ≤ K.cEff / 4 := by
  refine ⟨?_, GraphNodes.graphNode_two_sqrt_c0_le K⟩
  filter_upwards [hω.2.1] with x hx
  have hell : IsEllipticMatrix 1 Lam (ω.a x) :=
    ⟨one_pos, hLam1, fun ξ => by rw [one_mul]; exact (hx ξ).1, fun ξ => (hx ξ).2⟩
  have hman :=
    (Foundations.SobolevAdapt.isManuscriptEllipticMatrix_iff one_pos hLam1).mpr hell
  refine K.norm_sub_one_le_of_contrast hLam ?_ ?_
  · rw [Matrix.le_iff]
    have h := hman.1
    rwa [one_smul] at h
  · rw [Matrix.le_iff]
    exact hman.2

end IsotropicDrift.GraphNodesB

end
