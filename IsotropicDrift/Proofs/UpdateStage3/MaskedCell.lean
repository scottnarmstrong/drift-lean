/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.PDE.H10GradientMean

/-!
# Cells inside the mask: `u_{W,p} = p·y`, `𝐪 = σ p` (Section 11)

On a cell with `2W ⊆ 𝒫_n^-` the coefficient is `σ_n Id`, `u_{W,p} ≔ p·y`, `𝐪̂_{W,p} ≔ σ_n p`.
The constant field `σ p` is solenoidal on `2W`: `∫_{2W} σp·∇ψ = 0` for `ψ ∈ H¹₀(2W)`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- A constant field is solenoidal on a cube. -/
theorem stage3_const_solenoidal (xW : Vec d) {H : ℝ} (c : Vec d)
    (ψ : H10Function (cube xW (2 * H))) :
    ∫ x in cube xW (2 * H), vecDot c (ψ.grad x) = 0 := by
  have hW2c := IsotropicDrift.Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW (2 * H)
  have hW2top : volume (cube xW (2 * H)) < ⊤ := hW2c.isBoundedDomain.isBounded.measure_lt_top
  have hfin2 : IsFiniteMeasure (volume.restrict (cube xW (2 * H))) :=
    hW2c.isFiniteMeasure_volumeOn
  simp only [vecDot]
  rw [integral_finsetSum _ (fun i _ => (((ψ.gradMemL2 i).integrable (by norm_num)).const_mul
    (c i)))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have := PDE.H10Function.setIntegral_grad_eq_zero hW2top ψ i
  rw [this, mul_zero]

end IsotropicDrift.UpdateStage3
