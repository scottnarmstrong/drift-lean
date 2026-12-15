/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Cube
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.NewtonForms.CubePoissonForms

/-! # Local gradient bound for the cube Dirichlet solution

The paper, Section 15, “Poisson solutions”.
The scalar coefficient is bounded below by one half, so the measurable-subset
bound used in the paper has a constant depending only on the dimension.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Foundations.Strips

local notation "Q" => Extension.openCube

/-- The unnormalized gradient norm on a measurable subset of the cube is
bounded by its volume to the power `1/d` times the norm of the Poisson source.
Source: Section 15. -/
theorem exists_cube_poisson_gradient_subset_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R σ : ℝ}, 0 < R → 1 / 2 ≤ σ →
      ∀ {h : Vec d → ℝ}, MemLp h 2 (volumeOn (Q z (R / 2))) →
      ∀ φ : H10Function (Q z (R / 2)),
      (∀ ψ : H10Function (Q z (R / 2)),
        σ * (∫ x in Q z (R / 2), vecDot (φ.grad x) (ψ.grad x)) =
          ∫ x in Q z (R / 2), h x * ψ.toFun x) →
      ∀ E : Set (Vec d), MeasurableSet E → E ⊆ Q z (R / 2) →
        Real.sqrt (∫ x in E, vecNormSq (φ.grad x)) ≤
          C * (volume E).toReal ^ (1 / (d : ℝ)) *
            Real.sqrt (∫ x in Q z (R / 2), h x ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := NewtonForms.exists_cube_dirichlet_poisson_gradient_subset_bound d hd
  refine ⟨2 * C, mul_nonneg two_pos.le hC, fun z {R σ} hR hσ {h} hh φ hφ E hE hEU => ?_⟩
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  have hinv : σ⁻¹ ≤ 2 := (inv_le_comm₀ hσpos two_pos).mpr (by norm_num; exact hσ)
  refine (hbound z hR hσpos hh φ hφ E hE hEU).trans ?_
  calc
    _ ≤ C * (volume E).toReal ^ (1 / (d : ℝ)) *
          (2 * Real.sqrt (∫ x in Q z (R / 2), h x ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))
        (mul_nonneg hC (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    _ = _ := by ring

end IsotropicDrift.Foundations.Strips
