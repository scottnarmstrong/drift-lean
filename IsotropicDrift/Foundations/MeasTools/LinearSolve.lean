/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability of finite-dimensional linear algebra

Borel measurability of the matrix inverse and of solutions of linear systems with measurable
entries, of limits of measurable approximations, and of the entries of a symmetric matrix whose
quadratic form is measurable (polarisation; Section 6).
-/

public section

open MeasureTheory Filter Topology Matrix

namespace IsotropicDrift.Foundations

variable {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]

/-- The determinant of a real matrix is a Borel function of the matrix. -/
theorem measurable_matrix_det : Measurable fun A : Matrix n n ℝ => A.det :=
  (continuous_id.matrix_det).measurable

/-- The (nonsingular) inverse of a real matrix is a Borel function of the matrix; it is the zero
matrix on singular matrices. -/
theorem measurable_matrix_inv : Measurable fun A : Matrix n n ℝ => A⁻¹ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have hEq : (fun A : Matrix n n ℝ => A⁻¹ i j) = fun A => (A.det)⁻¹ * A.adjugate i j := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hEq]
  exact measurable_matrix_det.inv.mul
    ((continuous_id.matrix_adjugate).matrix_elem i j).measurable

/-- The solution of a linear system with measurable matrix and load is measurable. -/
theorem measurable_linear_solve {M : α → Matrix n n ℝ} {b x : α → n → ℝ} (hM : Measurable M)
    (hb : Measurable b) (hdet : ∀ a, (M a).det ≠ 0) (hx : ∀ a, M a *ᵥ x a = b a) :
    Measurable x := by
  have hEq : x = fun a => (M a)⁻¹ *ᵥ b a := by
    funext a
    rw [← hx a, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit (hdet a)), one_mulVec]
  have hinv : Measurable fun a => (M a)⁻¹ := measurable_matrix_inv.comp hM
  rw [hEq]
  refine Measurable.of_eval fun i => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => hinv.eval_matrix.mul hb.eval

/-- A pointwise limit of measurable approximations (for instance Galerkin or Picard iterates) in a
metrisable space is measurable. -/
theorem measurable_limit_of_galerkin {H : Type*} [TopologicalSpace H]
    [TopologicalSpace.PseudoMetrizableSpace H] [MeasurableSpace H] [BorelSpace H]
    {x_n : ℕ → α → H} {x : α → H} (hx : ∀ n, Measurable (x_n n))
    (hlim : ∀ a, Tendsto (fun n => x_n n a) atTop (𝓝 (x a))) : Measurable x :=
  measurable_of_tendsto_metrizable hx (tendsto_pi_nhds.2 hlim)

/-- **Polarisation.** A family of symmetric matrices whose quadratic form is measurable at every
vector is measurable. -/
theorem measurable_matrix_of_quadraticForm {X : α → Matrix n n ℝ} (hsymm : ∀ a, (X a).IsSymm)
    (h : ∀ P : n → ℝ, Measurable fun a => P ⬝ᵥ X a *ᵥ P) : Measurable X := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have hEq : (fun a => X a i j) = fun a =>
      ((Pi.single i 1 + Pi.single j 1 : n → ℝ) ⬝ᵥ X a *ᵥ (Pi.single i 1 + Pi.single j 1)
        - (Pi.single i 1 : n → ℝ) ⬝ᵥ X a *ᵥ Pi.single i 1
        - (Pi.single j 1 : n → ℝ) ⬝ᵥ X a *ᵥ Pi.single j 1) / 2 := by
    funext a
    have hji : X a j i = X a i j := (hsymm a).apply i j
    simp only [mulVec_add, dotProduct_add, add_dotProduct, single_one_dotProduct,
      mulVec_single_one, col_apply, hji]
    ring
  rw [hEq]
  exact (((h _).sub (h _)).sub (h _)).div_const 2

end IsotropicDrift.Foundations
