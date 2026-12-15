/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Foundations.MeasTools.LinearSolve
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Measurability of the pointwise block matrix

`m ↦ blockMatrix m` is a Borel function of the coefficient matrix `m` (the inverse of the
symmetric part is Borel by `measurable_matrix_inv`).  Used for the measurability of the entries
of `A(U; c)` in the random coefficient field.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

theorem measurable_symmPart : Measurable (PDE.symmPart : PDE.Mat d → PDE.Mat d) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [PDE.symmPart]
  exact (((continuous_id.matrix_elem i j).measurable).add
    ((continuous_id.matrix_elem j i).measurable)).div_const 2

theorem measurable_skewPart : Measurable (PDE.skewPart : PDE.Mat d → PDE.Mat d) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [PDE.skewPart]
  exact (((continuous_id.matrix_elem i j).measurable).sub
    ((continuous_id.matrix_elem j i).measurable)).div_const 2

theorem measurable_blockMatrix :
    Measurable (blockMatrix : PDE.Mat d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
  have hs := measurable_symmPart (d := d)
  have hk := measurable_skewPart (d := d)
  have hi : Measurable fun m : PDE.Mat d => (PDE.symmPart m)⁻¹ :=
    measurable_matrix_inv.comp hs
  have hkt : Measurable fun m : PDE.Mat d => (PDE.skewPart m)ᵀ :=
    (continuous_id.matrix_transpose).measurable.comp hk
  have hmul : ∀ {f g : PDE.Mat d → PDE.Mat d}, Measurable f → Measurable g →
      Measurable fun m => f m * g m := by
    intro f g hf hg
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (hf.eval_matrix (i := i) (j := k)).mul (hg.eval_matrix (i := k) (j := j))
  have hadd : ∀ {f g : PDE.Mat d → PDE.Mat d}, Measurable f → Measurable g →
      Measurable fun m => f m + g m := by
    intro f g hf hg
    refine Measurable.of_eval_matrix _ fun i j => ?_
    exact (hf.eval_matrix (i := i) (j := j)).add (hg.eval_matrix (i := i) (j := j))
  have hneg : ∀ {f : PDE.Mat d → PDE.Mat d}, Measurable f → Measurable fun m => -f m := by
    intro f hf
    refine Measurable.of_eval_matrix _ fun i j => ?_
    exact (hf.eval_matrix (i := i) (j := j)).neg
  have h11 : Measurable fun m : PDE.Mat d => PDE.symmPart m +
      (PDE.skewPart m)ᵀ * (PDE.symmPart m)⁻¹ * PDE.skewPart m :=
    hadd hs (hmul (hmul hkt hi) hk)
  have h12 : Measurable fun m : PDE.Mat d => -((PDE.skewPart m)ᵀ * (PDE.symmPart m)⁻¹) :=
    hneg (hmul hkt hi)
  have h21 : Measurable fun m : PDE.Mat d => -((PDE.symmPart m)⁻¹ * PDE.skewPart m) :=
    hneg (hmul hi hk)
  unfold blockMatrix
  refine Measurable.of_eval_matrix _ fun α β => ?_
  cases α <;> cases β
  · simpa using h11.eval_matrix
  · simpa using h12.eval_matrix
  · simpa using h21.eval_matrix
  · simpa using hi.eval_matrix

end IsotropicDrift.Foundations
