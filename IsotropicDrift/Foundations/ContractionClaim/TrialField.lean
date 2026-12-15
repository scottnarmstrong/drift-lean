/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.Weights
public import IsotropicDrift.Foundations.Deficit.EnergyGap
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.CoarseGrainedMore.BlockMeasurable
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Weighted adjoint field of a trial

The measurable weighted field in Section 10.
The formula uses the existing doubled coefficient matrix and is square
integrable for each spatially elliptic and bounded coefficient.
-/

public section

open MeasureTheory Matrix PDE
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.ContractionClaim

private theorem cgTheta_eq_lower {d : ℕ} (m : Mat d) (p q : Vec d) (i : Fin d) :
    cgTheta m p q i = (blockMatrix m *ᵥ Sum.elim p q) (Sum.inr i) := by
  rw [blockMatrix, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    neg_mulVec, ← mulVec_mulVec, cgTheta, mulVec_sub]
  exact congrFun (neg_add_eq_sub _ _).symm i

/-- Measurability of the weighted adjoint gradient as a function of the
coefficient and the two trial fields. -/
theorem measurable_weightedAdjointGradient {d : ℕ} {X : Type*} [MeasurableSpace X]
    {c : X → Mat d} {P Q : X → Vec d} (hc : Measurable c)
    (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun x => weightedAdjointGradient (c x) (P x) (Q x) := by
  have hS := CFC.measurable_sqrt.comp (measurable_symmPart.comp hc)
  have hB := measurable_blockMatrix.comp hc
  have hZ (j : Fin d ⊕ Fin d) : Measurable fun x => Sum.elim (P x) (Q x) j := by
    cases j with
    | inl j => exact (measurable_pi_apply j).comp hP
    | inr j => exact (measurable_pi_apply j).comp hQ
  have hθ (i : Fin d) : Measurable fun x => cgTheta (c x) (P x) (Q x) i := by
    simp only [cgTheta_eq_lower, mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => (hB.eval_matrix (i := Sum.inr i) (j := j)).mul (hZ j)
  apply measurable_pi_iff.mpr
  intro i
  simp only [weightedAdjointGradient, mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ =>
    (hS.eval_matrix (i := i) (j := j)).mul
      (((measurable_pi_apply j).comp hP).sub (hθ j) |>.const_mul _)

/-- Square integrability of the weighted adjoint gradient of an actual
square-integrable trial field on a qualitatively elliptic domain. -/
theorem memVectorL2On_weightedAdjointGradient {d : ℕ} {U : Set (Vec d)}
    {c : Vec d → Mat d} {μ M : ℝ} (hc : EllipticOn U c μ M)
    {P Q : Vec d → Vec d} (hP : MemVectorL2On U P) (hQ : MemVectorL2On U Q) :
    MemVectorL2On U (fun x => weightedAdjointGradient (c x) (P x) (Q x)) := by
  have hZ (j : Fin d ⊕ Fin d) :
      MemLp (fun x => Sum.elim (P x) (Q x) j) 2 (volume.restrict U) := by
    cases j with
    | inl j => exact hP j
    | inr j => exact hQ j
  have hθ (i : Fin d) : MemLp (fun x => cgTheta (c x) (P x) (Q x) i) 2 (volume.restrict U) := by
    simp only [cgTheta_eq_lower, mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (hc.memLp_blockMatrix (Sum.inr i) j).fun_mul (hZ j)
  exact memVectorL2On_sqrt_symmPart_mulVec hc (fun i =>
    ((hP i).sub (hθ i)).const_mul (1 / 2 : ℝ))

end IsotropicDrift.Foundations.ContractionClaim

end
