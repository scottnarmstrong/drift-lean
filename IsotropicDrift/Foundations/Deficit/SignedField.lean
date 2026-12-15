/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.FieldResponse
public import IsotropicDrift.Foundations.CoarseGrained.Transpose
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedEquivariance
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Coefficients and expected energies for either sign

The transposition in Section 10 preserves the symmetric part of the
coefficient and flips the off-diagonal blocks of the doubled coarse-grained matrix.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

/-- Transposition preserves qualitative coercivity and boundedness. -/
theorem EllipticOn.transpose (h : EllipticOn U c μ M) :
    EllipticOn U (fun x => (c x)ᵀ) μ ((d : ℝ) * ((d : ℝ) * M)) := by
  refine ⟨continuous_id.matrix_transpose.comp_aestronglyMeasurable h.aestronglyMeasurable,
    h.pos, ?_, ?_⟩
  · filter_upwards [h.bound] with x hx
    intro ξ
    have hentry := abs_apply_le_of_norm_matVecMul_le hx
    have hcoord (i : Fin d) :
        |PDE.matVecMul (c x)ᵀ ξ i| ≤ (d : ℝ) * (M * PDE.vecEuclideanNorm ξ) := by
      change |∑ j, (c x) j i * ξ j| ≤ _
      calc
        _ ≤ ∑ j, |(c x) j i * ξ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, M * PDE.vecEuclideanNorm ξ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hentry j i) (PDE.abs_apply_le_vecEuclideanNorm ξ j)
            (abs_nonneg _) ((abs_nonneg _).trans (hentry j i))
        _ = _ := by simp
    calc
      _ ≤ ∑ i, |PDE.matVecMul (c x)ᵀ ξ i| := PDE.vecEuclideanNorm_le_sum_abs _
      _ ≤ ∑ _i : Fin d, (d : ℝ) * (M * PDE.vecEuclideanNorm ξ) :=
        Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by simp [mul_assoc]
  · filter_upwards [h.elliptic] with x hx
    simpa only [symmPart_transpose_eq] using hx

/-- `c^ι` in Section 10, with a Boolean selecting the transposed coefficient. -/
@[expose] def deficitCoefficient (transposed : Bool) (c : PDE.Vec d → PDE.Mat d) :
    PDE.Vec d → PDE.Mat d :=
  if transposed then fun x => (c x)ᵀ else c

/-- The sign `ι` associated to the choice of transpose in Section 10. -/
@[expose] def deficitSign (transposed : Bool) : ℝ := if transposed then -1 else 1

theorem symmPart_deficitCoefficient (transposed : Bool) (c : PDE.Vec d → PDE.Mat d)
    (x : PDE.Vec d) :
    PDE.symmPart (deficitCoefficient transposed c x) = PDE.symmPart (c x) := by
  cases transposed <;> simp [deficitCoefficient, symmPart_transpose_eq]

theorem EllipticOn.deficitCoefficient (h : EllipticOn U c μ M) (transposed : Bool) :
    ∃ M', EllipticOn U (deficitCoefficient transposed c) μ M' := by
  cases transposed
  · exact ⟨M, h⟩
  · exact ⟨_, h.transpose⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {A : Ω → Mat2 d}

private theorem cgReflection_mul_scalarBlocks_mul (a b m : ℝ) :
    cgReflection d * scalarBlocks a b m * cgReflection d = scalarBlocks a b (-m) := by
  simp [cgReflection, scalarBlocks, fromBlocks_multiply, neg_smul]

/-- Both choices of coefficient have a coarse-grained matrix with integrable entries, and the
diagonal entries of its mean are unchanged while the off-diagonal scalar acquires the sign. -/
theorem exists_deficitCoefficient_matrix
    {a b m : ℝ} {c : Ω → PDE.Vec d → PDE.Mat d}
    (hA : ∀ ω, IsCoarseGrained U (c ω) (A ω))
    (hint : ∀ i j, Integrable (fun ω => A ω i j) ν)
    (hmean : expectedMatrix A ν = scalarBlocks a b m) (transposed : Bool) :
    ∃ Aι : Ω → Mat2 d, (∀ ω, IsCoarseGrained U (deficitCoefficient transposed (c ω)) (Aι ω)) ∧
      (∀ i j, Integrable (fun ω => Aι ω i j) ν) ∧
      expectedMatrix Aι ν = scalarBlocks a b (deficitSign transposed * m) := by
  cases transposed
  · simp only [deficitCoefficient, deficitSign, Bool.false_eq_true, ite_false, one_mul]
    exact ⟨A, hA, hint, hmean⟩
  · simp only [deficitCoefficient, deficitSign, ite_true, neg_one_mul]
    refine ⟨fun ω => cgReflection d * A ω * cgReflection d, fun ω => (hA ω).transpose, ?_, ?_⟩
    · intro i j
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun k _ =>
        (integrable_finsetSum _ fun l _ => (hint l k).const_mul _).mul_const _
    · rw [expectedMatrix_mul_mul _ _ hint, hmean, cgReflection_mul_scalarBlocks_mul]

omit [IsProbabilityMeasure ν] in
/-- Integrating a random matrix applied to a fixed vector is entrywise. -/
theorem expectedMatrix_mulVec_apply
    (hint : ∀ i j, Integrable (fun ω => A ω i j) ν) (p : Fin d ⊕ Fin d → ℝ)
    (i : Fin d ⊕ Fin d) :
    (∫ ω, (A ω *ᵥ p) i ∂ν) = (expectedMatrix A ν *ᵥ p) i := by
  simp only [expectedMatrix, mulVec, dotProduct, of_apply]
  rw [integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _

omit [IsProbabilityMeasure ν] in
theorem integrable_mulVec_apply
    (hint : ∀ i j, Integrable (fun ω => A ω i j) ν) (p : Fin d ⊕ Fin d → ℝ)
    (i : Fin d ⊕ Fin d) : Integrable (fun ω => (A ω *ᵥ p) i) ν := by
  simp only [mulVec, dotProduct]
  exact integrable_finsetSum _ fun j _ => (hint i j).mul_const _

omit [IsProbabilityMeasure ν] in
/-- Integrating the quadratic form of a random matrix gives the quadratic form of its mean. -/
theorem expectedMatrix_quad (hint : ∀ i j, Integrable (fun ω => A ω i j) ν)
    (p : Fin d ⊕ Fin d → ℝ) :
    Integrable (fun ω => p ⬝ᵥ (A ω *ᵥ p)) ν ∧
      (∫ ω, p ⬝ᵥ (A ω *ᵥ p) ∂ν) = p ⬝ᵥ (expectedMatrix A ν *ᵥ p) := by
  have hterm (i : Fin d ⊕ Fin d) := (integrable_mulVec_apply hint p i).const_mul (p i)
  simp only [dotProduct]
  refine ⟨integrable_finsetSum _ fun i _ => hterm i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hterm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, expectedMatrix_mulVec_apply hint]

end IsotropicDrift.Foundations

end
