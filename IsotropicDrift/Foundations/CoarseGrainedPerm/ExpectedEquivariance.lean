/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj

/-!
# Equivariance of the expected matrix

If a random matrix `Φ(ξ)` of a random datum `ξ` satisfies `Φ(ξ') = D'Φ(ξ)D` for a second datum
`ξ'` with the same law as `ξ` (here `D = diag(R,R)`), then `E Φ(ξ) = D' (E Φ(ξ)) D`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Expectation commutes with two-sided multiplication by constant matrices. -/
theorem expectedMatrix_mul_mul [IsProbabilityMeasure P] (M N : Matrix ι ι ℝ)
    {A : Ω → Matrix ι ι ℝ} (hint : ∀ α β, Integrable (fun ω => A ω α β) P) :
    expectedMatrix (fun ω => M * A ω * N) P = M * expectedMatrix A P * N := by
  ext α β
  simp only [expectedMatrix, Matrix.of_apply, Matrix.mul_apply]
  have h1 : ∀ ω, (∑ δ, (∑ γ, M α γ * A ω γ δ) * N δ β) =
      ∑ δ, ∑ γ, M α γ * N δ β * A ω γ δ := fun ω => by
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun δ _ => integrable_finsetSum _ fun γ _ =>
    (hint γ δ).const_mul _)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [integral_finsetSum _ (fun γ _ => (hint γ δ).const_mul _)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_const_mul]
  ring

omit [Fintype ι] in
/-- Two data with the same law give the same expected matrix. -/
theorem expectedMatrix_comp_eq_of_map_eq {S : Type*} [MeasurableSpace S] {ξ ξ' : Ω → S}
    (hξ : AEMeasurable ξ P) (hξ' : AEMeasurable ξ' P) (hlaw : P.map ξ' = P.map ξ)
    {Φ : S → Matrix ι ι ℝ} (hΦ : ∀ α β, Measurable fun s => Φ s α β) :
    expectedMatrix (fun ω => Φ (ξ' ω)) P = expectedMatrix (fun ω => Φ (ξ ω)) P := by
  ext α β
  simp only [expectedMatrix, Matrix.of_apply]
  rw [← integral_map hξ' (hΦ α β).aestronglyMeasurable, hlaw,
    integral_map hξ (hΦ α β).aestronglyMeasurable]

/-- **Equivariance of the expected matrix** under a law-preserving transformation. -/
theorem expectedMatrix_conj_of_law [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
    {ξ ξ' : Ω → S} (hξ : AEMeasurable ξ P) (hξ' : AEMeasurable ξ' P) (hlaw : P.map ξ' = P.map ξ)
    {Φ : S → Matrix ι ι ℝ} (hΦ : ∀ α β, Measurable fun s => Φ s α β)
    (hint : ∀ α β, Integrable (fun ω => Φ (ξ ω) α β) P) (D D' : Matrix ι ι ℝ)
    (hcov : ∀ ω, Φ (ξ' ω) = D' * Φ (ξ ω) * D) :
    expectedMatrix (fun ω => Φ (ξ ω)) P = D' * expectedMatrix (fun ω => Φ (ξ ω)) P * D := by
  rw [← expectedMatrix_mul_mul D' D hint, ← expectedMatrix_comp_eq_of_map_eq hξ hξ' hlaw hΦ]
  simp only [hcov]

end IsotropicDrift.Foundations
