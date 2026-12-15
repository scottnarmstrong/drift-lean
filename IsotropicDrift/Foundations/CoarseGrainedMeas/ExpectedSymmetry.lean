/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Foundations.CoarseGrainedMeas.Restriction
public import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedSymmetry
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expected coarse-grained matrices under signed-permutation symmetry

Joint measurability of the environment gives measurable restrictions by
parameterized integration. A signed permutation sends each matrix entry to a
signed copy of a single entry, so conjugation commutes with the entrywise
Bochner integral even under its convention for nonintegrable functions.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

/-- Restriction is measurable for a jointly measurable environment. -/
theorem measurable_restrictField (henv : IsRandomEnvironment a bs) (U : Set (PDE.Vec d)) :
    Measurable fun ω => restrictField U (a ω) (fun m => bs m ω) := by
  refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval_matrix _ fun i j => ?_
    exact (henv.1.eval_matrix (i := i) (j := j)).stronglyMeasurable.integral_prod_right'.measurable
  · refine Measurable.of_eval fun m => Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp (henv.2 m)).stronglyMeasurable.integral_prod_right'.measurable

private theorem isRandomEnvironment_conj (henv : IsRandomEnvironment a bs) (R : PDE.Mat d) :
    IsRandomEnvironment
      (fun ω x => Rᵀ * a ω (PDE.matVecMul R x) * R)
      (fun m ω x => PDE.matVecMul Rᵀ (bs m ω (PDE.matVecMul R x))) := by
  have hmv (M : PDE.Mat d) : Continuous fun x : PDE.Vec d => PDE.matVecMul M x :=
    continuous_const.matrix_mulVec continuous_id
  have hp : Measurable fun z : Ω × PDE.Vec d => (z.1, PDE.matVecMul R z.2) :=
    measurable_fst.prodMk ((hmv R).measurable.comp measurable_snd)
  have hm : Continuous fun X : PDE.Mat d => Rᵀ * X * R :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact ⟨hm.measurable.comp (henv.1.comp hp), fun m =>
    (hmv Rᵀ).measurable.comp ((henv.2 m).comp hp)⟩

private theorem monomial_conj_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (s : ι → ℝ) (D M : Matrix ι ι ℝ)
    (hD : ∀ i j, D i j = if i = σ j then s j else 0) (i j : ι) :
    (Dᵀ * M * D) i j = (s i * s j) * M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hD]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero]
  ring

private theorem diagBlock_entry {R : PDE.Mat d} (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ)
    (hR : ∀ i j, R i j = if i = σ j then s j else 0) (i j : Fin d ⊕ Fin d) :
    diagBlock R i j = if i = (σ.sumCongr σ) j then Sum.elim s s j else 0 := by
  cases i <;> cases j <;> simp [diagBlock, hR]

private theorem expectedMatrix_diagBlock_conj (P : Measure Ω) {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R)
    (A : Ω → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    expectedMatrix (fun ω => diagBlock Rᵀ * A ω * diagBlock R) P =
      diagBlock Rᵀ * expectedMatrix A P * diagBlock R := by
  obtain ⟨σ, s, _, hR⟩ := hR
  rw [← diagBlock_transpose]
  ext i j
  simp only [expectedMatrix, Matrix.of_apply, monomial_conj_entry (σ.sumCongr σ) (Sum.elim s s)
    (diagBlock R) _ (diagBlock_entry σ s hR), integral_const_mul]

variable (P : Measure Ω)

/-- The expected coarse-grained matrix commutes with signed permutations preserving the domain. -/
theorem expectedMatrix_coarseGrained_conj_of_environment
    (henv : IsRandomEnvironment a bs) (hsym : SignedPermutationSymmetry P a bs)
    {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hell : ∀ ω, ∃ μ M, EllipticOn U (a ω) μ M)
    {A : Ω → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : ∀ ω, IsCoarseGrained U (a ω) (A ω))
    {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (hUR : (fun x => Rᵀ *ᵥ x) '' U = U) :
    expectedMatrix A P = diagBlock Rᵀ * expectedMatrix A P * diagBlock R := by
  let ξ := fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)
  let ξ' := fun ω => restrictField Set.univ
    (fun x => Rᵀ * a ω (PDE.matVecMul R x) * R)
    (fun m x => PDE.matVecMul Rᵀ (bs m ω (PDE.matVecMul R x)))
  let Φ := coarseGrainedFromGlobalRestriction hU hUb
  have hΦ : ∀ i j, Measurable (fun z => Φ z i j) := fun _ _ =>
    (measurable_coarseGrainedFromGlobalRestriction hU hUb).eval_matrix
  have hξ : Measurable ξ := measurable_restrictField henv Set.univ
  have hξ' : Measurable ξ' := measurable_restrictField (isRandomEnvironment_conj henv R) Set.univ
  have he : (fun ω => Φ (ξ ω)) = A := by
    funext ω
    obtain ⟨μ, M, h⟩ := hell ω
    exact (isCoarseGrained_coarseGrainedFromGlobalRestriction hU hUb h _).unique (hA ω)
  have hRo := signedPermutation_transpose_mul_self hR
  have he' : (fun ω => Φ (ξ' ω)) = fun ω => diagBlock Rᵀ * A ω * diagBlock R := by
    funext ω
    obtain ⟨μ, M, h⟩ := hell ω
    have hE' : EllipticOn U (fun x => Rᵀ * a ω (R *ᵥ x) * R) μ M := by
      have := h.orthogonal hRo
      rwa [show (orthoEquiv R hRo) '' U = U from hUR] at this
    have hcov := (hA ω).orthogonal hRo
    rw [hUR] at hcov
    exact (isCoarseGrained_coarseGrainedFromGlobalRestriction hU hUb hE' _).unique hcov
  have hlaw := expectedMatrix_comp_eq_of_map_eq hξ.aemeasurable hξ'.aemeasurable (hsym R hR) hΦ
  rw [he, he', expectedMatrix_diagBlock_conj P hR] at hlaw
  exact hlaw.symm

/-- The expected coarse-grained matrix has scalar blocks on a signed-permutation-invariant domain. -/
theorem expectedMatrix_coarseGrained_blockScalar_of_environment
    (henv : IsRandomEnvironment a bs) (hsym : SignedPermutationSymmetry P a bs)
    {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hell : ∀ ω, ∃ μ M, EllipticOn U (a ω) μ M)
    {A : Ω → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : ∀ ω, IsCoarseGrained U (a ω) (A ω))
    (hUR : ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      (fun x => Rᵀ *ᵥ x) '' U = U) :
    ∃ α μ β : ℝ, expectedMatrix A P =
      Matrix.fromBlocks (α • (1 : PDE.Mat d)) (μ • 1) (μ • 1) (β • 1) := by
  refine blockScalar_of_signedPermutation_invariant _ ?_ fun R hR =>
    (expectedMatrix_coarseGrained_conj_of_environment P henv hsym hU hUb hell hA hR (hUR R hR)).symm
  ext i j
  simp only [expectedMatrix, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hA ω).1.apply i j)

end IsotropicDrift.Foundations
