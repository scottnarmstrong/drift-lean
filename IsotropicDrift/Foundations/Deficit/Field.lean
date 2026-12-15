/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockScalar
public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.CgEnergy
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The two expected field identities

The paper, Section 10 (`e.field`).
The stated expectation of the coarse-grained matrix is represented by its entrywise
Bochner integrals together with integrability of each entry.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Quadratic evaluation at the balanced load, as in Section 10. -/
theorem scalarBlocks_balanced_quad {σ : ℝ} (hσ : 0 < σ) {p : PDE.Vec d}
    (hp : PDE.vecEuclideanNorm p = 1) (a b m ι : ℝ) :
    Sum.elim p (σ • p) ⬝ᵥ (scalarBlocks a b (ι * m) *ᵥ Sum.elim p (σ • p)) =
      2 * σ * (1 + deficit a b m σ ι) := by
  have hp' : p ⬝ᵥ p = 1 := by
    change PDE.vecNormSq p = 1
    rw [← PDE.vecEuclideanNorm_sq, hp, one_pow]
  rw [quad_scalarBlocks]
  simp only [smul_dotProduct, dotProduct_smul, hp', smul_eq_mul, mul_one]
  unfold deficit
  field_simp
  ring

private theorem scalarBlocks_balanced_lower (a b m σ : ℝ) (p : PDE.Vec d) (i : Fin d) :
    (scalarBlocks a b m *ᵥ Sum.elim p (σ • p)) (Sum.inr i) = (m + σ * b) * p i := by
  simp only [scalarBlocks, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Both identities of `e.field` (Section 10), with nonnegativity of
each deficit. Integrability records the finiteness of the stated matrix expectation.
The Boolean chooses between the original coefficient and its transpose. -/
theorem expected_balanced_field (center : PDE.Vec d) {L σ : ℝ} (hL : 0 < L)
    (hσ : 0 < σ) (p : PDE.Vec d) (hp : PDE.vecEuclideanNorm p = 1)
    (c : Ω → PDE.Vec d → PDE.Mat d) (hc : ∀ ω, IsCGData (cube center L) (c ω))
    (hint : ∀ i j, Integrable (fun ω =>
      coarseGrainedMatrix (cube center L) (c ω) (hc ω) i j) ν)
    (hinv : ∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O →
      let E := expectedMatrix (fun ω => coarseGrainedMatrix (cube center L) (c ω) (hc ω)) ν
      diagBlock Oᵀ * E * diagBlock O = E) :
    ∃ a b m : ℝ,
      expectedMatrix (fun ω => coarseGrainedMatrix (cube center L) (c ω) (hc ω)) ν =
        scalarBlocks a b m ∧
      ∀ transposed : Bool,
        let U := cube center L
        let cι := fun ω => deficitCoefficient transposed (c ω)
        let D := deficit a b m σ (deficitSign transposed)
        ∃ (φ : Ω → PDE.H10Function U) (g : Ω → PDE.Vec d → PDE.Vec d)
          (u v : Ω → PDE.H1Function U),
          (∀ ω, IsSolenoidalZero U (g ω) ∧
            IsLeast (cgEnergies U (cι ω) p (σ • p))
              (cgEnergy U (cι ω) (fun x => p + (φ ω).grad x) (fun x => σ • p + g ω x)) ∧
            (∀ᵐ x ∂volume.restrict U, p + (φ ω).grad x = (u ω).grad x + (v ω).grad x) ∧
            (∀ᵐ x ∂volume.restrict U,
              σ • p + g ω x = cι ω x *ᵥ (u ω).grad x - (cι ω x)ᵀ *ᵥ (v ω).grad x)) ∧
          (2 / σ) * (∫ ω, (⨍ x in U,
            PDE.vecEuclideanNorm (CFC.sqrt (PDE.symmPart (c ω x)) *ᵥ (v ω).grad x) ^ 2) ∂ν) = D ∧
          (∫ ω, (⨍ x in U, (v ω).grad x) ∂ν) = (1 / 2 * (deficitT a b σ - D)) • p ∧
          0 ≤ D := by
  let U := cube center L
  let A : Ω → Mat2 d := fun ω => coarseGrainedMatrix U (c ω) (hc ω)
  have hA : ∀ ω, IsCoarseGrained U (c ω) (A ω) := fun ω =>
    (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (hc ω)).1
  have hsym : (expectedMatrix A ν).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hA ω).1.apply i j)
  obtain ⟨a, m, b, hab⟩ := blockScalar_of_signedPermutation_invariant _ hsym hinv
  have hmean : expectedMatrix A ν = scalarBlocks a b m := hab
  refine ⟨a, b, m, hmean, fun transposed => ?_⟩
  obtain ⟨Aι, hAι, hiι, hmι⟩ := exists_deficitCoefficient_matrix hA hint hmean transposed
  have hdom := PoincareForms.isOpenBoundedConvexDomain_cube center L
  have hUb : Bornology.IsBounded U := by
    change Bornology.IsBounded (cube center L)
    rw [PoincareForms.cube_eq_metric_ball center hL]
    exact Metric.isBounded_ball
  have hne : U.Nonempty := ⟨center, PoincareForms.center_mem_cube center hL⟩
  let cι : Ω → PDE.Vec d → PDE.Mat d := fun ω => deficitCoefficient transposed (c ω)
  let P : Fin d ⊕ Fin d → ℝ := Sum.elim p (σ • p)
  have hEll (ω : Ω) : ∃ μ M : ℝ, EllipticOn U (cι ω) μ M := by
    obtain ⟨μ, M, h⟩ := (isCGData_iff_exists_ellipticOn.mp (hc ω)).2.2
    obtain ⟨M', h'⟩ := h.deficitCoefficient transposed
    exact ⟨μ, M', h'⟩
  choose μ M hell using hEll
  choose φ g hg he u v hpot hflux _ _ henergy using
    fun ω => coarseGrained_minimizer_potentials hdom.isOpen hUb hdom.convex hne
      (hell ω) (hAι ω) p (σ • p)
  let F : Ω → ℝ := fun ω => ⨍ x in U,
    PDE.vecEuclideanNorm (CFC.sqrt (PDE.symmPart (c ω x)) *ᵥ (v ω).grad x) ^ 2
  have hnorm (ω : Ω) : (⨍ x in U,
      (v ω).grad x ⬝ᵥ (PDE.symmPart (cι ω x) *ᵥ (v ω).grad x)) = F ω := by
    dsimp only [F]
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hell ω).symmPart_posSemidef_ae] with x hx
    rw [symmPart_deficitCoefficient] at hx
    rw [symmPart_deficitCoefficient, vecEuclideanNorm_sq_sqrt_mulVec hx]
  have hquad (ω : Ω) : P ⬝ᵥ (Aι ω *ᵥ P) = 2 * σ + 4 * F ω := by
    have h := henergy ω
    rw [hnorm, dotProduct_smul, smul_eq_mul, show p ⬝ᵥ p = 1 by
      change PDE.vecNormSq p = 1
      rw [← PDE.vecEuclideanNorm_sq, hp, one_pow], mul_one] at h
    exact h
  have hF (ω : Ω) : F ω = (P ⬝ᵥ (Aι ω *ᵥ P) - 2 * σ) / 4 := by
    linarith only [hquad ω]
  obtain ⟨hQi, hQ⟩ := expectedMatrix_quad hiι P
  have hE : (2 / σ) * (∫ ω, F ω ∂ν) = deficit a b m σ (deficitSign transposed) := by
    simp_rw [hF, div_eq_mul_inv _ (4 : ℝ)]
    rw [integral_mul_const, integral_sub hQi (integrable_const _), integral_const,
      probReal_univ, one_smul, hQ, hmι, scalarBlocks_balanced_quad hσ hp]
    field_simp
    ring
  refine ⟨φ, g, u, v, fun ω => ⟨hg ω, ?_, hpot ω, hflux ω⟩, hE, ?_, ?_⟩
  · rw [cgEnergy_eq_setAverage_blockMatrix, ← he ω]
    exact (hAι ω).2 p (σ • p)
  · have havg (ω : Ω) (i : Fin d) :
        (⨍ x in U, (v ω).grad x) i = (p i - (Aι ω *ᵥ P) (Sum.inr i)) / 2 := by
      have : IsFiniteMeasure (volume.restrict U) :=
        isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
      rw [setAverage_eq, Pi.smul_apply, eval_integral (fun j =>
        ((v ω).gradMemL2 j).integrable (by norm_num)), ← setAverage_eq]
      exact minimizer_adjoint_average hdom.isOpen hUb hne (hell ω) (hAι ω) p (σ • p)
        (φ ω) (hg ω) (u ω) (v ω) (he ω) (hpot ω) (hflux ω) i
    have hmi (i : Fin d) : Integrable (fun ω => (⨍ x in U, (v ω).grad x) i) ν := by
      simp_rw [havg, div_eq_mul_inv _ (2 : ℝ)]
      exact ((integrable_const _).sub (integrable_mulVec_apply hiι P (Sum.inr i))).mul_const _
    ext i
    rw [eval_integral hmi]
    simp_rw [havg, div_eq_mul_inv _ (2 : ℝ)]
    rw [integral_mul_const, integral_sub (integrable_const _) (integrable_mulVec_apply hiι P _),
      integral_const, probReal_univ, one_smul, expectedMatrix_mulVec_apply hiι, hmι,
      scalarBlocks_balanced_lower]
    simp only [Pi.smul_apply, smul_eq_mul, deficit, deficitT]
    ring
  · rw [← hE]
    exact mul_nonneg (div_nonneg (by norm_num) hσ.le)
      (integral_nonneg fun ω => average_nonneg fun x => sq_nonneg _)

end IsotropicDrift.Foundations

end
