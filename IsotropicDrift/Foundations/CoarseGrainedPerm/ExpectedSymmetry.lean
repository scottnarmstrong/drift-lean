/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.RestrictField
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
public import IsotropicDrift.Foundations.CoarseGrainedPerm.EllipticOrth
public import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedEquivariance
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockScalar

/-!
# The expected coarse-grained matrix under the `Frozen` signed-permutation symmetry

The paper, Sections 3 and 10: by `A4` (`Frozen`
`SignedPermutationSymmetry`) and the covariance `A(Rᵗ U; Rᵗ c(R ·) R) = diag(Rᵗ,Rᵗ) A(U; c)
diag(R,R)`, for a signed-permutation-invariant domain `U` the mean `E A(U; a)` is invariant under
conjugation by `diag(O, O)`, hence of the form `[[a Id, μ Id], [μ Id, b Id]]`.

`hξ`, `hξ'` are the (implicit in the `Frozen` equality of laws) measurability of the datum and of
its transform. The coarse-grained matrix enters as a measurable functional `Φ` of the restricted field
`restrictField univ a b` (the `Frozen` description of the law): `hΦcg` says `Φ` returns `A(U; a)`.
Its existence is the Borel measurability of `A(U; ·)` (proof of `l.cg`(c) in the manuscript);
it is the hypothesis, not proved here.
-/

@[expose] public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- **Equivariance of the expected coarse-grained matrix.**  If the law of the environment is
invariant under the signed permutation `R` (`Frozen` `SignedPermutationSymmetry`) and `Rᵗ U = U`,
then `E A(U; a) = diag(Rᵗ,Rᵗ) E A(U; a) diag(R,R)`. -/
theorem expectedMatrix_coarseGrained_conj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (hsym : SignedPermutationSymmetry P a bs) {U : Set (PDE.Vec d)}
    (Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) →
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (hΦ : ∀ α β, Measurable fun s => Φ s α β)
    (hΦcg : ∀ (a' : PDE.Vec d → PDE.Mat d) (b' : ℕ → PDE.Vec d → PDE.Vec d),
      (∃ μ M, EllipticOn U a' μ M) → IsCoarseGrained U a' (Φ (restrictField Set.univ a' b')))
    (hell : ∀ ω, ∃ μ M, EllipticOn U (a ω) μ M)
    (hξ : AEMeasurable (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)) P)
    (hξ' : ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      AEMeasurable (fun ω => restrictField Set.univ
        (fun x => R.transpose * a ω (PDE.matVecMul R x) * R)
        (fun m x => PDE.matVecMul R.transpose (bs m ω (PDE.matVecMul R x)))) P)
    (hint : ∀ α β, Integrable
      (fun ω => Φ (restrictField Set.univ (a ω) (fun m => bs m ω)) α β) P)
    {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (hUR : (fun x => Rᵀ *ᵥ x) '' U = U) :
    expectedMatrix (fun ω => Φ (restrictField Set.univ (a ω) (fun m => bs m ω))) P =
      diagBlock Rᵀ * expectedMatrix (fun ω => Φ (restrictField Set.univ (a ω) (fun m => bs m ω))) P *
        diagBlock R := by
  have hRo : Rᵀ * R = 1 := signedPermutation_transpose_mul_self hR
  have hlaw := hsym R hR
  refine expectedMatrix_conj_of_law hξ (hξ' R hR) hlaw hΦ hint _ _ fun ω => ?_
  obtain ⟨μ, M, hE⟩ := hell ω
  have h1 : IsCoarseGrained U (a ω) (Φ (restrictField Set.univ (a ω) (fun m => bs m ω))) :=
    hΦcg _ _ ⟨μ, M, hE⟩
  have h2 := h1.orthogonal hRo
  rw [hUR] at h2
  have hE' : EllipticOn U (fun x => Rᵀ * a ω (R *ᵥ x) * R) μ M := by
    have := hE.orthogonal hRo
    rwa [show (orthoEquiv R hRo) '' U = U from hUR] at this
  exact (hΦcg _ _ ⟨μ, M, hE'⟩).unique h2

/-- **Block-scalar form of the expected coarse-grained matrix** when `U` is invariant under all
signed permutations (e.g. a centred cube) and the law is invariant under all of them. -/
theorem expectedMatrix_coarseGrained_blockScalar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (hsym : SignedPermutationSymmetry P a bs) {U : Set (PDE.Vec d)}
    (Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) →
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (hΦ : ∀ α β, Measurable fun s => Φ s α β)
    (hΦcg : ∀ (a' : PDE.Vec d → PDE.Mat d) (b' : ℕ → PDE.Vec d → PDE.Vec d),
      (∃ μ M, EllipticOn U a' μ M) → IsCoarseGrained U a' (Φ (restrictField Set.univ a' b')))
    (hell : ∀ ω, ∃ μ M, EllipticOn U (a ω) μ M)
    (hξ : AEMeasurable (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)) P)
    (hξ' : ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      AEMeasurable (fun ω => restrictField Set.univ
        (fun x => R.transpose * a ω (PDE.matVecMul R x) * R)
        (fun m x => PDE.matVecMul R.transpose (bs m ω (PDE.matVecMul R x)))) P)
    (hint : ∀ α β, Integrable
      (fun ω => Φ (restrictField Set.univ (a ω) (fun m => bs m ω)) α β) P)
    (hUR : ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      (fun x => Rᵀ *ᵥ x) '' U = U) :
    ∃ α μ β : ℝ,
      expectedMatrix (fun ω => Φ (restrictField Set.univ (a ω) (fun m => bs m ω))) P =
        Matrix.fromBlocks (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (μ • 1) (μ • 1) (β • 1) := by
  refine blockScalar_of_signedPermutation_invariant _ ?_ fun R hR =>
    (expectedMatrix_coarseGrained_conj P a bs hsym Φ hΦ hΦcg hell hξ hξ' hint hR (hUR R hR)).symm
  ext α β
  simp only [expectedMatrix, Matrix.transpose_apply, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  obtain ⟨μ, M, hE⟩ := hell ω
  exact ((hΦcg _ _ ⟨μ, M, hE⟩).1.apply β α).symm

end IsotropicDrift.Foundations
