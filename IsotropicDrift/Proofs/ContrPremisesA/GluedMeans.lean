/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.GluedRep
public import IsotropicDrift.Proofs.ContrPremisesA.EnvLaw
public import IsotropicDrift.Foundations.CoarseGrainedMore.ExpectedMatrix
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
import IsotropicDrift.Proofs.ContrPremisesA.Factor
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Proofs.RunExists.Perm
import IsotropicDrift.Foundations.CoarseGrainedPerm.ExpectedEquivariance
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The coarse-grained matrix of the glued coefficient is a function of the field

`p.contraction.step`, Step 3(a) (Section 10): the coarse-grained matrix of a field
on a cube `W` which is `F_{m_n}(W^{(15 r_n)})`-measurable on the realization space is a measurable
function of the local integrals of the whole realization. Together with the covariance of the
field under signed permutations (A4) this makes its expectation invariant under the conjugation
by signed permutations.
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- A coarse-grained matrix `F_m(U)`-measurable on the realization space is a measurable
function of the whole-field datum. -/
theorem exists_univ_factor_mat2 {Lam : ℝ} {m : ℕ} {U : Set (PDE.Vec d)}
    {f : RealSpace d Lam → Mat2 d}
    (hf : ∀ i j, Measurable[realSigmaOn Lam m U] fun ω => f ω i j) :
    ∃ Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d,
      (∀ i j, Measurable fun s => Φ s i j) ∧
        ∀ ω : RealSpace d Lam, Φ (restrictField Set.univ ω.1.a ω.1.b) = f ω := by
  choose Φ hΦ hΦe using fun i j => exists_univ_factor_real (hf i j)
  exact ⟨fun s => Matrix.of fun i j => Φ i j s, fun i j => hΦ i j, fun ω => by
    ext i j
    exact hΦe i j ω⟩

/-- The expected matrix of a coarse-grained matrix of a field, a measurable function of the
whole-field datum, is invariant under the conjugation by a signed permutation preserving the
cube and the field. -/
theorem expectedMatrix_conj_of_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {Lam : ℝ}
    (hEnv : IsRandomEnvironment a bs) (hSym : SignedPermutationSymmetry P a bs)
    (hReal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {W : Set (PDE.Vec d)} {g : Realization d → PDE.Vec d → PDE.Mat d}
    (hCG : ∀ ω : RealSpace d Lam, IsCGData W (g ω.1))
    {Φ : (BoundedBorel (Set.univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) → Mat2 d}
    (hΦ : ∀ i j, Measurable fun s => Φ s i j)
    (hΦe : ∀ ω : RealSpace d Lam, Φ (restrictField Set.univ ω.1.a ω.1.b) =
      coarseGrainedMatrix W (g ω.1) (hCG ω))
    {O : PDE.Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
    (hperm : ∀ ω : Realization d, InRealizationSpace Lam ω →
      g (ω.perm O) = fun x => Oᵀ * g ω (O *ᵥ x) * O)
    (hWimg : (fun x => Oᵀ *ᵥ x) '' W = W)
    {A : Ω → Mat2 d} (hA : ∀ᵐ ω ∂P, IsCoarseGrainedMatrix W (g (realize a bs ω)) (A ω))
    (hInt : ∀ i j, Integrable (fun ω => A ω i j) P) :
    diagBlock Oᵀ * expectedMatrix A P * diagBlock O = expectedMatrix A P := by
  let ξ (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d)) (a ω) (fun m => bs m ω)
  have hξ : Measurable ξ := Foundations.measurable_restrictField hEnv Set.univ
  let ξR (ω : Ω) := restrictField (Set.univ : Set (PDE.Vec d))
    ((realize a bs ω).perm O).a ((realize a bs ω).perm O).b
  have hξR : Measurable ξR := envLaw_measurable_perm hEnv O
  have hlaw : P.map ξR = P.map ξ := hSym O hO
  have hAΦ : A =ᵐ[P] fun ω => Φ (ξ ω) := by
    filter_upwards [hReal, hA] with ω hω hMat
    have h1 := hΦe ⟨_, hω⟩
    exact ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec _).1) |>.trans
      h1.symm
  have hcov : ∀ᵐ ω ∂P, Φ (ξR ω) = diagBlock Oᵀ * A ω * diagBlock O := by
    filter_upwards [hReal, hA] with ω hω hMat
    have hω' := existsrun_inRealizationSpace_perm hω hO
    have h1 := hΦe ⟨_, hω'⟩
    have h2 := ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hMat).orthogonal
      (R := O) hO.transpose_mul_self
    rw [hWimg, ← hperm _ hω] at h2
    exact h1.trans (((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
      (coarseGrainedMatrix_spec _).1).unique h2)
  have hsame := expectedMatrix_comp_eq_of_map_eq hξ.aemeasurable hξR.aemeasurable hlaw hΦ
  have e0 : expectedMatrix (fun ω => Φ (ξ ω)) P = expectedMatrix A P := by
    ext i j
    exact integral_congr_ae (hAΦ.mono fun ω h => by simp only [h])
  calc diagBlock Oᵀ * expectedMatrix A P * diagBlock O
      = expectedMatrix (fun ω => diagBlock Oᵀ * A ω * diagBlock O) P :=
        (expectedMatrix_mul_mul _ _ hInt).symm
    _ = expectedMatrix (fun ω => Φ (ξR ω)) P := by
        ext i j
        exact integral_congr_ae (hcov.mono fun ω h => by simp only [h])
    _ = expectedMatrix A P := hsame.trans e0

end IsotropicDrift.Construction

end
