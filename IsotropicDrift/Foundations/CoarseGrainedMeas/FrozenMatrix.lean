/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.CoarseGrainedMatrix
public import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# Local measurability and symmetry for the `Frozen` coarse-grained matrix

The characterization of the `Frozen` matrix identifies it with the Borel
functional of the field restriction.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {Ω : Type*} {U : Set (PDE.Vec d)}
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

/-- The `Frozen` coarse-grained matrix is measurable for the `Frozen` local sigma-algebra. -/
theorem measurable_coarseGrainedMatrix_fieldSigma (m : ℕ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (h : ∀ ω, IsCGData U (a ω)) :
    Measurable[fieldSigma a bs m U] (fun ω => coarseGrainedMatrix U (a ω) (h ω)) :=
  measurable_coarseGrained_fieldSigma hU hUb a bs m
    (fun ω => (isCGData_iff_exists_ellipticOn.mp (h ω)).2.2)
    (fun ω => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (h ω)).1)

variable [MeasurableSpace Ω] (P : Measure Ω)

/-- The expectation of the `Frozen` coarse-grained matrix is invariant under a signed
permutation that preserves the domain. -/
theorem expectedMatrix_coarseGrainedMatrix_conj
    (henv : IsRandomEnvironment a bs) (hsym : SignedPermutationSymmetry P a bs)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (h : ∀ ω, IsCGData U (a ω))
    {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (hUR : (fun x => Rᵀ *ᵥ x) '' U = U) :
    expectedMatrix (fun ω => coarseGrainedMatrix U (a ω) (h ω)) P =
      diagBlock Rᵀ * expectedMatrix (fun ω => coarseGrainedMatrix U (a ω) (h ω)) P * diagBlock R :=
  expectedMatrix_coarseGrained_conj_of_environment P henv hsym hU hUb
    (fun ω => (isCGData_iff_exists_ellipticOn.mp (h ω)).2.2)
    (fun ω => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (h ω)).1)
    hR hUR

/-- The expectation of the `Frozen` coarse-grained matrix has scalar blocks on a
signed-permutation-invariant domain. -/
theorem expectedMatrix_coarseGrainedMatrix_blockScalar
    (henv : IsRandomEnvironment a bs) (hsym : SignedPermutationSymmetry P a bs)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (h : ∀ ω, IsCGData U (a ω))
    (hUR : ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      (fun x => Rᵀ *ᵥ x) '' U = U) :
    ∃ α μ β : ℝ, expectedMatrix (fun ω => coarseGrainedMatrix U (a ω) (h ω)) P =
      Matrix.fromBlocks (α • (1 : PDE.Mat d)) (μ • 1) (μ • 1) (β • 1) :=
  expectedMatrix_coarseGrained_blockScalar_of_environment P henv hsym hU hUb
    (fun ω => (isCGData_iff_exists_ellipticOn.mp (h ω)).2.2)
    (fun ω => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (coarseGrainedMatrix_spec (h ω)).1)
    hUR

end IsotropicDrift.Foundations
