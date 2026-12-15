/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Contraction.MeanProperties
import IsotropicDrift.Proofs.Contraction.CoefficientBounds
import IsotropicDrift.Proofs.Contraction.Representative
import IsotropicDrift.Proofs.StageZero.Environment
import IsotropicDrift.Foundations.StageZero.SymmetricReference
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-!
# Existence of the initial reference scalar (Section 6, Section 10)

`σ₀ = σ_*(𝔼 A(□_{m₀}; a))` exists: the expected coarse-grained matrix of the coefficient on
`□_{m₀}` has positive scalar diagonal blocks.
-/

public section

open MeasureTheory Matrix
open scoped MatrixOrder

namespace IsotropicDrift.Construction

open Foundations
open IsotropicDrift.Proofs.Contraction

variable {d : ℕ}

/-- The initial reference scalar exists for an environment with ellipticity contrast at most
`c₀(d)`. -/
theorem existsrun_initialReference (hd : 3 ≤ d) (K : DimensionalConstants d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (henv : IsRandomEnvironment a bs) (hsym : SignedPermutationSymmetry P a bs)
    (hEll : Ellipticity P 1 (1 + K.c0) a) (m : ℕ) :
    ∃ σ : ℝ, IsMeanReferenceScalar P (triadicCube d m) a σ := by
  obtain ⟨c, hcm, hac, he⟩ := exists_elliptic_representative K.c0_pos.le henv.1 hEll
  have henvc : IsRandomEnvironment c bs := ⟨hcm, henv.2⟩
  have hsymc := stage_zero_symmetric_congr hsym hac
  let hData (ω : Ω) := cube_cgData hcm he 0 ((3 : ℝ) ^ m) ω
  obtain ⟨ξ₁, ξ₂, μ, hX, hσ⟩ := StageZero.reference_scalar_bounds hd K P henvc hsymc m hData
    (Filter.Eventually.of_forall fun ω => (he ω).mono fun _ => ellipticMatrix_sk_bounds K.c0_pos.le)
  obtain ⟨h1, h2, h3, -⟩ := hσ
  have hξ₂ : 0 < ξ₂ := inv_pos.mp (zero_lt_one.trans_le h1)
  have hξ₁ : 0 < ξ₁ := zero_lt_one.trans_le (h1.trans (h2.trans h3))
  refine ⟨Real.sqrt (ξ₁ / ξ₂), _, ⟨fun ω => coarseGrainedMatrix _ _ (hData ω),
    hac.mono fun ω hw => ?_, integrable_coarseGrainedMatrix_cube hcm K.c0_pos.le
      (K.c0_le.trans (by norm_num)) he 0 (by positivity) hData, rfl⟩,
    ξ₁, ξ₂, hξ₁, hξ₂, ?_, ?_, rfl⟩
  · rw [← hw]
    exact (coarseGrainedMatrix_spec (hData ω)).1
  · change (expectedMatrix (fun ω => coarseGrainedMatrix _ _ (hData ω)) P).toBlocks₁₁ = _
    rw [hX]
    rfl
  · change (expectedMatrix (fun ω => coarseGrainedMatrix _ _ (hData ω)) P).toBlocks₂₂ = _
    rw [hX]
    rfl

end IsotropicDrift.Construction

end
