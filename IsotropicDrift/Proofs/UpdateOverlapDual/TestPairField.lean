/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The field `F` of a test pair is integrable on sets inside `U`

The field `F = 𝐕 + ∇Ψ̄` of a test pair (Section 11) is bounded on `U = B_{6S}(z)` and agrees almost
everywhere with `𝐕 + ∇Ψ̄`, whose components are measurable. So every component of `F` is
integrable on every subset of `U`; this is used for the cell averages `p_W = ⨍_{3W/2} F`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- The components of the field of a test pair are integrable on every subset of `U`. -/
theorem testPair_F_integrableOn {p : ConstructionParams d} {st : State d} {σ S C : ℝ}
    {z₀ : Fin d → ℤ} (tp : TestPair p st σ S C z₀) {Q : Set (Vec d)}
    (hQ : Q ⊆ eBall (latticePoint z₀) (6 * S)) (j : Fin d) :
    IntegrableOn (fun y => tp.F y j) Q := by
  set U := eBall (latticePoint z₀) (6 * S) with hU
  have hUo : IsOpen U := testPair_isOpen_eBall _ _
  obtain ⟨K₁, K₂, K₃, hK₁, -, -, hF₁, -, -, -⟩ := tp.bound
  have hfin : IsFiniteMeasure (volume.restrict U) := testPair_finite_restrict_eBall _ _
  have hm : AEStronglyMeasurable (fun y => tp.F y j) (volume.restrict U) := by
    have h1 : AEStronglyMeasurable (fun y => tp.V y j + tp.dpsiBar y j) (volume.restrict U) :=
      ((continuous_apply j).comp tp.V_contDiff.continuous).aestronglyMeasurable.add
        (tp.psiBar_solves.2.2.2.2.1 j).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [tp.F_eq] with x hx
    rw [hx]; rfl
  have hb : ∀ᵐ y ∂volume.restrict U, ‖tp.F y j‖ ≤ K₁ := by
    refine ae_restrict_of_forall_mem hUo.measurableSet fun y hy => ?_
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm _ j).trans (hF₁ y hy)
  have hint : IntegrableOn (fun y => tp.F y j) U :=
    Integrable.mono' (integrable_const K₁) hm hb
  exact IntegrableOn.mono_set hint hQ

end IsotropicDrift.UpdateOverlapDual

end
