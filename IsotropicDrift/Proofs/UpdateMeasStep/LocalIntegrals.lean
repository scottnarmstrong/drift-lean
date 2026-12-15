/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Foundations.MeasFields.Vector
public import IsotropicDrift.Proofs.UpdateMeasStep.Caratheodory

/-!
# Local integrals of a measurable random field pair are measurable (Section 11)

For a random pair `F ω = (ρ, h)` whose scalar field and matrix entries are measurable random fields
(`MeasField`, `MeasMatField`), the local integrals `localIntegrals U (F ω).values` over the bounded
Borel subsets of `U` are measurable in the parameter.  This is the hypothesis `hmeas` of
`isLocalFieldPair_of_determined` (`Foundations/Blackwell/Consequences.lean`).  For continuous
representatives, `MeasField` is all that is needed, and `(ω, x) ↦ ρ ω x` is jointly measurable.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **The local integrals of a measurable random field pair are measurable.** -/
theorem measurable_localIntegrals_values {F : Ω → FieldPair d}
    (hρ : MeasField (fun ω x => (F ω).rho x)) (hh : MeasMatField (fun ω x => (F ω).h x))
    (U : Set (PDE.Vec d)) : Measurable fun ω => localIntegrals U (F ω).values := by
  refine measurable_pi_iff.2 fun E => measurable_pi_iff.2 fun o => ?_
  rcases o with _ | ⟨i, j⟩
  · exact hρ.measurable_setIntegral E.1 E.2.1 E.2.2.1
  · exact (hh i j).measurable_setIntegral E.1 E.2.1 E.2.2.1

/-- A random pair of continuous fields with measurable random scalar and matrix parts: the scalar
part is jointly measurable in `(ω, x)`. -/
theorem measurable_uncurry_rho_of_continuous {F : Ω → FieldPair d}
    (hρ : MeasField (fun ω x => (F ω).rho x)) (hc : ∀ ω, Continuous (F ω).rho) :
    Measurable (Function.uncurry fun ω x => (F ω).rho x) :=
  measurable_uncurry_of_continuous_measField hρ hc

/-- The matrix part is jointly measurable in `(ω, x)` for continuous representatives. -/
theorem measurable_uncurry_h_of_continuous {F : Ω → FieldPair d}
    (hh : MeasMatField (fun ω x => (F ω).h x)) (hc : ∀ ω, Continuous (F ω).h) :
    Measurable (Function.uncurry fun ω x => (F ω).h x) :=
  measurable_uncurry_of_continuous_measMatField hh hc

end IsotropicDrift.Proofs.UpdateMeasStep

end
