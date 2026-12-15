/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.MeasFields.Field

/-!
# The trial coefficient `a_n^Z` is a measurable random matrix field (Section 11)

`a_n^Z = σ_n Id` on the mask `𝒫_n^-` and `a_n = ρ_n a - h_n` elsewhere.  For a mask with
measurable graph and a measurable reference scalar, it is a `MeasMatField` as soon as the gauged
coefficient is.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **The gauged coefficient `a_n = ρ_n a - h_n` is a measurable random matrix field**, given
measurable `ρ_n`, `h_n`, `a` with `a` locally bounded. -/
theorem measMatField_state_coeff {rl : Ω → Realization d} {st : Ω → State d}
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hh : MeasMatField (fun ω x => (st ω).fields.h x))
    (ha : MeasMatField (fun ω x => (rl ω).a x))
    (hab : ∀ ω i j, ∀ K : Set (PDE.Vec d), IsCompact K →
      ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, ‖(rl ω).a x i j‖ ≤ C) :
    MeasMatField (fun ω x => (st ω).coeff (rl ω) x) := by
  intro i j
  have h1 := hρ.mul_of_locallyBounded (ha i j).hasMeasVersion (fun ω K hK => hab ω i j K hK)
  refine (h1.sub (hh i j)).congr fun ω => Filter.Eventually.of_forall fun x => ?_
  simp [State.coeff, gaugedCoeff, mul_comm]

/-- **The trial coefficient is a measurable random matrix field.** -/
theorem measMatField_trialCoeff {rl : Ω → Realization d} {st : Ω → State d}
    {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ} (hsg : Measurable sg)
    (hPm : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hco : MeasMatField (fun ω x => (st ω).coeff (rl ω) x)) :
    MeasMatField (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x) := by
  intro i j
  have hc : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Pm q.1)ᶜ} := hPm.compl
  have h1 := (hco i j).indicator (A := fun ω => (Pm ω)ᶜ) hc
  have h2 := (MeasField.const (d := d) (hsg.mul_const (if i = j then (1 : ℝ) else 0))).indicator (A := Pm) hPm
  refine (h1.add h2).congr fun ω => Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Pm ω
  · simp [trialCoeff, hx, Matrix.one_apply, Set.indicator_of_mem, Set.indicator_of_notMem]
  · simp [trialCoeff, hx, Set.indicator_of_mem, Set.indicator_of_notMem]

end IsotropicDrift.Proofs.UpdateMeasStep

end
