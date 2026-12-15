/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Basic

/-!
# Fields known only on a measurable event of parameters

A field `F : Ω → α → β` which vanishes for the parameters outside a measurable event `E`, and which
has a jointly measurable version for the parameters in `E`, has a jointly measurable version.
This is used for objects defined only when `i ∈ S ω` (the `i`-th listed hole exists).
-/

public section

open MeasureTheory Set
open IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [Zero β]
  {μ : Measure α}

/-- **Gluing along an event of parameters.** -/
theorem hasMeasVersion_of_event {F : Ω → α → β} {E : Set Ω} (hE : MeasurableSet E)
    (h : HasMeasVersion μ (fun ω : E => F ω)) (h0 : ∀ ω, ω ∉ E → F ω = 0) :
    HasMeasVersion μ F := by
  refine HasMeasVersion.of_param_cover (T := fun n => if n = 0 then E else Eᶜ)
    (fun n => by by_cases hn : n = 0 <;> simp [hn, hE, hE.compl]) (fun ω => ?_) fun n => ?_
  · by_cases hω : ω ∈ E
    · exact ⟨0, by simpa using hω⟩
    · exact ⟨1, by simpa using hω⟩
  · by_cases hn : n = 0
    · subst hn
      simpa using h
    · have hz : HasMeasVersion μ (fun (ω : ↥(if n = 0 then E else Eᶜ)) (_ : α) => (0 : β)) :=
        HasMeasVersion.of_measurable measurable_const
      refine hz.congr fun ω => Filter.Eventually.of_forall fun x => ?_
      have hω : ω.1 ∈ Eᶜ := by simpa [hn] using ω.2
      change (0 : β) = F ω.1 x
      rw [h0 ω.1 hω]
      rfl

end IsotropicDrift.Proofs.UpdateMeasPatch

end
