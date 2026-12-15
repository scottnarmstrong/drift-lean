/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Basic

/-!
# Gluing along events of the parameter, and fields supported in a fixed set

* `hasMeasVersion_ite_event`: if `F` has a measurable version over the parameters of a
  measurable event `E`, then `ω ↦ if ω ∈ E then F ω else 0` has one over all parameters.  (The
  listed indices `j ∈ S ω` of a random countable set carry the facts, such as `A ω ⊆ B`, which make
  a term measurable; off the event the term is a junk value.)
* `hasMeasVersion_of_restrict_of_zero_off`: a field with a version on a measurable set `B`,
  multiplied by a field vanishing off `B`, has a version on the whole space.
* `measurable_ite_event`: the scalar analogue.
-/

public section

open MeasureTheory Set Filter
open scoped Classical

namespace IsotropicDrift.Proofs.UpdateMeasStep

open IsotropicDrift.Foundations.MeasFields

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α}

/-- **Gluing along a measurable event of the parameter space.** -/
theorem hasMeasVersion_ite_event (c : β) {E : Set Ω} (hE : MeasurableSet E) {F : Ω → α → β}
    (hF : HasMeasVersion μ (fun ω : E => F ω)) :
    HasMeasVersion μ (fun ω x => if ω ∈ E then F ω x else c) := by
  classical
  refine HasMeasVersion.of_param_cover (T := fun k => if k = 0 then E else Eᶜ)
    (fun k => by by_cases hk : k = 0 <;> simp [hk, hE, hE.compl])
    (fun ω => by by_cases h : ω ∈ E
                 · exact ⟨0, by simpa using h⟩
                 · exact ⟨1, by simpa using h⟩) fun k => ?_
  by_cases hk : k = 0
  · subst hk
    refine hF.congr fun ω => Eventually.of_forall fun x => ?_
    simp [ω.2]
  · have hz : HasMeasVersion μ (fun (_ : Ω) (_ : α) => c) :=
      HasMeasVersion.of_measurable measurable_const
    have hz' := hz.subtype (fun ω => ω ∈ (if k = 0 then E else Eᶜ))
    refine hz'.congr fun ω => Eventually.of_forall fun x => ?_
    have : ω.1 ∉ E := by simpa [hk] using ω.2
    simp [this]

/-- A scalar function of the parameter which is measurable on a measurable event. -/
theorem measurable_ite_event {γ : Type*} [MeasurableSpace γ] [Zero γ] {E : Set Ω}
    (hE : MeasurableSet E) {g : Ω → γ} (hg : Measurable fun ω : E => g ω) :
    Measurable fun ω => if ω ∈ E then g ω else 0 := by
  classical
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · have : E.domRestrict (fun ω => if ω ∈ E then g ω else 0) = fun ω : E => g ω := by
      funext ω
      simp [Set.domRestrict, ω.2]
    rw [this]
    exact hg
  · have : Eᶜ.domRestrict (fun ω => if ω ∈ E then g ω else (0 : γ)) = fun _ => (0 : γ) := by
      funext ω
      have : (ω : Ω) ∉ E := ω.2
      simp [Set.domRestrict, this]
    rw [this]
    exact measurable_const

/-- **Fields supported in a fixed set.**  If `F` has a version on the measurable set `B` and `H`
has a version and vanishes off `B`, then `H • F` has a version on the whole space. -/
theorem hasMeasVersion_of_restrict_of_zero_off {R : Type*} [MeasurableSpace R] [Zero R] [Zero β]
    [SMulWithZero R β] [MeasurableSMul₂ R β] {B : Set α} (hB : MeasurableSet B)
    {H : Ω → α → R} {F : Ω → α → β} (hH : HasMeasVersion μ H)
    (hF : HasMeasVersion (μ.restrict B) F) (hz : ∀ ω x, x ∉ B → H ω x = 0) :
    HasMeasVersion μ (fun ω x => H ω x • F ω x) := by
  have hF' : HasMeasVersion μ (fun ω => B.indicator (F ω)) :=
    (HasMeasVersion.restrict_iff_indicator hB).1 hF
  refine (hH.smul hF').congr fun ω => Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ B
  · simp [indicator_of_mem hx]
  · show H ω x • B.indicator (F ω) x = H ω x • F ω x
    rw [hz ω x hx, zero_smul, zero_smul]

end IsotropicDrift.Proofs.UpdateMeasStep

end
