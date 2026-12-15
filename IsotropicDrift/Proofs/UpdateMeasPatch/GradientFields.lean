/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Defs
public import IsotropicDrift.Foundations.MeasFields.Weak
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.PatchCore.CutoffGradient
import IsotropicDrift.Proofs.UpdateMeasPatch.EventGlue

/-!
# The gradients of the cutoffs are measurable random fields

The cutoffs `ζ_{D'}` of `l.patch` (Section 11) are Lipschitz with weak gradient
`classicalGradient ζ`, bounded by `7 / r_{D'}`.  If `(ω, x) ↦ ζ_{D' ω}(x)` is jointly measurable
and the radii are positive, the gradients have jointly measurable versions
(`hasMeasVersion_cutoffGradient`), and so do the gradients of the listed cutoffs extended by zero
to the parameters where the listed hole does not exist.
-/

public section

open MeasureTheory Set
open IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Foundations.PatchCore PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {p : ConstructionParams d}

/-- **The classical gradient of a jointly measurable family of cutoffs has a measurable
version.** -/
theorem hasMeasVersion_cutoffGradient {Θ : Type*} [MeasurableSpace Θ] {Hs : Θ → Set (Label d)}
    {Dh : Θ → Hole d} (hpos : ∀ θ, 0 < (Dh θ).rootRadius)
    (hχ : Measurable fun q : Θ × Vec d => holeCutoff p (Hs q.1) (Dh q.1) q.2) :
    HasMeasVersion volume (fun θ => classicalGradient (holeCutoff p (Hs θ) (Dh θ))) := by
  have h := hasMeasVersion_weakGradient (U := univ) isOpen_univ
    (F := fun θ => holeCutoff p (Hs θ) (Dh θ))
    (DF := fun θ => classicalGradient (holeCutoff p (Hs θ) (Dh θ)))
    (by rw [Measure.restrict_univ]; exact HasMeasVersion.of_measurable hχ)
    (fun θ i => by
      have hb := (holeCutoff_hasWeakGradientOn (p := p) (H := Hs θ) (hpos θ)).2.1 i
      rw [Measure.restrict_univ] at hb
      exact (hb.locallyIntegrable (by simp)).locallyIntegrableOn univ)
    (fun θ => (holeCutoff_hasWeakGradientOn (p := p) (H := Hs θ) (hpos θ)).1)
  rwa [Measure.restrict_univ] at h

variable {Ω ι : Type*} [MeasurableSpace Ω] {H : Ω → Set (Label d)} {Dl : ι → Ω → Hole d}
  {S : Ω → Set ι}

open scoped Classical in
/-- **The gradients of the listed cutoffs**, extended by zero where the listed hole does not
exist, have a measurable version. -/
theorem hasMeasVersion_listedGradient (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hpos : ∀ ω, ∀ i ∈ S ω, 0 < (Dl i ω).rootRadius)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2) (i : ι) :
    HasMeasVersion volume (fun ω x =>
      if i ∈ S ω then classicalGradient (holeCutoff p (H ω) (Dl i ω)) x else 0) := by
  refine hasMeasVersion_of_event (hS i) ?_ fun ω hω =>
    funext fun x => ite_eq_right_iff.2 (fun h => absurd h hω)
  have hχ' : Measurable fun q : {ω | i ∈ S ω} × Vec d =>
      holeCutoff p (H q.1.1) (Dl i q.1.1) q.2 :=
    Measurable.comp (g := fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2)
      (f := fun q : {ω | i ∈ S ω} × Vec d => (q.1.1, q.2)) (hχl i)
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have h := hasMeasVersion_cutoffGradient (p := p) (Θ := {ω | i ∈ S ω})
    (Hs := fun θ => H θ.1) (Dh := fun θ => Dl i θ.1) (fun θ => hpos θ.1 i θ.2) hχ'
  refine h.congr fun θ => Filter.Eventually.of_forall fun x => ?_
  have hθ : i ∈ S θ.1 := θ.2
  simp [hθ]

end IsotropicDrift.Proofs.UpdateMeasPatch

end
