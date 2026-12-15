/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.MeasFields.Field

/-!
# From the Borel clauses of the kit to measurable random fields

The operators of Section 8 (lift, extension, fills, sweeps) are specified to be *Borel in their
data*: `IsBorelIn mA dom out` says that all local integrals of `out a` are measurable functions
of the datum `a ∈ dom` for the σ-algebra `mA` (balls: `ballsSigma`; fields: `fieldsSigma`).
If a parameter `ω ↦ Φ ω ∈ dom` is measurable for `mA`, the output `ω ↦ out (Φ ω)` is a measurable
random field in the sense of `Foundations.MeasFields` as soon as each realization is locally
integrable.  This is how the kit enters the Borel clause of the update
(Section 11: "the cutoffs, lifts, skew potentials and obstacles … are Borel in their
data").
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.UpdateMeasurable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {A : Type*}

/-- A Borel kit output composed with a measurable parameter has measurable local integrals. -/
theorem measurable_integral_of_isBorelIn {ι : Type*} {mA : MeasurableSpace A} {dom : Set A}
    {out : A → PDE.Vec d → ι → ℝ} (h : IsBorelIn mA dom out) {Φ : Ω → A}
    (hΦ : Measurable[mΩ, mA] Φ) (hdom : ∀ ω, Φ ω ∈ dom) {E : Set (PDE.Vec d)}
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (i : ι) :
    Measurable fun ω => ∫ x in E, out (Φ ω) x i := by
  let Φ' : Ω → dom := fun ω => ⟨Φ ω, hdom ω⟩
  have hΦ' : Measurable[mΩ, mA.comap (Subtype.val : dom → A)] Φ' := by
    refine Measurable.of_comap_le ?_
    rw [MeasurableSpace.comap_comp]
    exact hΦ.comap_le
  have h1 := h.comp hΦ'
  exact (measurable_pi_apply i).comp
    ((measurable_pi_apply (⟨E, hE, hEb, subset_univ _⟩ : BoundedBorel (Set.univ : Set (PDE.Vec d)))).comp h1)

/-- **A Borel kit output of a measurable parameter is a measurable random field.** -/
theorem measField_of_isBorelIn {ι : Type*} {mA : MeasurableSpace A} {dom : Set A}
    {out : A → PDE.Vec d → ι → ℝ} (h : IsBorelIn mA dom out) {Φ : Ω → A}
    (hΦ : Measurable[mΩ, mA] Φ) (hdom : ∀ ω, Φ ω ∈ dom) (i : ι)
    (hli : ∀ ω, LocallyIntegrable (fun x => out (Φ ω) x i) volume) :
    MeasField (fun ω x => out (Φ ω) x i) :=
  ⟨hli, fun _ hE hEb => measurable_integral_of_isBorelIn h hΦ hdom hE hEb i⟩

end IsotropicDrift.Proofs.UpdateMeasurable

end
