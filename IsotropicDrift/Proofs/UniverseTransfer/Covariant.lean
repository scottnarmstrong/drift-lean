/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Proofs.UniverseTransfer.Measurability

/-!
# Pulling covariance and joint stationarity back along `π : Ω → Ω₁`

A field on `Ω₁` which is a covariant function of `(a₁, bs₁)` gives, by composition with `π`, a
covariant function of `(a, bs)` (same `Φ`); a jointly stationary family on `(Ω₁, P.map π)` pulls
back to a jointly stationary family on `(Ω, P)`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.UniverseTransfer

variable {d : ℕ} {Ω Ω₁ : Type*} {π : Ω → Ω₁} {a : Ω → PDE.Vec d → PDE.Mat d}
  {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {a₁ : Ω₁ → PDE.Vec d → PDE.Mat d}
  {bs₁ : ℕ → Ω₁ → PDE.Vec d → PDE.Vec d}

/-- Covariant fields pull back. -/
theorem isCovariantField_comp {E : Type*} (ha : ∀ ω, a₁ (π ω) = a ω)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) {F₁ : Ω₁ → PDE.Vec d → E}
    (h : IsCovariantField a₁ bs₁ F₁) : IsCovariantField a bs (fun ω => F₁ (π ω)) := by
  obtain ⟨Φ, hΦ, hshift⟩ := h
  refine ⟨Φ, fun ω => ?_, hshift⟩
  show F₁ (π ω) = _
  rw [hΦ (π ω)]
  simp only [ha, hb]

/-- Covariant hierarchies pull back. -/
theorem isCovariantHierarchy_comp (ha : ∀ ω, a₁ (π ω) = a ω)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) {H₁ : Ω₁ → Set (Label d)}
    (h : IsCovariantHierarchy a₁ bs₁ H₁) : IsCovariantHierarchy a bs (fun ω => H₁ (π ω)) := by
  obtain ⟨Ψ, hΨ, hshift⟩ := h
  refine ⟨Ψ, fun ω => ?_, hshift⟩
  show H₁ (π ω) = _
  rw [hΨ (π ω)]
  simp only [ha, hb]

variable [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω}

/-- Joint stationarity with jointly measurable fields pulls back along `π`. -/
theorem isJointlyStationary_comp (hπ : Measurable π) (ha : ∀ ω, a₁ (π ω) = a ω)
    (hb : ∀ m ω, bs₁ m (π ω) = bs m ω) (h₁ : IsRandomEnvironment a₁ bs₁) {ι : Type*}
    {F₁ : ι → Ω₁ → PDE.Vec d → ℝ} (hF₁ : ∀ i, Measurable (Function.uncurry (F₁ i)))
    (h : IsJointlyStationary (P.map π) a₁ bs₁ F₁) :
    IsJointlyStationary P a bs (fun i ω => F₁ i (π ω)) := by
  intro z
  have hs : Measurable fun p : Ω₁ × PDE.Vec d => (p.1, p.2 + latticePoint z) :=
    measurable_fst.prodMk (measurable_snd.add_const _)
  have hA : Measurable (Function.uncurry fun ω₁ x => a₁ ω₁ (x + latticePoint z)) := h₁.1.comp hs
  have hB : ∀ m, Measurable (Function.uncurry fun ω₁ x => bs₁ m ω₁ (x + latticePoint z)) :=
    fun m => (h₁.2 m).comp hs
  have hG : Measurable fun ω₁ =>
      (restrictField Set.univ (shiftField z (a₁ ω₁)) (fun k => shiftField z (bs₁ k ω₁)),
        fun (i : ι) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) =>
          ∫ x in E.1, shiftField z (F₁ i ω₁) x) := by
    refine (measurable_restrictField hA hB _).prodMk (measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun E => ?_)
    exact measurable_integral_param ((hF₁ i).comp hs) E.1
  have hG0 : Measurable fun ω₁ =>
      (restrictField Set.univ (a₁ ω₁) (fun k => bs₁ k ω₁),
        fun (i : ι) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) => ∫ x in E.1, F₁ i ω₁ x) :=
    (measurable_restrictField h₁.1 h₁.2 _).prodMk (measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun E => measurable_integral_param (hF₁ i) E.1)
  have h' := h z
  rw [Measure.map_map hG hπ, Measure.map_map hG0 hπ] at h'
  convert h' using 2 <;> funext ω <;> simp [Function.comp, ha, hb, shiftField]

end IsotropicDrift.UniverseTransfer

end
