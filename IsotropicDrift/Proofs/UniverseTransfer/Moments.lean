/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Proofs.UniverseTransfer.Measurability

/-!
# Pulling the density moment and cube integrals back along `π : Ω → Ω₁`

`densityMoment` involves suprema over a continuum of points.  For fields which are continuous and
positive for almost every realization they equal suprema over a countable dense set of the cube,
so the integrand is almost-everywhere measurable and `lintegral_map'` applies.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UniverseTransfer

/-- For continuous `f`, a supremum over `S` is the supremum over any dense subset of `S`. -/
theorem iSup_mem_eq_of_dense {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞}
    (hf : Continuous f) {S t : Set X} (hts : t ⊆ S) (hSt : S ⊆ closure t) :
    (⨆ x ∈ S, f x) = ⨆ x ∈ t, f x := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => le_iSup₂_of_le x (hts hx) le_rfl)
  have himg : f '' t ⊆ Set.Iic (⨆ y ∈ t, f y) := by
    rintro _ ⟨y, hy, rfl⟩
    exact le_iSup₂ (f := fun y _ => f y) y hy
  have h1 : f x ∈ closure (f '' t) := image_closure_subset_closure_image hf ⟨x, hSt hx, rfl⟩
  exact closure_minimal himg isClosed_Iic h1

variable {d : ℕ} {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {π : Ω → Ω₁}
  {P : Measure Ω}

/-- The density moment pulls back, for jointly measurable fields that are continuous and positive
almost surely. -/
theorem densityMoment_comp (hπ : Measurable π) {ρ₁ : Ω₁ → PDE.Vec d → ℝ}
    (hρ : Measurable (Function.uncurry ρ₁))
    (hcont : ∀ᵐ ω₁ ∂(P.map π), Continuous (ρ₁ ω₁) ∧ ∀ x, 0 < ρ₁ ω₁ x) (Υ : ℕ) :
    densityMoment P (fun ω => ρ₁ (π ω)) Υ = densityMoment (P.map π) ρ₁ Υ := by
  obtain ⟨t, hts, htc, hSt⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (triadicCube d 0)).exists_countable_dense_subset
  have hsec : ∀ x : PDE.Vec d, Measurable fun ω₁ => ρ₁ ω₁ x :=
    fun x => hρ.comp measurable_prodMk_right
  let g : Ω₁ → ℝ≥0∞ := fun ω₁ =>
    (⨆ x ∈ triadicCube d 0, ENNReal.ofReal (ρ₁ ω₁ x ^ Υ)) +
      ⨆ x ∈ triadicCube d 0, ENNReal.ofReal ((ρ₁ ω₁ x)⁻¹ ^ Υ)
  let g' : Ω₁ → ℝ≥0∞ := fun ω₁ =>
    (⨆ x ∈ t, ENNReal.ofReal (ρ₁ ω₁ x ^ Υ)) + ⨆ x ∈ t, ENNReal.ofReal ((ρ₁ ω₁ x)⁻¹ ^ Υ)
  have hg' : Measurable g' := by
    refine Measurable.add (Measurable.biSup t htc fun x _ => ?_)
      (Measurable.biSup t htc fun x _ => ?_)
    · exact ENNReal.measurable_ofReal.comp ((hsec x).pow_const Υ)
    · exact ENNReal.measurable_ofReal.comp ((hsec x).inv.pow_const Υ)
  have hae : g =ᵐ[P.map π] g' := by
    filter_upwards [hcont] with ω₁ ⟨hc, hp⟩
    have h1 : Continuous fun x => ENNReal.ofReal (ρ₁ ω₁ x ^ Υ) :=
      ENNReal.continuous_ofReal.comp (hc.pow Υ)
    have h2 : Continuous fun x => ENNReal.ofReal ((ρ₁ ω₁ x)⁻¹ ^ Υ) :=
      ENNReal.continuous_ofReal.comp ((hc.inv₀ fun x => (hp x).ne').pow Υ)
    simp only [g, g', iSup_mem_eq_of_dense h1 hts hSt, iSup_mem_eq_of_dense h2 hts hSt]
  have hg : AEMeasurable g (P.map π) := ⟨g', hg', hae⟩
  unfold densityMoment
  exact (lintegral_map' hg hπ.aemeasurable).symm

/-- The cube integral of a jointly measurable density pulls back. -/
theorem lintegral_cube_comp (hπ : Measurable π) {ρ₁ : Ω₁ → PDE.Vec d → ℝ}
    (hρ : Measurable (Function.uncurry ρ₁)) (S : Set (PDE.Vec d)) :
    ∫⁻ ω, (∫⁻ x in S, ENNReal.ofReal (ρ₁ (π ω) x)) ∂P =
      ∫⁻ ω₁, (∫⁻ x in S, ENNReal.ofReal (ρ₁ ω₁ x)) ∂(P.map π) := by
  have hm : Measurable fun ω₁ => ∫⁻ x in S, ENNReal.ofReal (ρ₁ ω₁ x) :=
    measurable_lintegral_param (F := fun q => ENNReal.ofReal (ρ₁ q.1 q.2))
      (ENNReal.measurable_ofReal.comp hρ) S
  exact (lintegral_map hm hπ).symm

end IsotropicDrift.UniverseTransfer

end
