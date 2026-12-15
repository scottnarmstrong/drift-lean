/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.Constants

/-! # Combining the quantifier prefixes of the cited statements -/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem eventuallyDim_and {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    (h1 : EventuallyDim d Φ) (h2 : EventuallyDim d Ψ) :
    EventuallyDim d fun K E => Φ K E ∧ Ψ K E := by
  unfold EventuallyDim at *
  filter_upwards [h1, h2] with γA h1 h2
  filter_upwards [h1, h2] with cEff h1 h2
  filter_upwards [h1, h2] with rSep h1 h2
  filter_upwards [h1, h2] with cShell h1 h2
  filter_upwards [h1, h2] with cB h1 h2
  filter_upwards [h1, h2] with cCap h1 h2
  filter_upwards [h1, h2] with cDep h1 h2
  filter_upwards [h1, h2] with c0 h1 h2
  intro K e1 e2 e3 e4 e5 E e6 e7 e8
  exact ⟨h1 K e1 e2 e3 e4 e5 E e6 e7 e8, h2 K e1 e2 e3 e4 e5 E e6 e7 e8⟩

theorem eventuallyDim_mono {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    (h : ∀ K E, Φ K E → Ψ K E) (h1 : EventuallyDim d Φ) : EventuallyDim d Ψ := by
  unfold EventuallyDim at *
  refine h1.mono fun _ h1 => h1.mono fun _ h1 => h1.mono fun _ h1 => h1.mono fun _ h1 =>
    h1.mono fun _ h1 => h1.mono fun _ h1 => h1.mono fun _ h1 => h1.mono fun _ h1 => ?_
  intro K e1 e2 e3 e4 e5 E e6 e7 e8
  exact h K E (h1 K e1 e2 e3 e4 e5 E e6 e7 e8)

/-- Conditions on the contrast allowance and the annulus constant alone. -/
theorem eventuallyDim_of_cEff_cShell {c s : ℝ} (hc : 0 < c) :
    EventuallyDim d fun K _ => K.cEff ≤ c ∧ s ≤ K.cShell := by
  unfold EventuallyDim
  refine Eventually.of_forall fun γA => ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hc)] with cEff hcE
  refine Eventually.of_forall fun rSep => ?_
  filter_upwards [eventually_ge_atTop s] with cShell hcs
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ e2 _ e4 _ E _ _ _
  exact ⟨e2 ▸ hcE, e4 ▸ hcs⟩

theorem eventuallyScales_and {K : DimensionalConstants d} {α : ℝ}
    {Φ Ψ : ScaleParameters K α → ℝ → Prop} (h1 : EventuallyScales Φ) (h2 : EventuallyScales Ψ) :
    EventuallyScales fun S η => Φ S η ∧ Ψ S η := by
  unfold EventuallyScales at *
  filter_upwards [h1, h2] with m h1 h2
  filter_upwards [h1, h2] with η h1 h2
  exact fun S hS => ⟨h1 S hS, h2 S hS⟩

theorem eventuallyScales_mono {K : DimensionalConstants d} {α : ℝ}
    {Φ Ψ : ScaleParameters K α → ℝ → Prop} (h : ∀ S η, Φ S η → Ψ S η)
    (h1 : EventuallyScales Φ) : EventuallyScales Ψ :=
  h1.mono fun _ h1 => h1.mono fun η h1 S hS => h S η (h1 S hS)

/-- Conditions on the base exponent, together with any upper bound on `η`. -/
theorem eventuallyScales_of_base {K : DimensionalConstants d} {α : ℝ}
    {Φ : ScaleParameters K α → Prop} {η₀ : ℝ} (hη : 0 < η₀)
    (h : ∀ᶠ m in atTop, ∀ S : ScaleParameters K α, S.mBase = m → Φ S) :
    EventuallyScales (K := K) (α := α) fun S η => Φ S ∧ η ≤ η₀ := by
  unfold EventuallyScales
  filter_upwards [h] with m h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hη)] with η hηη
  exact fun S hS => ⟨h S hS, hηη⟩

theorem forHierarchyScales_and
    {Φ Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h1 : ForHierarchyScales d Φ) (h2 : ForHierarchyScales d Ψ) :
    ForHierarchyScales d fun K α S => Φ K α S ∧ Ψ K α S := by
  refine eventuallyDim_mono (fun K _ h α hα hαd => ?_) (eventuallyDim_and h1 h2)
  exact eventuallyScales_and (h.1 α hα hαd) (h.2 α hα hαd)

theorem forHierarchyScales_mono
    {Φ Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ∀ K α S, Φ K α S → Ψ K α S) (h1 : ForHierarchyScales d Φ) :
    ForHierarchyScales d Ψ :=
  eventuallyDim_mono (fun K _ h1 α hα hαd =>
    eventuallyScales_mono (fun S _ => h K α S) (h1 α hα hαd)) h1

end IsotropicDrift.Construction

end
