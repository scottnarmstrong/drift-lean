/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurability of infima, suprema and existential tests

The tests of the paper's constructions are quantified over continuous parameters. This file
reduces them to countable operations.

* `measurable_iInf_countable_of_continuous`, `measurable_iSup_countable_of_continuous`: an
  infimum (supremum) over a topological parameter space of a family which is continuous in the
  parameter and measurable on a countable dense set is measurable (Section 6, the minima
  defining `A(U;c)`; Section 14, suprema of continuous representatives).
* `measurableSet_exists_mem_isOpen`: an existential test with an open predicate
  (Section 8, segment parameters on rationals).
* `measurableSet_exists_le_of_compact`: an existential test over a compact parameter space with a
  closed inequality.
* `measurable_of_closed_projection`, `measurableSet_exists_mem_of_isClosed`: projections of
  closed sets along compact or σ-compact fibres.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace IsotropicDrift.Foundations

variable {α T β : Type*} [MeasurableSpace α] [TopologicalSpace T]

section Order

variable [TopologicalSpace β] [ConditionallyCompleteLinearOrder β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]

/-- The infimum over `T` of a family which is continuous in `t ∈ T` and measurable in `a` for `t`
in a countable dense set `D`. No boundedness is needed: an unbounded infimum takes the junk value
of the order on both sides. -/
theorem measurable_iInf_countable_of_continuous {D : Set T} (hD : Dense D) (hDc : D.Countable)
    (F : α → T → β) (hmeas : ∀ t ∈ D, Measurable fun a => F a t)
    (hcont : ∀ a, Continuous (F a)) : Measurable fun a => ⨅ t, F a t := by
  have : Countable D := hDc.to_subtype
  have hEq : (fun a => ⨅ t, F a t) = fun a => ⨅ t : D, F a t :=
    funext fun a => (hD.ciInf' (hcont a)).symm
  rw [hEq]
  exact Measurable.iInf fun t => hmeas t t.2

/-- The supremum version of `measurable_iInf_countable_of_continuous`. -/
theorem measurable_iSup_countable_of_continuous {D : Set T} (hD : Dense D) (hDc : D.Countable)
    (F : α → T → β) (hmeas : ∀ t ∈ D, Measurable fun a => F a t)
    (hcont : ∀ a, Continuous (F a)) : Measurable fun a => ⨆ t, F a t := by
  have : Countable D := hDc.to_subtype
  have hEq : (fun a => ⨆ t, F a t) = fun a => ⨆ t : D, F a t :=
    funext fun a => (hD.ciSup' (hcont a)).symm
  rw [hEq]
  exact Measurable.iSup fun t => hmeas t t.2

/-- Infimum of a Carathéodory family over a separable parameter space. -/
theorem measurable_iInf_of_continuous [SeparableSpace T] (F : α → T → β)
    (hmeas : ∀ t, Measurable fun a => F a t) (hcont : ∀ a, Continuous (F a)) :
    Measurable fun a => ⨅ t, F a t := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense T
  exact measurable_iInf_countable_of_continuous hD hDc F (fun t _ => hmeas t) hcont

/-- Supremum of a Carathéodory family over a separable parameter space. -/
theorem measurable_iSup_of_continuous [SeparableSpace T] (F : α → T → β)
    (hmeas : ∀ t, Measurable fun a => F a t) (hcont : ∀ a, Continuous (F a)) :
    Measurable fun a => ⨆ t, F a t := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense T
  exact measurable_iSup_countable_of_continuous hD hDc F (fun t _ => hmeas t) hcont

/-- A closed existential test over a compact parameter space: `∃ y, F a y ≤ c a`, with `F`
continuous in `y` and measurable in `a`. Several closed constraints are combined by taking `max`. -/
theorem measurableSet_exists_le_of_compact [CompactSpace T] [SeparableSpace T] (F : α → T → β)
    (hmeas : ∀ t, Measurable fun a => F a t) (hcont : ∀ a, Continuous (F a)) {c : α → β}
    (hc : Measurable c) : MeasurableSet {a | ∃ t, F a t ≤ c a} := by
  rcases isEmpty_or_nonempty T with hT | hT
  · have : {a | ∃ t, F a t ≤ c a} = ∅ := by
      ext a
      simp
    rw [this]
    exact MeasurableSet.empty
  have hEq : {a | ∃ t, F a t ≤ c a} = {a | (⨅ t, F a t) ≤ c a} := by
    ext a
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hcont a).continuousOn
    have hmin : ∀ t, F a t₀ ≤ F a t := fun t => ht₀ (mem_univ t)
    have hbdd : BddBelow (range (F a)) := ⟨F a t₀, by
      rintro _ ⟨t, rfl⟩
      exact hmin t⟩
    constructor
    · rintro ⟨t, ht⟩
      exact (ciInf_le hbdd t).trans ht
    · intro h
      exact ⟨t₀, (le_ciInf hmin).trans h⟩
  rw [hEq]
  exact measurableSet_le (measurable_iInf_of_continuous F hmeas hcont) hc

end Order

/-- An open existential test: `∃ t, G a t ∈ U` with `U` open, `G` continuous in `t` and measurable
in `a` for `t` in a countable dense set `D`. -/
theorem measurableSet_exists_mem_isOpen {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {D : Set T} (hD : Dense D) (hDc : D.Countable) (G : α → T → Z)
    (hmeas : ∀ t ∈ D, Measurable fun a => G a t) (hcont : ∀ a, Continuous (G a)) {U : Set Z}
    (hU : IsOpen U) : MeasurableSet {a | ∃ t, G a t ∈ U} := by
  have hEq : {a | ∃ t, G a t ∈ U} = ⋃ t ∈ D, (fun a => G a t) ⁻¹' U := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨s, hsU, hsD⟩ := hD.inter_open_nonempty _ (hU.preimage (hcont a)) ⟨t, ht⟩
      exact ⟨s, hsD, hsU⟩
    · rintro ⟨t, -, ht⟩
      exact ⟨t, ht⟩
  rw [hEq]
  exact MeasurableSet.biUnion hDc fun t ht => hmeas t ht hU.measurableSet

/-- The projection along a σ-compact factor of a closed set is measurable (it is an `F_σ` set). -/
theorem measurable_of_closed_projection {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y] {C : Set (X × Y)}
    (hC : IsClosed C) : MeasurableSet (Prod.fst '' C) := by
  have hEq : Prod.fst '' C
      = ⋃ n, (Prod.fst : X × compactCovering Y n → X) ''
          ((fun p : X × compactCovering Y n => (p.1, (p.2 : Y))) ⁻¹' C) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨x', y⟩, hp, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact ⟨n, (x', ⟨y, hn⟩), hp, rfl⟩
    · rintro ⟨n, p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : Y)), hp, rfl⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  have : CompactSpace (compactCovering Y n) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y n)
  exact isClosedMap_fst_of_compactSpace _ (hC.preimage (by fun_prop))

/-- A closed existential test with measurably varying parameters: `∃ y, (g a, y) ∈ C`, with `C`
closed and `y` ranging over a σ-compact space (for instance a compact box, or `ℝ^d`). -/
theorem measurableSet_exists_mem_of_isClosed {Z Y : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [TopologicalSpace Y] [SigmaCompactSpace Y]
    {g : α → Z} (hg : Measurable g) {C : Set (Z × Y)} (hC : IsClosed C) :
    MeasurableSet {a | ∃ y, (g a, y) ∈ C} := by
  have hEq : {a | ∃ y, (g a, y) ∈ C} = g ⁻¹' (Prod.fst '' C) := by
    ext a
    simp
  rw [hEq]
  exact hg (measurable_of_closed_projection hC)

end IsotropicDrift.Foundations
