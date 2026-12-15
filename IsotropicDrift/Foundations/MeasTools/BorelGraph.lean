/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The Borel graph theorem and unique-witness selections

Adapters of the Lusin–Souslin theorem (Kechris, *Classical descriptive set theory*, 14.12 and 15.1):

* a map between standard Borel spaces with measurable graph is measurable;
* a measurable relation with exactly one point in each fibre is the graph of a measurable map,
  and the domain of a partially defined such relation is measurable;
* a solution map characterised by countably many equations, each continuous on the pieces of a
  countable measurable cover of the data, is measurable (Section 13, the solution map of
  `u_γ`).

These replace the Tarski–Seidenberg principle for every unique-witness definition (nearest point,
vector of least norm, unique solution).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations

variable {X Y : Type*}

section StandardBorel

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Lusin–Souslin: if the fibres of a measurable set `S` over `X` have at most one point, then the
projection of `S` to `X` is measurable. -/
theorem measurableSet_fst_image_of_unique [StandardBorelSpace X] [StandardBorelSpace Y]
    {S : Set (X × Y)} (hS : MeasurableSet S)
    (h : ∀ x y y', (x, y) ∈ S → (x, y') ∈ S → y = y') :
    MeasurableSet (Prod.fst '' S) := by
  refine hS.image_of_measurable_injOn measurable_fst ?_
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq (hx : x = x')
  subst hx
  rw [h x y y' hp hq]

/-- **Borel graph theorem** for standard Borel spaces. -/
theorem measurable_of_borel_graph_standardBorel [StandardBorelSpace X] [StandardBorelSpace Y]
    (f : X → Y) (hg : MeasurableSet {p : X × Y | p.2 = f p.1}) : Measurable f := by
  intro U hU
  have hEq : f ⁻¹' U = Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨hy, hyU⟩, rfl⟩
      have hy' : y = f x' := hy
      subst hy'
      exact hyU
  rw [hEq]
  refine measurableSet_fst_image_of_unique (hg.inter (measurable_snd hU)) ?_
  intro x y y' h h'
  exact h.1.trans h'.1.symm

/-- A measurable relation with exactly one point in each fibre is the graph of a measurable map
(standard Borel version). -/
theorem measurable_of_unique_witness_standardBorel [StandardBorelSpace X] [StandardBorelSpace Y]
    (S : Set (X × Y)) (hS : MeasurableSet S) (h : ∀ x, ∃! y, (x, y) ∈ S) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x, f x) ∈ S := by
  choose f hf huniq using h
  refine ⟨f, measurable_of_borel_graph_standardBorel f ?_, hf⟩
  have hEq : {p : X × Y | p.2 = f p.1} = S := by
    ext ⟨x, y⟩
    constructor
    · intro hy
      have hy' : y = f x := hy
      rw [hy']
      exact hf x
    · intro hy
      exact huniq x y hy
  rwa [hEq]

/-- Unique witnesses over a measurable domain `D`: there is a measurable map on all of `X` which
selects the unique witness at each point of `D`. -/
theorem exists_measurable_of_unique_witness_on [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty Y] {D : Set X} (hD : MeasurableSet D) (S : Set (X × Y)) (hS : MeasurableSet S)
    (h : ∀ x ∈ D, ∃! y, (x, y) ∈ S) :
    ∃ f : X → Y, Measurable f ∧ ∀ x ∈ D, (x, f x) ∈ S := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let T : Set (X × Y) := (S ∩ Prod.fst ⁻¹' D) ∪ (Prod.fst ⁻¹' Dᶜ ∩ Prod.snd ⁻¹' {y₀})
  have hT : MeasurableSet T :=
    (hS.inter (measurable_fst hD)).union
      ((measurable_fst hD.compl).inter (measurable_snd (measurableSet_singleton y₀)))
  have hTu : ∀ x, ∃! y, (x, y) ∈ T := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨y, hy, huniq⟩ := h x hx
      refine ⟨y, Or.inl ⟨hy, hx⟩, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact huniq z hz.1
      · exact absurd hx hz.1
    · refine ⟨y₀, Or.inr ⟨hx, rfl⟩, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact absurd hz.2 hx
      · exact hz.2
  obtain ⟨f, hf, hfT⟩ := measurable_of_unique_witness_standardBorel T hT hTu
  refine ⟨f, hf, fun x hx => ?_⟩
  rcases hfT x with h' | h'
  · exact h'.1
  · exact absurd hx h'.1

end StandardBorel

section Polish

/-- **Borel graph theorem** (Kechris 14.12) for Polish spaces. -/
theorem measurable_of_borel_graph
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] (f : X → Y)
    (hg : MeasurableSet {p : X × Y | p.2 = f p.1}) : Measurable f :=
  measurable_of_borel_graph_standardBorel f hg

/-- A Borel relation between Polish spaces with exactly one point in each fibre is the graph of a
Borel map. -/
theorem measurable_of_unique_witness
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (S : Set (X × Y)) (hS : MeasurableSet S) (h : ∀ x, ∃! y, (x, y) ∈ S) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x, f x) ∈ S :=
  measurable_of_unique_witness_standardBorel S hS h

end Polish

/-- A solution map characterised by countably many real equations, each of which is continuous on
`K j × Y` for the pieces `K j` of a countable measurable cover of the data space `X`, is
measurable. This is the form used for the weak formulation of a uniquely solvable linear problem
whose coefficients range over a countable union of closed sets (Section 13). -/
theorem measurable_of_countable_equations {ι κ : Type*} [Countable ι] [Countable κ]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [StandardBorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : κ → Set X) (hK : ∀ j, MeasurableSet (K j)) (hcover : ∀ x, ∃ j, x ∈ K j)
    (Φ : ι → X × Y → ℝ) (hΦ : ∀ i j, ContinuousOn (Φ i) (K j ×ˢ univ))
    (f : X → Y) (hf : ∀ x y, y = f x ↔ ∀ i, Φ i (x, y) = 0) : Measurable f := by
  refine measurable_of_borel_graph_standardBorel f ?_
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hall : {p : X × Y | p.2 = f p.1} = univ := by
      ext ⟨x, y⟩
      simpa using (hf x y).2 fun i => (hι.false i).elim
    rw [hall]
    exact MeasurableSet.univ
  have : Nonempty ι := ⟨i₀⟩
  have hEq : {p : X × Y | p.2 = f p.1}
      = ⋃ j, ⋂ i, {p : X × Y | p ∈ K j ×ˢ (univ : Set Y) ∧ Φ i p = 0} := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := hcover x
      exact ⟨j, fun i => ⟨hj, (hf x y).1 hy i⟩⟩
    · rintro ⟨j, hj⟩
      exact (hf x y).2 fun i => (hj i).2
  rw [hEq]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iInter fun i => ?_
  have hs : MeasurableSet (K j ×ˢ (univ : Set Y)) := (hK j).prod MeasurableSet.univ
  have hres : Measurable ((K j ×ˢ (univ : Set Y)).domRestrict (Φ i)) :=
    (hΦ i j).domRestrict.measurable
  have himg : {p : X × Y | p ∈ K j ×ˢ (univ : Set Y) ∧ Φ i p = 0}
      = Subtype.val '' ((K j ×ˢ (univ : Set Y)).domRestrict (Φ i) ⁻¹' {0}) := by
    ext p
    constructor
    · rintro ⟨hp, h0⟩
      exact ⟨⟨p, hp⟩, h0, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
  rw [himg]
  exact hs.subtype_image (hres (measurableSet_singleton 0))

end IsotropicDrift.Foundations
