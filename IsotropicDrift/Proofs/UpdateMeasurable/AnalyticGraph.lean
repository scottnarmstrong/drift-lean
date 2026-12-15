/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Souslin's graph theorem: an analytic graph suffices

The Borel-graph route to the measurability of the update (Section 11) needs the
relation `UpdateRel` to be Borel only up to the existential quantifier over the intermediate data
`dat`.  A relation which is the projection of a Borel set along a Polish space of witnesses is
analytic, and a map between Polish spaces with an *analytic* graph is Borel (Souslin: a set which
is analytic with analytic complement is Borel).  So no uniqueness of the intermediate data
(trials `φ_{ν,z}`, corrections `w_{ν,D}`, …) is needed; the uniqueness of the output
(statement `update_exists_unique`) is all.

* `measurable_of_analytic_graph`: Polish `X`, `Y`, analytic graph ⟹ measurable.
* `measurable_of_borel_witness_graph`: the graph is the projection along a Polish space `W` of a
  Borel set `T ⊆ X × Y × W`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.UpdateMeasurable

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem analyticSet_inter {Z : Type*} [TopologicalSpace Z] [T2Space Z] {s t : Set Z}
    (hs : AnalyticSet s) (ht : AnalyticSet t) : AnalyticSet (s ∩ t) := by
  have := AnalyticSet.iInter (s := fun b : Bool => cond b s t) fun b => by cases b <;> simp [hs, ht]
  convert this using 1
  ext z
  simp only [mem_inter_iff, mem_iInter, Bool.forall_bool, Bool.cond_true, Bool.cond_false]
  exact and_comm

/-- **Souslin's graph theorem**: a map between Polish spaces whose graph is analytic is Borel. -/
theorem measurable_of_analytic_graph (f : X → Y)
    (hg : AnalyticSet {p : X × Y | p.2 = f p.1}) : Measurable f := by
  have key : ∀ U : Set Y, MeasurableSet U → AnalyticSet (f ⁻¹' U) := by
    intro U hU
    have h1 : AnalyticSet ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' U) :=
      analyticSet_inter hg (hU.preimage measurable_snd).analyticSet
    have h2 : Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' U) = f ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨⟨x', y⟩, ⟨hy, hyU⟩, rfl⟩
        have hy' : y = f x' := hy
        subst hy'
        exact hyU
      · intro hx
        exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    rw [← h2]
    exact h1.image_of_continuous continuous_fst
  intro U hU
  refine (key U hU).measurableSet_of_compl ?_
  have : (f ⁻¹' U)ᶜ = f ⁻¹' Uᶜ := rfl
  rw [this]
  exact key Uᶜ hU.compl

/-- The graph of `f` is the projection along a Polish space `W` of a Borel set `T`:
`y = f x ↔ ∃ w, (x, y, w) ∈ T`.  Then `f` is Borel. -/
theorem measurable_of_borel_witness_graph {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W] (f : X → Y) (T : Set (X × Y × W))
    (hT : MeasurableSet T) (hf : ∀ x y, y = f x ↔ ∃ w, (x, y, w) ∈ T) : Measurable f := by
  refine measurable_of_analytic_graph f ?_
  have h : {p : X × Y | p.2 = f p.1} = (fun q : X × Y × W => (q.1, q.2.1)) '' T := by
    ext ⟨x, y⟩
    constructor
    · intro hy
      obtain ⟨w, hw⟩ := (hf x y).1 hy
      exact ⟨(x, y, w), hw, rfl⟩
    · rintro ⟨⟨x', y', w⟩, hq, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact (hf _ _).2 ⟨w, hq⟩
  rw [h]
  exact hT.analyticSet.image_of_continuous (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

end IsotropicDrift.Proofs.UpdateMeasurable

end
