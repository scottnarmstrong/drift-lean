/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Blackwell's theorem

Let `X` be a measurable space which is covered, up to indistinguishability, by a measurable map
from a standard Borel space, and let `G` be a countably generated sub-σ-algebra of `X`. A
measurable set of `X` which is a union of atoms of `G` belongs to `G`. The proof separates two
disjoint analytic sets by the Lusin separation theorem.
-/

public section

open MeasureTheory Set MeasurableSpace

namespace IsotropicDrift.Foundations

variable {X Z : Type*} [mX : MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **Blackwell's theorem**, event form. `π : Z → X` is a measurable map from a standard Borel
space which meets every atom of `X`; a measurable set `A` which does not separate points that
the countably generated σ-algebra `G ≤ mX` cannot separate belongs to `G`. -/
theorem blackwell_measurableSet_of_saturated (G : MeasurableSpace X)
    (hGc : @CountablyGenerated X G) (hG : G ≤ mX) (π : Z → X) (hπ : Measurable[_, mX] π)
    (hsurj : ∀ x : X, ∃ z : Z, ∀ s : Set X, MeasurableSet[mX] s → (x ∈ s ↔ π z ∈ s))
    {A : Set X} (hA : MeasurableSet[mX] A)
    (hsat : ∀ x y : X, (∀ s : Set X, MeasurableSet[G] s → (x ∈ s ↔ y ∈ s)) → (x ∈ A ↔ y ∈ A)) :
    MeasurableSet[G] A := by
  classical
  obtain ⟨b, hbc, hbG⟩ := hGc.isCountablyGenerated
  obtain ⟨e, he⟩ : ∃ e : ℕ → Set X, range e = insert ∅ b :=
    (hbc.insert ∅).exists_eq_range (insert_nonempty _ _) |>.imp fun _ h => h.symm
  have hegen : G = generateFrom (range e) := by
    rw [he, MeasurableSpace.generateFrom_insert_empty]
    exact hbG
  have heG : ∀ n, MeasurableSet[G] (e n) := fun n => by
    rw [hegen]
    exact measurableSet_generateFrom (mem_range_self n)
  let h : X → ℕ → Bool := fun x n => decide (x ∈ e n)
  have hhG : Measurable[G] h := by
    let : MeasurableSpace X := G
    refine Measurable.of_eval fun n => ?_
    refine measurable_to_countable' fun t => ?_
    cases t
    · have : (fun x => h x n) ⁻¹' {false} = (e n)ᶜ := by
        ext x
        simp [h]
      rw [this]
      exact (heG n).compl
    · have : (fun x => h x n) ⁻¹' {true} = e n := by
        ext x
        simp [h]
      rw [this]
      exact heG n
  -- points with the same code lie in the same atom of `G`
  have hatom : ∀ x y : X, h x = h y → ∀ s : Set X, MeasurableSet[G] s → (x ∈ s ↔ y ∈ s) := by
    intro x y hxy s hs
    rw [hegen] at hs
    induction s, hs using generateFrom_induction with
    | hC t ht =>
      obtain ⟨n, rfl⟩ := ht
      exact decide_eq_decide.mp (congrFun hxy n)
    | empty => simp
    | compl t _ ih => exact not_congr ih
    | iUnion f _ ih =>
      simp only [mem_iUnion]
      exact exists_congr ih
  have hh : Measurable[mX] h := hhG.mono hG le_rfl
  have hcomp : Measurable (h ∘ π) := hh.comp hπ
  have h1 : AnalyticSet ((h ∘ π) '' (π ⁻¹' A)) := (hπ hA).analyticSet_image hcomp
  have h2 : AnalyticSet ((h ∘ π) '' (π ⁻¹' Aᶜ)) := (hπ hA.compl).analyticSet_image hcomp
  have hdisj : Disjoint ((h ∘ π) '' (π ⁻¹' A)) ((h ∘ π) '' (π ⁻¹' Aᶜ)) := by
    rw [Set.disjoint_left]
    rintro c ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
    exact hz' ((hsat _ _ (hatom _ _ heq)).mpr hz)
  obtain ⟨C, hsub, hC, hCm⟩ := h1.measurablySeparable h2 hdisj
  have hAC : A = h ⁻¹' C := by
    ext x
    obtain ⟨z, hz⟩ := hsurj x
    have hxz : h x = h (π z) := by
      funext n
      exact decide_eq_decide.mpr (hz _ (hG _ (heG n)))
    constructor
    · intro hx
      rw [mem_preimage, hxz]
      exact hsub ⟨z, (hz A hA).mp hx, rfl⟩
    · intro hx
      by_contra hxA
      rw [mem_preimage, hxz] at hx
      exact Set.disjoint_left.mp hC ⟨z, fun hzA => hxA ((hz A hA).mpr hzA), rfl⟩ hx
  rw [hAC]
  exact hhG hCm

end IsotropicDrift.Foundations

end
