/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Open conditions on finitely many configuration points
-/

public section

open MeasureTheory Set TopologicalSpace

namespace IsotropicDrift.Construction

private theorem measurableSet_configuration_hits {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {F : Ω → Set Z}
    (hF : @Measurable Ω (Set Z) _ (configSigma Z) F)
    {E : Set Z} (hE : MeasurableSet E) :
    MeasurableSet {ω | (F ω ∩ E).Nonempty} := by
  have hcount : @Measurable (Set Z) ℕ∞ (configSigma Z) _ (fun C => (C ∩ E).encard) := by
    apply Measurable.of_comap_le
    unfold configSigma
    exact le_iSup_of_le E (le_iSup_of_le hE le_rfl)
  have hm := (hcount.comp hF) (measurableSet_singleton (0 : ℕ∞)).compl
  convert hm using 1
  ext ω
  exact Set.encard_ne_zero.symm

/-- An open condition on a parameter and a finite tuple of configuration points is measurable
after existentially quantifying the tuple. -/
theorem measurableSet_exists_configuration_tuple {Ω X Z : Type*}
    [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {p : Ω → X} (hp : Measurable p) {F : Ω → Set Z}
    (hF : @Measurable Ω (Set Z) _ (configSigma Z) F) (n : ℕ)
    {O : Set (X × (Fin n → Z))} (hO : IsOpen O) :
    MeasurableSet {ω | ∃ z : Fin n → Z, (∀ i, z i ∈ F ω) ∧ (p ω, z) ∈ O} := by
  classical
  let I := Fin n → countableBasis Z
  let box (b : I) : Set (Fin n → Z) := univ.pi (fun i => (b i).val)
  let U (b : I) : Set X := ⋃₀ {A | IsOpen A ∧ A ×ˢ box b ⊆ O}
  have hU (b : I) : IsOpen (U b) := isOpen_sUnion fun A hA => hA.1
  have hbox (b : I) : U b ×ˢ box b ⊆ O := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    obtain ⟨A, hA, huA⟩ := mem_sUnion.mp hu
    exact hA.2 ⟨huA, hz⟩
  have he : {ω | ∃ z : Fin n → Z, (∀ i, z i ∈ F ω) ∧ (p ω, z) ∈ O} =
      ⋃ b : I, (p ⁻¹' U b) ∩ ⋂ i, {ω | (F ω ∩ (b i).val).Nonempty} := by
    ext ω
    constructor
    · rintro ⟨z, hz, hpz⟩
      obtain ⟨A, V, hA, hV, hpA, hzV, hAV⟩ := isOpen_prod_iff.mp hO (p ω) z hpz
      have hbasis := isTopologicalBasis_pi (fun _ : Fin n =>
        (isBasis_countableBasis Z : IsTopologicalBasis (countableBasis Z)))
      obtain ⟨S, ⟨W, J, hW, rfl⟩, hzS, hSV⟩ := hbasis.exists_subset_of_mem_open hzV hV
      have hex (i : Fin n) : ∃ B ∈ countableBasis Z, z i ∈ B ∧ (i ∈ J → B ⊆ W i) := by
        by_cases hi : i ∈ J
        · exact ⟨W i, hW i hi, hzS i hi, fun _ => le_rfl⟩
        · obtain ⟨B, hB, hiB, _⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open
            (mem_univ (z i)) isOpen_univ
          exact ⟨B, hB, hiB, fun hj => (hi hj).elim⟩
      choose B hB hzB hBW using hex
      let b : I := fun i => ⟨B i, hB i⟩
      have hsub : box b ⊆ V := fun w hw =>
        hSV (fun i hi => hBW i hi (hw i (mem_univ i)))
      refine mem_iUnion.mpr ⟨b, mem_sUnion.mpr ⟨A, ⟨hA, ?_⟩, hpA⟩, mem_iInter.mpr ?_⟩
      · exact fun _ h => hAV ⟨h.1, hsub h.2⟩
      · intro i
        exact ⟨z i, hz i, hzB i⟩
    · intro hw
      obtain ⟨b, h₁, h₂⟩ := mem_iUnion.mp hw
      choose z hzF hzb using fun i => mem_iInter.mp h₂ i
      exact ⟨z, hzF, hbox b ⟨h₁, fun i _ => hzb i⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => (hp (hU b).measurableSet).inter
    (MeasurableSet.iInter fun i => measurableSet_configuration_hits hF
      ((isBasis_countableBasis Z).isOpen (b i).property).measurableSet)

end IsotropicDrift.Construction

end
