/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Product-measurable sets and functions depend on countably many measurable sets

A set in `m ⊗ mE` lies in `m₀ ⊗ mE` for a countably generated `m₀ ≤ m`; hence a product-measurable
map into a countably generated space factors through a measurable map `Ω → (ℕ → Bool)`
(Doob–Dynkin on the Cantor space), exactly in the product variable.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UniverseTransfer

universe u

variable {Ω : Type u} {E : Type*}

/-- Sets of the product σ-algebra depend on countably many measurable sets of the first factor. -/
theorem exists_countable_support_prod [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {T : Set (Ω × E)} (hT : MeasurableSet T) :
    ∃ s : ℕ → Set Ω, (∀ k, MeasurableSet (s k)) ∧
      MeasurableSet[@Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range s)) mE] T := by
  rw [← generateFrom_prod] at hT
  induction hT with
  | basic t ht =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    refine ⟨fun _ => A, fun _ => hA, ?_⟩
    have hA' : MeasurableSet[MeasurableSpace.generateFrom (range fun _ : ℕ => A)] A :=
      MeasurableSpace.measurableSet_generateFrom ⟨0, rfl⟩
    exact @MeasurableSet.prod Ω E (MeasurableSpace.generateFrom (range fun _ : ℕ => A)) mE _ _ hA' hB
  | empty => exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty, @MeasurableSet.empty _ (@Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range fun _ : ℕ => (∅ : Set Ω))) mE)⟩
  | compl t _ ih =>
    obtain ⟨s, hs, hts⟩ := ih
    exact ⟨s, hs, @MeasurableSet.compl _ _ (@Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range s)) mE) hts⟩
  | iUnion f _ ih =>
    choose s hs hfs using ih
    refine ⟨fun k => s k.unpair.1 k.unpair.2, fun k => hs _ _, ?_⟩
    refine @MeasurableSet.iUnion _ _ (@Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range fun k : ℕ => s k.unpair.1 k.unpair.2)) mE) _ _ fun n => ?_
    have hle : MeasurableSpace.generateFrom (range (s n)) ≤
        MeasurableSpace.generateFrom (range fun k : ℕ => s k.unpair.1 k.unpair.2) := by
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨Nat.pair n k, by simp⟩
    have hle' : @Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range (s n))) mE ≤
        @Prod.instMeasurableSpace Ω E
          (MeasurableSpace.generateFrom (range fun k : ℕ => s k.unpair.1 k.unpair.2)) mE :=
      sup_le_sup_right (MeasurableSpace.comap_mono hle) _
    exact hle' _ (hfs n)


open Classical in
/-- The Cantor-space coordinates of a sequence of sets. -/
noncomputable def cantorCoord (g : ℕ → Set Ω) (ω : Ω) : ℕ → Bool :=
  fun k => decide (ω ∈ g k)

theorem cantorCoord_apply (g : ℕ → Set Ω) (ω : Ω) (k : ℕ) :
    cantorCoord g ω k = true ↔ ω ∈ g k := by
  simp [cantorCoord]

theorem measurable_cantorCoord [MeasurableSpace Ω] (g : ℕ → Set Ω)
    (hg : ∀ k, MeasurableSet (g k)) : Measurable (cantorCoord g) := by
  refine measurable_pi_iff.2 fun k => measurable_to_bool ?_
  have : (fun ω => cantorCoord g ω k) ⁻¹' {true} = g k := by
    ext ω
    simpa using cantorCoord_apply g ω k
  rw [this]
  exact hg k


/-- Doob–Dynkin on the Cantor space, in the product variable: a product-measurable map into a
standard Borel space factors exactly through `(π ω, x)` for a measurable `π : Ω → (ℕ → Bool)`,
and a given measurable `Z` is a preimage under `π`. -/
theorem exists_cantor_factorization [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {f : Ω × E → Y} (hf : Measurable f) {Z : Set Ω} (hZ : MeasurableSet Z) :
    ∃ (π : Ω → ℕ → Bool) (f' : (ℕ → Bool) × E → Y) (Z' : Set (ℕ → Bool)),
      Measurable π ∧ Measurable f' ∧ (∀ ω x, f (ω, x) = f' (π ω, x)) ∧ MeasurableSet Z' ∧
        Z = π ⁻¹' Z' := by
  obtain ⟨b, hbc, hb⟩ := (inferInstance : MeasurableSpace.CountablyGenerated Y).isCountablyGenerated
  have hsup : ∀ t : b, ∃ s : ℕ → Set Ω, (∀ k, MeasurableSet (s k)) ∧
      MeasurableSet[@Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range s)) mE]
        (f ⁻¹' (t : Set Y)) := by
    intro t
    refine exists_countable_support_prod (hf ?_)
    rw [hb]
    exact MeasurableSpace.measurableSet_generateFrom t.2
  choose s hs hst using hsup
  let 𝒮 : Set (Set Ω) := {Z} ∪ ⋃ t : b, range (s t)
  have h𝒮c : 𝒮.Countable := by
    have : Countable b := hbc.to_subtype
    exact (Set.countable_singleton Z).union (Set.countable_iUnion fun t => Set.countable_range _)
  have h𝒮n : 𝒮.Nonempty := ⟨Z, Or.inl rfl⟩
  obtain ⟨g, hg⟩ := h𝒮c.exists_eq_range h𝒮n
  have hgm : ∀ k, MeasurableSet (g k) := by
    intro k
    have : g k ∈ 𝒮 := by rw [hg]; exact ⟨k, rfl⟩
    rcases this with h | h
    · rw [h]; exact hZ
    · obtain ⟨t, k', hk'⟩ := Set.mem_iUnion.1 h
      rw [← hk']
      exact hs t k'
  let π := cantorCoord g
  have hπ : Measurable π := measurable_cantorCoord g hgm
  have hle : MeasurableSpace.generateFrom (range g) ≤ MeasurableSpace.comap π (inferInstance : MeasurableSpace (ℕ → Bool)) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨{ω₀ | ω₀ k = true}, ?_, ?_⟩
    · exact (measurable_pi_apply k : Measurable fun ω₀ : ℕ → Bool => ω₀ k) (measurableSet_singleton true)
    · ext ω
      simpa using cantorCoord_apply g ω k
  have hprod : @Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range g)) mE ≤
      MeasurableSpace.comap (Prod.map π id) Prod.instMeasurableSpace := by
    show MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd mE ≤
      MeasurableSpace.comap (Prod.map π id)
        (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd mE)
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine sup_le_sup ?_ le_rfl
    have h1 : (Prod.fst ∘ Prod.map π id : Ω × E → ℕ → Bool) = π ∘ Prod.fst := rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hle
  have hfg : Measurable[@Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range g)) mE] f := by
    rw [measurable_iff_comap_le, hb, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle1 : @Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range (s ⟨t, ht⟩))) mE ≤
        @Prod.instMeasurableSpace Ω E (MeasurableSpace.generateFrom (range g)) mE := by
      refine sup_le_sup_right (MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_mono ?_)) _
      rw [← hg]
      intro A hA
      exact Or.inr (Set.mem_iUnion.2 ⟨⟨t, ht⟩, hA⟩)
    exact hle1 _ (hst ⟨t, ht⟩)
  have hfm : Measurable[MeasurableSpace.comap (Prod.map π id) Prod.instMeasurableSpace] f :=
    hfg.mono hprod le_rfl
  obtain ⟨f', hf', hff'⟩ := hfm.exists_eq_measurable_comp
  obtain ⟨k₀, hk₀⟩ : Z ∈ range g := by rw [← hg]; exact Or.inl rfl
  refine ⟨π, f', {ω₀ | ω₀ k₀ = true}, hπ, hf', ?_, ?_, ?_⟩
  · intro ω x
    exact congrFun hff' (ω, x)
  · exact (measurable_pi_apply k₀ : Measurable fun ω₀ : ℕ → Bool => ω₀ k₀) (measurableSet_singleton true)
  · ext ω
    rw [← hk₀]
    exact (cantorCoord_apply g ω k₀).symm

end IsotropicDrift.UniverseTransfer

end
