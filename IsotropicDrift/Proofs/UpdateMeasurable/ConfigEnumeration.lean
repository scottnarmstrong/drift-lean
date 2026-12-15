/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Proofs.Fill.ConfigurationEnumeration
public import IsotropicDrift.Proofs.UpdateMeasurable.BallUnionGraph
public import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig

/-!
# Measurable enumeration of a random locally finite configuration

A random configuration `F : Ω → Set Z`, measurable for `configSigma Z`, whose traces on the
pieces `W k` of a measurable partition of the marks are finite for every parameter, is listed by
a *countable* family of measurable maps `ℓ i : Ω → Z` with measurable membership events
`i ∈ S ω`: the point `ℓ (k, N, j) ω` is the `j`-th point, in a Borel order, of the trace
`F ω ∩ W k` on the event that this trace has exactly `N` points.  The listing is injective on `S ω`
and has image `F ω`.

Sums, products and quantifiers over the configuration become countable operations
(`finsum_mem_random`, countable unions of measurable events); this is the passage from the random
sets of labels, holes and records to the measurable random fields of
`Foundations/MeasFields`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.UpdateMeasurable

open IsotropicDrift IsotropicDrift.Construction

variable {Z : Type*} [MeasurableSpace Z] {Ω : Type*} [MeasurableSpace Ω]

/-- The countable index type of the enumeration: piece `k`, cardinality `N` of the trace, rank `j`. -/
abbrev EnumIdx : Type := Σ _ : ℕ, Σ N : ℕ, Fin N

/-- **Measurable enumeration of a random locally finite configuration.** -/
theorem exists_measurable_config_listing [Nonempty Z] (e : Z → ℝ) (he : MeasurableEmbedding e)
    {F : Ω → Set Z} (hF : Measurable[_, configSigma Z] F) {W : ℕ → Set Z}
    (hW : ∀ k, MeasurableSet (W k)) (hWd : Pairwise (Function.onFun Disjoint W))
    (hWc : ∀ z, ∃ k, z ∈ W k) (hfin : ∀ ω k, (F ω ∩ W k).Finite) :
    ∃ (ℓ : EnumIdx → Ω → Z) (S : Ω → Set EnumIdx),
      (∀ i, Measurable (ℓ i)) ∧ (∀ i, MeasurableSet {ω | i ∈ S ω}) ∧
      (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) ∧ (∀ ω, (fun i => ℓ i ω) '' S ω = F ω) := by
  classical
  obtain ⟨z0⟩ := ‹Nonempty Z›
  -- the event that the `k`-th trace has `N` points
  let A : ℕ → ℕ → Set Ω := fun k N => {ω | (F ω ∩ W k).encard = N}
  have hA : ∀ k N, MeasurableSet (A k N) := fun k N => by
    have h : Measurable fun ω => (F ω ∩ W k).encard :=
      (measurable_encard_configSigma (hW k)).comp hF
    exact h (measurableSet_singleton (N : ℕ∞))
  -- the enumeration on each event
  have hen : ∀ k N, ∃ a : Ω → Fin N → Z, (∀ i, Measurable fun ω => a ω i) ∧
      ∀ ω ∈ A k N, Function.Injective (a ω) ∧ range (a ω) = F ω ∩ W k := by
    intro k N
    let X := A k N
    have hFX : @Measurable X (Set Z) _ (configSigma Z) (fun x : X => F x.1 ∩ W k) := by
      refine measurable_config_of_count fun E hE => ?_
      have h : Measurable fun x : X => (F x.1 ∩ (W k ∩ E)).encard :=
        ((measurable_encard_configSigma ((hW k).inter hE)).comp hF).comp measurable_subtype_coe
      simpa only [inter_assoc] using h
    obtain ⟨a', ha', ha''⟩ := exists_measurable_config_enum e he (fun x : X => F x.1 ∩ W k) hFX N
      (fun x => x.2)
    refine ⟨fun ω i => if h : ω ∈ A k N then a' ⟨ω, h⟩ i else z0, fun i => ?_, fun ω hω => ?_⟩
    · exact Measurable.dite (ha' i) measurable_const (hA k N)
    · simpa [hω] using ha'' ⟨ω, hω⟩
  choose a ha hav using hen
  refine ⟨fun i ω => a i.1 i.2.1 ω i.2.2, fun ω => {i | (F ω ∩ W i.1).encard = i.2.1}, ?_, ?_, ?_, ?_⟩
  · exact fun i => ha i.1 i.2.1 i.2.2
  · intro i
    exact hA i.1 i.2.1
  · rintro ω ⟨k, N, j⟩ hi ⟨k', N', j'⟩ hi' hEq
    have hi1 : (F ω ∩ W k).encard = N := hi
    have hi2 : (F ω ∩ W k').encard = N' := hi'
    have hz : a k N ω j ∈ F ω ∩ W k := by
      have := (hav k N ω hi1).2 ▸ mem_range_self (f := a k N ω) j
      exact this
    have hz' : a k N ω j ∈ F ω ∩ W k' := by
      have := (hav k' N' ω hi2).2 ▸ mem_range_self (f := a k' N' ω) j'
      change a k' N' ω j' ∈ _ at this
      change a k N ω j = a k' N' ω j' at hEq
      rw [hEq]
      exact this
    obtain rfl : k = k' := by
      by_contra hne
      exact Set.disjoint_left.1 (hWd hne) hz.2 hz'.2
    obtain rfl : N = N' := by
      have := hi1.symm.trans hi2
      exact_mod_cast this
    have hj : j = j' := (hav k N ω hi1).1 hEq
    subst hj
    rfl
  · intro ω
    ext z
    constructor
    · rintro ⟨⟨k, N, j⟩, hi, rfl⟩
      have hi1 : (F ω ∩ W k).encard = N := hi
      have : a k N ω j ∈ range (a k N ω) := mem_range_self j
      rw [(hav k N ω hi1).2] at this
      exact this.1
    · intro hz
      obtain ⟨k, hk⟩ := hWc z
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (hfin ω k).encard_lt_top.ne
      have hi : (F ω ∩ W k).encard = N := hN.symm
      have hz' : z ∈ range (a k N ω) := by
        rw [(hav k N ω hi).2]
        exact ⟨hz, hk⟩
      obtain ⟨j, hj⟩ := hz'
      exact ⟨⟨k, N, j⟩, hi, hj⟩

end IsotropicDrift.Proofs.UpdateMeasurable

end
