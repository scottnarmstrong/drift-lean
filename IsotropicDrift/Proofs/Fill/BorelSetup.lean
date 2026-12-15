/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.Fill.ConfigurationEnumeration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.Compact

/-!
# Measurable data for the fills

Tools for the Borel dependence of the fills on the labels and the input (Section 8):
measurable covers, measurable enumerations of a finite set of labels from the counting σ-algebra,
configurations formed by finitely many measurable points subject to measurable conditions, and
containment of a compact set in a moving union of balls.
-/

public section

open Set MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A function measurable on each member of a countable measurable cover is measurable. -/
theorem fill_measurable_of_cover {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {f : X → Z} (A : ℕ → Set X) (hA : ∀ N, MeasurableSet (A N)) (hcover : ∀ x, ∃ N, x ∈ A N)
    (h : ∀ N, Measurable (fun x : A N => f x)) : Measurable f := by
  intro T hT
  have he : f ⁻¹' T = ⋃ N, (Subtype.val : A N → X) '' ((fun x : A N => f x) ⁻¹' T) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := hcover x
      exact ⟨N, hN, hx⟩
    · rintro ⟨_, _, hx⟩
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun N => MeasurableSet.subtype_image (hA N) (h N hT)

theorem measurable_label_center : Measurable (fun β : Label d => β.center) :=
  (measurable_fst : Measurable fun t : Vec d × ℝ × ℕ => t.1).comp
    (Measurable.of_comap_le le_rfl : Measurable (Label.toTuple (d := d)))

theorem measurable_label_radius : Measurable (fun β : Label d => β.radius) :=
  (measurable_fst.comp measurable_snd : Measurable fun t : Vec d × ℝ × ℕ => t.2.1).comp
    (Measurable.of_comap_le le_rfl : Measurable (Label.toTuple (d := d)))

theorem measurable_label_generation : Measurable (fun β : Label d => β.generation) :=
  (measurable_snd.comp measurable_snd : Measurable fun t : Vec d × ℝ × ℕ => t.2.2).comp
    (Measurable.of_comap_le le_rfl : Measurable (Label.toTuple (d := d)))

/-- The σ-algebra of ball configurations refines the counting σ-algebra. -/
theorem measurable_config_of_ballsSigma {X : Type*} [MeasurableSpace X]
    {F : X → Set (Label d)} (hF : Measurable[_, ballsSigma] F) :
    Measurable[_, configSigma (Label d)] F := by
  refine Measurable.mono hF le_rfl ?_
  refine iSup₂_le fun E hE => ?_
  exact le_iSup (fun S : {S : Set (Label d) // MeasurableSet S} =>
    MeasurableSpace.comap (fun Bs : Set (Label d) => (Bs ∩ S.1).encard) inferInstance) ⟨E, hE⟩

/-- The number of labels is a measurable function of a measurable family of label sets. -/
theorem measurableSet_label_encard {X : Type*} [MeasurableSpace X]
    {F : X → Set (Label d)} (hF : Measurable[_, ballsSigma] F) (N : ℕ) :
    MeasurableSet {x | (F x).encard = N} := by
  have h : @Measurable (Set (Label d)) ℕ∞ (configSigma _) _ (fun S => (S ∩ univ).encard) :=
    Measurable.of_comap_le (le_iSup_of_le univ (le_iSup_of_le MeasurableSet.univ le_rfl))
  have h' := h.comp (measurable_config_of_ballsSigma hF)
  have he : {x | (F x).encard = N} =
      ((fun S : Set (Label d) => (S ∩ univ).encard) ∘ F) ⁻¹' {(N : ℕ∞)} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, inter_univ, mem_singleton_iff]
  rw [he]
  exact h' (MeasurableSet.of_discrete)

/-- A measurable family of finite label sets can be treated one cardinality at a time, with
measurable listings of the labels. -/
theorem fill_measurable_by_enumeration {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (F : X → Set (Label d)) (hF : Measurable[_, ballsSigma] F) (hfin : ∀ x, (F x).Finite)
    (Q : X → Z)
    (h : ∀ (N : ℕ) (T : Set X) (β : Fin N → T → Label d), (∀ i, Measurable (β i)) →
      (∀ x : T, Function.Injective (fun i => β i x)) →
      (∀ x : T, range (fun i => β i x) = F x) → Measurable (fun x : T => Q x)) :
    Measurable Q := by
  refine fill_measurable_of_cover (fun N : ℕ => {x | (F x).encard = N})
    (measurableSet_label_encard hF) (fun x => ?_) (fun N => ?_)
  · exact ⟨(hfin x).toFinset.card, (hfin x).encard_eq_coe_toFinset_card⟩
  · obtain ⟨e, he⟩ := exists_fillLabel_real_embedding d
    obtain ⟨a, ha, hprop⟩ := exists_measurable_config_enum e he
      (fun x : {x | (F x).encard = N} => F x)
      ((measurable_config_of_ballsSigma hF).comp measurable_subtype_coe) N (fun x => x.property)
    exact h N _ (fun i x => a x i) ha (fun x => (hprop x).1) (fun x => (hprop x).2)

private theorem encard_image_eq_of_same_fibres {ι Z : Type*} (f g : ι → Z) (T : Set ι)
    (h : ∀ i ∈ T, ∀ k ∈ T, (f i = f k ↔ g i = g k)) : (f '' T).encard = (g '' T).encard := by
  obtain ⟨T₀, hsub, hbij⟩ := (surjOn_image f T).exists_bijOn_subset
  have hg : InjOn g T₀ := fun i hi k hk he =>
    hbij.injOn hi hk ((h i (hsub hi) k (hsub hk)).mpr he)
  have himg : g '' T₀ = g '' T := by
    refine (image_mono hsub).antisymm ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨k, hk, hki⟩ := hbij.surjOn (mem_image_of_mem f hi)
    exact ⟨k, hk, (h k (hsub hk) i hi).mp hki⟩
  rw [← hbij.image_eq, ← himg, hbij.injOn.encard_image, hg.encard_image]

/-- Finitely many measurable points, kept subject to measurable conditions, form a measurable
configuration. -/
theorem fill_measurable_config_image {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {N : ℕ} (b : Fin N → X → Z) (hb : ∀ i, Measurable (b i))
    (heq : ∀ i k, MeasurableSet {x | b i x = b k x})
    (P : Fin N → Set X) (hP : ∀ i, MeasurableSet (P i)) :
    Measurable[_, configSigma Z] (fun x => (fun i => b i x) '' {i | x ∈ P i}) := by
  classical
  refine Measurable.of_le_map (iSup₂_le fun E hE => ?_)
  refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
  rw [MeasurableSpace.map_comp]
  change _ ≤ MeasurableSpace.map (fun x => (((fun i => b i x) '' {i | x ∈ P i}) ∩ E).encard) _
  refine Measurable.le_map ?_
  let pattern : X → (Fin N → Prop) × (Fin N → Fin N → Prop) := fun x =>
    (fun i => x ∈ P i ∧ b i x ∈ E, fun i k => b i x = b k x)
  have hpat : Measurable pattern := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => ?_)
    · exact measurableSet_setOfPred.mp ((hP i).inter (hb i hE))
    · exact measurableSet_setOfPred.mp (heq i k)
  have hset (x : X) : ((fun i => b i x) '' {i | x ∈ P i}) ∩ E =
      (fun i => b i x) '' {i | (pattern x).1 i} := by
    ext z
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hz⟩
      exact ⟨i, ⟨hi, hz⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩
  let value : (Fin N → Prop) × (Fin N → Fin N → Prop) → ℕ∞ := fun q =>
    if h : ∃ x, pattern x = q then
      ((fun i => b i h.choose) '' {i | (pattern h.choose).1 i}).encard else 0
  have he : (fun x => (((fun i => b i x) '' {i | x ∈ P i}) ∩ E).encard) = value ∘ pattern := by
    funext x
    have hex : ∃ y, pattern y = pattern x := ⟨x, rfl⟩
    simp only [Function.comp_apply, value, dite_eq_left hex, hset]
    have hc := hex.choose_spec
    rw [show (pattern hex.choose).1 = (pattern x).1 from congrArg Prod.fst hc]
    refine encard_image_eq_of_same_fibres _ _ _ fun i _ k _ => ?_
    exact (iff_of_eq (congrFun (congrFun (congrArg Prod.snd hc) i) k)).symm
  rw [he]
  exact (measurable_of_countable value).comp hpat

/-- Containment of a compact set in a moving finite union of balls is a measurable event. -/
theorem measurableSet_compact_subset_iUnion_eBall {X : Type*} [MeasurableSpace X] {N : ℕ}
    (c : Fin N → X → Vec d) (r : Fin N → X → ℝ) (hc : ∀ i, Measurable (c i))
    (hr : ∀ i, Measurable (r i)) {Q : Set (Vec d)} (hQ : IsCompact Q) :
    MeasurableSet {x | Q ⊆ ⋃ i, eBall (c i x) (r i x)} := by
  let G : Set (Fin N → Vec d × ℝ) := {p | Q ⊆ ⋃ i, eBall (p i).1 (p i).2}
  have hG : IsOpen G := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    refine hQ.eventually_forall_of_forall_eventually (x₀ := p)
      (P := fun (q : Fin N → Vec d × ℝ) (y : Vec d) => y ∈ ⋃ i, eBall (q i).1 (q i).2)
      fun y hy => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hp hy)
    have ho : IsOpen {z : (Fin N → Vec d × ℝ) × Vec d |
        vecEuclideanNorm (z.2 - (z.1 i).1) < (z.1 i).2} :=
      isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_snd.sub
        (continuous_fst.comp ((continuous_apply i).comp continuous_fst))))
        (continuous_snd.comp ((continuous_apply i).comp continuous_fst))
    filter_upwards [ho.mem_nhds hi] with z hz
    exact mem_iUnion.mpr ⟨i, hz⟩
  have hm : Measurable (fun x => fun i => (c i x, r i x)) :=
    measurable_pi_iff.mpr fun i => (hc i).prodMk (hr i)
  exact hm hG.measurableSet

end IsotropicDrift.Construction

end
