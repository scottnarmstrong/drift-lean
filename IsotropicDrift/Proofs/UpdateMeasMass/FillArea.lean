/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasGeometry.OpenSets
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Families
public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# The random fill area and its labels are listed (Section 11)

For a measurable random hierarchy `H` and a fixed open window `U`, the union `A` of the components of
`H(3.6)` that meet `U` is a union of countably many random balls, and the labels of `H` whose
`3.6`-ball lies in `A` form a measurable random configuration.  These are the two random inputs of
the component fill in `freeFill`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Proofs.UpdateMeasMass

open IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The labels whose `3.6`-ball meets the window `U`. -/
def meetsWindow (U : Set (Vec d)) (β : Label d) : Prop :=
  (eBall β.center (3.6 * (cRad d * β.radius)) ∩ U).Nonempty

/-- The ball of a label meets an open window: a measurable condition on the label. -/
theorem measurableSet_meetsWindow (U : Set (Vec d)) :
    MeasurableSet {β : Label d | meetsWindow U β} := by
  obtain ⟨t, htU, htc, htd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  have hset : {β : Label d | meetsWindow U β} =
      ⋃ q ∈ t, {β : Label d | vecEuclideanNorm (q - β.center) < 3.6 * (cRad d * β.radius)} := by
    ext β
    simp only [meetsWindow, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hxb, hxU⟩
      have hopen : IsOpen (eBall β.center (3.6 * (cRad d * β.radius))) :=
        Foundations.ConstitutiveCore.isOpen_eBall _ _
      obtain ⟨q, hq, hqt⟩ := _root_.mem_closure_iff.1 (htd hxU) _ hopen hxb
      refine ⟨q, hqt, ?_⟩
      have : vecEuclideanNorm (q - β.center) < 3.6 * (cRad d * β.radius) := hq
      exact this
    · rintro ⟨q, hqt, hq⟩
      exact ⟨q, hq, htU hqt⟩
  rw [hset]
  refine MeasurableSet.biUnion htc fun q _ => ?_
  have hc : Measurable fun β : Label d => q - β.center :=
    measurable_const.sub measurable_labelCenter
  have hn : Measurable fun β : Label d => vecEuclideanNorm (q - β.center) := by
    exact PDE.continuous_vecEuclideanNorm.measurable.comp hc
  exact measurableSet_lt hn (measurable_const.mul (measurable_const.mul measurable_labelRadius))

/-- A point of the `3.6`-ball of a label has the component of the centre. -/
theorem component_of_mem_ball {H : Set (Label d)} {β : Label d} (hβ : β ∈ H) {y : Vec d}
    (hy : y ∈ eBall β.center (3.6 * (cRad d * β.radius))) :
    connectedComponentIn (fillBalls H 3.6) y = connectedComponentIn (fillBalls H 3.6) β.center := by
  have hr : 0 < 3.6 * (cRad d * β.radius) :=
    lt_of_le_of_lt (vecEuclideanNorm_nonneg _) (show vecEuclideanNorm (y - β.center) < _ from hy)
  have hc : β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  have hsub : eBall β.center (3.6 * (cRad d * β.radius)) ⊆ fillBalls H 3.6 :=
    fun z hz => mem_iUnion₂.mpr ⟨β, hβ, hz⟩
  have h1 := (Foundations.ConstitutiveCore.isPreconnected_eBall β.center hr).subset_connectedComponentIn
    hc hsub hy
  exact (connectedComponentIn_eq h1).symm

/-- The component union is the union of the components of the centres of the labels whose ball
meets the window. -/
theorem fillComponents_eq_biUnion (H : Set (Label d)) (U : Set (Vec d)) :
    fillComponents H U =
      ⋃ β ∈ {β ∈ H | meetsWindow U β}, connectedComponentIn (fillBalls H 3.6) β.center := by
  ext z
  simp only [fillComponents, mem_iUnion, mem_inter_iff, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy, hyU⟩, hz⟩
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact ⟨β, ⟨hβ, y, hyβ, hyU⟩, by rwa [← component_of_mem_ball hβ hyβ]⟩
  · rintro ⟨β, ⟨hβ, y, hyβ, hyU⟩, hz⟩
    exact ⟨y, ⟨mem_iUnion₂.mpr ⟨β, hβ, hyβ⟩, hyU⟩, by rwa [component_of_mem_ball hβ hyβ]⟩

variable (H : Ω → Set (Label d))

/-- **The random fill area is listed**: the union of the components of `H(3.6)` meeting a window
is a union of countably many random balls. -/
theorem hasBallListing_fillComponents (hH : HasMeasListing H) (U : Set (Vec d)) :
    HasBallListing (fun ω => fillComponents (H ω) U) := by
  have hF : HasMeasListing (fun ω => {β ∈ H ω | meetsWindow U β}) :=
    hH.filter (P := fun _ β => meetsWindow U β)
      (measurable_snd (measurableSet_meetsWindow U))
  have hU : HasBallListing (fun ω => fillBalls (H ω) 3.6) :=
    HasBallListing.biUnion_ball hH (c := fun q => q.2.center)
      (r := fun q => 3.6 * (cRad d * q.2.radius)) (measurable_labelCenter.comp measurable_snd)
      (measurable_const.mul (measurable_const.mul (measurable_labelRadius.comp measurable_snd)))
  have hC := (hU.comp (φ := Prod.fst (β := Label d)) measurable_fst).component
    (y := fun q : Ω × Label d => q.2.center) (measurable_labelCenter.comp measurable_snd)
  have := HasBallListing.biUnion hF hC
  simpa only [fillComponents_eq_biUnion] using this

/-- **The labels of the fill are listed**: the labels of `H` whose `3.6`-ball lies in the component
union form a listed random family. -/
theorem hasMeasListing_labelsInside (hH : HasMeasListing H) (U : Set (Vec d)) :
    HasMeasListing (fun ω => labelsInside (H ω) 3.6 (fillComponents (H ω) U)) := by
  have hA := hasBallListing_fillComponents H hH U
  exact hH.filter (P := fun ω β => eBall β.center (3.6 * (cRad d * β.radius)) ⊆
      fillComponents (H ω) U)
    (hA.measurableSet_eBall_subset (X := Ω × Label d) (φ := Prod.fst)
      (c := fun q => q.2.center) (r := fun q => 3.6 * (cRad d * q.2.radius)) measurable_fst
      (measurable_labelCenter.comp measurable_snd)
      (measurable_const.mul (measurable_const.mul (measurable_labelRadius.comp measurable_snd))))

end IsotropicDrift.Proofs.UpdateMeasMass

end
