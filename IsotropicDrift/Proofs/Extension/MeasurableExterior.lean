/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.Extension.ExteriorDepth
import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Measurable dependence of the exterior on the retained balls

An open observation set lies in the exterior exactly when its count of
intersecting balls is zero. A countable basis gives jointly measurable
exterior membership and the distance to the exterior.
-/

public section

open MeasureTheory PDE Set TopologicalSpace
open scoped IsotropicDrift.Construction

namespace IsotropicDrift.Construction

open Foundations.Extension

variable {d : ℕ} {A : Type*} [MeasurableSpace A]

/-- An open observation set is contained in the exterior exactly when the
count of retained balls meeting it vanishes. -/
theorem measurableSet_subset_exterior {B : A → Set (Label d)}
    (hB : Measurable[inferInstance, ballsSigma] B)
    {W : Set (Vec d)} (hW : IsOpen W) :
    MeasurableSet {a | W ⊆ (obstacleSet (B a))ᶜ} := by
  let S : Set (Label d) := ⋃ x : W, {β | vecEuclideanNorm (x.val - β.center) < β.radius}
  have hS : IsOpen S := isOpen_iUnion fun x =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_label_center))
      continuous_label_radius
  have hc : Measurable[ballsSigma, inferInstance] (fun Bs : Set (Label d) => (Bs ∩ S).encard) := by
    unfold ballsSigma
    exact (comap_measurable _).mono
      (le_iSup (fun T : {T : Set (Label d) // MeasurableSet T} =>
        MeasurableSpace.comap (fun Bs : Set (Label d) => (Bs ∩ T.val).encard) inferInstance)
        ⟨S, hS.measurableSet⟩) le_rfl
  have hm := (hc.comp hB) (measurableSet_singleton (0 : ℕ∞))
  convert hm using 1
  ext a
  change W ⊆ (closure (ballsSet (B a)))ᶜ ↔ (B a ∩ S).encard = 0
  rw [Set.encard_eq_zero]
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro β ⟨hβ, hβS⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp hβS
    exact h x.property (subset_closure (mem_iUnion₂.mpr ⟨β, hβ, hx⟩))
  · intro h x hx hxc
    obtain ⟨y, hyW, hy⟩ := mem_closure_iff.mp hxc W hW hx
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    have hh : β ∈ B a ∩ S := ⟨hβ, mem_iUnion.mpr ⟨⟨y, hyW⟩, hyβ⟩⟩
    rwa [h] at hh

/-- Jointly measurable membership in the open exterior. -/
theorem measurableSet_mem_exterior {B : A → Set (Label d)}
    (hB : Measurable[inferInstance, ballsSigma] B) :
    MeasurableSet {z : A × Vec d | z.2 ∈ (obstacleSet (B z.1))ᶜ} := by
  let W := countableBasis (Vec d)
  have hW (i : W) : IsOpen i.val := isOpen_of_mem_countableBasis i.property
  have he : {z : A × Vec d | z.2 ∈ (obstacleSet (B z.1))ᶜ} =
      ⋃ i : W, {a | i.val ⊆ (obstacleSet (B a))ᶜ} ×ˢ i.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hzw, hs⟩ :=
        (isBasis_countableBasis (Vec d)).exists_subset_of_mem_open hz
          isClosed_closure.isOpen_compl
      exact mem_iUnion.mpr ⟨⟨w, hw⟩, hs, hzw⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hi.1 hi.2
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_subset_exterior hB (hW i)).prod (hW i).measurableSet

/-- The Euclidean distance to the open exterior is jointly measurable on
configurations with nonempty exterior. -/
theorem measurable_exteriorDepth {B : A → Set (Label d)}
    (hB : Measurable[inferInstance, ballsSigma] B)
    (hne : ∀ a, (obstacleSet (B a))ᶜ.Nonempty) :
    Measurable (fun z : A × Vec d =>
      Foundations.Extension.exteriorDepth (obstacleSet (B z.1))ᶜ z.2) := by
  apply measurable_of_Iio
  intro r
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense (Vec d)
  let : Countable D := hD.to_subtype
  have he : (fun z : A × Vec d => exteriorDepth (obstacleSet (B z.1))ᶜ z.2) ⁻¹' Iio r =
      ⋃ y : D, {z : A × Vec d | y.val ∈ (obstacleSet (B z.1))ᶜ ∧
        vecEuclideanNorm (z.2 - y.val) < r} := by
    ext z
    constructor
    · intro hz
      have hz' : exteriorDepth (obstacleSet (B z.1))ᶜ z.2 < r := hz
      obtain ⟨v, hv, hvr⟩ := exists_mem_norm_sub_lt_of_exteriorDepth_lt (hne z.1) hz'
      let U := (obstacleSet (B z.1))ᶜ ∩ {w | vecEuclideanNorm (z.2 - w) < r}
      have hU : IsOpen U := isClosed_closure.isOpen_compl.inter
        (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id))
          continuous_const)
      obtain ⟨y, hyU, hyD⟩ := hdense.inter_open_nonempty U hU ⟨v, hv, hvr⟩
      exact mem_iUnion.mpr ⟨⟨y, hyD⟩, hyU⟩
    · intro hz
      obtain ⟨y, hyE, hyr⟩ := mem_iUnion.mp hz
      exact (exteriorDepth_le_of_mem hyE).trans_lt hyr
  rw [he]
  refine MeasurableSet.iUnion fun y => ?_
  exact ((measurableSet_mem_exterior hB).preimage
      (measurable_fst.prodMk measurable_const)).inter
    (measurableSet_lt (continuous_vecEuclideanNorm.measurable.comp
      (measurable_snd.sub measurable_const)) measurable_const)

end IsotropicDrift.Construction

end
