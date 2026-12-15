/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
public import PDEFoundation.Geometry.C1Boundary
import IsotropicDrift.Foundations.Gluing.LevelInterface
import IsotropicDrift.Foundations.Neumann.AnnulusGeometry

/-!
# Separated perforations of an open domain

The separated-hole variant of the annular Poincaré estimates removes closed balls. Their
boundaries are volume-null and each boundary has its own smooth defining
function when the holes are strictly interior and disjoint.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Remove a finite collection of closed balls from an open observation set. -/
@[expose] def perforated (U : Set (Vec d)) (z : ι → Vec d) (r : ι → ℝ) : Set (Vec d) :=
  U \ ⋃ i, euclideanClosedBall (z i) (r i)

/-- The perforated domain is open. -/
theorem isOpen_perforated {U : Set (Vec d)} (hU : IsOpen U) (z : ι → Vec d) (r : ι → ℝ) :
    IsOpen (perforated U z r) :=
  hU.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_euclideanClosedBall _ _)

/-- The exterior and the open holes together cover the unperforated set almost everywhere. -/
theorem ae_eq_perforated_union_balls {U : Set (Vec d)} (z : ι → Vec d) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hsub : ∀ i, euclideanClosedBall (z i) (r i) ⊆ U) :
    U =ᵐ[volume] perforated U z r ∪ ⋃ i, euclideanBall (z i) (r i) := by
  have hnull : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i, x ∉ euclideanSphere (z i) (r i) :=
    ae_all_iff.mpr fun i => by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using Gluing.volume_euclideanSphere (z i) (hr i)
  filter_upwards [hnull] with x hx
  apply propext
  constructor
  · intro h
    by_cases h' : x ∈ ⋃ i, euclideanClosedBall (z i) (r i)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp h'
      exact Or.inr (mem_iUnion.mpr ⟨i, lt_of_le_of_ne hxi (hx i)⟩)
    · exact Or.inl ⟨h, h'⟩
  · rintro (h | h)
    · exact h.1
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp h
      exact hsub i (show euclideanSqDist x (z i) ≤ (r i)^2 from hxi.le)

/-- The smooth wall property is local on open neighborhoods. -/
theorem hasC1Boundary_of_locally_eq {W : Set (Vec d)}
    (h : ∀ x ∈ frontier W, ∃ U D : Set (Vec d),
      IsOpen D ∧ x ∈ D ∧ W ∩ D = U ∩ D ∧ HasC1Boundary U) :
    HasC1Boundary W := by
  intro x hx
  obtain ⟨U, D, hD, hxD, hEq, hU⟩ := h x hx
  have hFront (S T : Set (Vec d)) (he : S ∩ D = T ∩ D) :
      x ∈ closure S → x ∈ closure T := by
    intro hxS
    have hcl := hD.inter_closure (show x ∈ D ∩ closure S from ⟨hxD, hxS⟩)
    rw [inter_comm D S, he] at hcl
    exact closure_mono inter_subset_left hcl
  have hComp : Wᶜ ∩ D = Uᶜ ∩ D := by
    ext y
    by_cases hyD : y ∈ D
    · have he : y ∈ W ↔ y ∈ U := by
        simpa only [mem_inter_iff, hyD, and_true] using Set.ext_iff.mp hEq y
      simp only [mem_inter_iff, mem_compl_iff, hyD, and_true, he]
    · simp only [mem_inter_iff, hyD, and_false]
  rw [frontier_eq_closure_inter_closure] at hx
  have hxU : x ∈ frontier U := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hFront W U hEq hx.1, hFront Wᶜ Uᶜ hComp hx.2⟩
  obtain ⟨V, hV, hxV, φ, hφ, hdφ, hve⟩ := hU x hxU
  refine ⟨D ∩ V, hD.inter hV, ⟨hxD, hxV⟩, φ, hφ, fun y hy => hdφ y hy.2, ?_⟩
  calc
    W ∩ (D ∩ V) = (W ∩ D) ∩ V := (inter_assoc _ _ _).symm
    _ = (U ∩ V) ∩ D := by rw [hEq]; ac_rfl
    _ = _ := by rw [hve]; ext y; simp only [mem_inter_iff, mem_ofPred_eq]; tauto

/-- Strictly interior, pairwise disjoint round holes preserve C¹ boundary regularity. -/
theorem hasC1Boundary_perforated {U : Set (Vec d)} (hUb : HasC1Boundary U)
    (hU : IsOpen U) (z : ι → Vec d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, euclideanClosedBall (z i) (r i) ⊆ U)
    (hd : Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (r i))
      (euclideanClosedBall (z j) (r j))) :
    HasC1Boundary (perforated U z r) := by
  classical
  let H (i : ι) := euclideanClosedBall (z i) (r i)
  apply hasC1Boundary_of_locally_eq
  intro x hx
  by_cases hxH : x ∈ ⋃ i, H i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hxH
    let Q := Neumann.roundAnnulus (z i) (r i) (2 * r i)
    have htwo : r i < 2 * r i := by linarith only [hr i]
    have hq : 0 < 2 * r i := (hr i).trans htwo
    let D := (U ∩ euclideanBall (z i) (2 * r i)) ∩ ⋂ j : {j : ι // j ≠ i}, (H j.1)ᶜ
    have hD : IsOpen D := (hU.inter (isOpen_euclideanBall _ _)).inter
      (isOpen_iInter_of_finite fun _ => (isClosed_euclideanClosedBall _ _).isOpen_compl)
    have hxD : x ∈ D := by
      refine ⟨⟨hsub i hi, ?_⟩, mem_iInter.mpr fun j => ?_⟩
      · exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hq).mpr
          (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hr i).le).mp hi).trans_lt htwo)
      · intro hj
        exact Set.disjoint_left.mp (hd j.property) hj hi
    refine ⟨Q, D, hD, hxD, ?_, Neumann.hasC1Boundary_roundAnnulus (z i) (hr i) htwo⟩
    dsimp only [Q]
    rw [Neumann.roundAnnulus_eq_ball_sdiff_closedBall (z i) (hr i).le hq]
    ext y
    constructor
    · rintro ⟨hy, hyD⟩
      exact ⟨⟨hyD.1.2, fun hh => hy.2 (mem_iUnion.mpr ⟨i, hh⟩)⟩, hyD⟩
    · rintro ⟨hy, hyD⟩
      refine ⟨⟨hyD.1.1, ?_⟩, hyD⟩
      rintro hyH
      obtain ⟨j, hj⟩ := mem_iUnion.mp hyH
      by_cases he : j = i
      · exact hy.2 (he ▸ hj)
      · exact (mem_iInter.mp hyD.2 ⟨j, he⟩) hj
  · let D := (⋃ i, H i)ᶜ
    exact ⟨U, D,
      (isClosed_iUnion_of_finite fun _ => isClosed_euclideanClosedBall _ _).isOpen_compl,
      hxH, by ext y; simp [perforated, D, H], hUb⟩

end IsotropicDrift.Foundations.Poincare
