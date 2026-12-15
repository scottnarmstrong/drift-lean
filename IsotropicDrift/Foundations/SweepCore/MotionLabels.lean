/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentStage
public import IsotropicDrift.Foundations.SweepCore.MotionFields
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Transport of sweep labels and components

The stage families and the component partition used at Section 8
are unchanged up to transport under the action of Section 8.
-/

public section

open Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

include hO in
/-- The action on labels preserves their marks and is injective. -/
theorem actLabel_injective : Function.Injective (Label.act O z) := by
  intro a b h
  have hc : T a.center = T b.center := by
    rw [sweepMotion_apply hO z, sweepMotion_apply hO z]
    exact congrArg Label.center h
  have hc' := (T).injective hc
  have hr := congrArg Label.radius h
  have hg := congrArg Label.generation h
  change a.radius = b.radius at hr
  change a.generation = b.generation at hg
  cases a
  cases b
  simp_all

private theorem motion_eBall_subset_image (β : Label d) (VA : Set (Vec d)) :
    eBall (Label.act O z β).center (Label.act O z β).radius ⊆ T '' VA ↔
      eBall β.center β.radius ⊆ VA := by
  change eBall (actPoint O z β.center) β.radius ⊆ T '' VA ↔ _
  rw [← sweepMotion_image_eBall hO z β.center β.radius]
  exact Set.image_subset_image_iff (T).injective

/-- The sweep set itself is the image of the original sweep set. -/
theorem sweepMotion_image_sweepSet (Us : Set (Label d)) (VA : Set (Vec d)) :
    T '' sweepSet n Us VA = sweepSet n (Label.act O z '' Us) (T '' VA) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hy
    obtain ⟨hβ, h⟩ := mem_iUnion.mp hβ
    obtain ⟨hA, hy⟩ := mem_iUnion.mp h
    have hball : T y ∈ sweepBall n (Label.act O z β) := by
      rw [← sweepMotion_image_sweepBall hO z β]
      exact mem_image_of_mem T hy
    exact mem_iUnion.mpr ⟨Label.act O z β, mem_iUnion.mpr ⟨⟨β, hβ, rfl⟩,
      mem_iUnion.mpr ⟨(motion_eBall_subset_image hO z β VA).mpr hA, hball⟩⟩⟩
  · intro hx
    obtain ⟨β', hx⟩ := mem_iUnion.mp hx
    obtain ⟨⟨β, hβ, rfl⟩, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hA, hx⟩ := mem_iUnion.mp hx
    rw [← sweepMotion_image_sweepBall hO z β] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact mem_image_of_mem _ (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ,
      mem_iUnion.mpr ⟨(motion_eBall_subset_image hO z β VA).mp hA, hy⟩⟩⟩)

/-- The higher-generation region is the image of the original region. -/
theorem sweepMotion_image_higherUnion (Us : Set (Label d)) (j : ℕ) :
    T '' higherUnion (nominalList Us) j =
      higherUnion (nominalList (Label.act O z '' Us)) j := by
  rw [higherUnion_nominalList, higherUnion_nominalList, sweepMotion_image_ballsSet hO z]
  congr 1
  ext β
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨γ, hγ.1, rfl⟩, hγ.2⟩
  · rintro ⟨⟨γ, hγ, rfl⟩, hg⟩
    exact ⟨γ, ⟨hγ, hg⟩, rfl⟩

/-- The stage selection is transported label by label. -/
theorem sweepMotion_image_sweepStageLabels (j : ℕ) (Us : Set (Label d))
    (VA W : Set (Vec d)) :
    Label.act O z '' sweepStageLabels n j Us VA W =
      sweepStageLabels n j (Label.act O z '' Us) (T '' VA) (T '' W) := by
  have h (β : Label d) :
      sweepBall n (Label.act O z β) ⊆ T '' W ↔ sweepBall n β ⊆ W := by
    rw [← sweepMotion_image_sweepBall hO z β]
    exact Set.image_subset_image_iff (T).injective
  ext β
  constructor
  · rintro ⟨γ, hg, rfl⟩
    exact ⟨⟨γ, hg.1, rfl⟩, hg.2.1, (motion_eBall_subset_image hO z γ VA).mpr hg.2.2.1,
      (h γ).mpr hg.2.2.2⟩
  · rintro ⟨⟨γ, hg, rfl⟩, hj, hA, hW⟩
    exact ⟨γ, ⟨hg, hj, (motion_eBall_subset_image hO z γ VA).mp hA, (h γ).mp hW⟩, rfl⟩

/-- The transported component family is obtained by mapping the
individual original components. -/
theorem sweepMotion_image_components (W : Set (Vec d)) :
    (fun C : Set (Vec d) => T '' C) '' components W = components (T '' W) := by
  ext C
  constructor
  · rintro ⟨D, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨T x, mem_image_of_mem T hx, ((T).image_connectedComponentIn hx).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨connectedComponentIn W x, ⟨x, hx, rfl⟩, (T).image_connectedComponentIn hx⟩

end IsotropicDrift.Foundations.SweepCore
