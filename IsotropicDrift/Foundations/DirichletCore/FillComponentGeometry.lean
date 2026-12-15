/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# A single component of the cut fill

The paper, Section 8 and
Section 15.
-/

public section

open Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}
variable {H : Set (Label d)} {U : Set (Vec d)} {x : Vec d}

/-- The whole component is exactly the union of the balls whose labels
belong to it. Its cut by the window is a valid fill-II domain. -/
theorem fill_component_geometry (hH : IsAdmissibleHierarchy p.S n H)
    (hU : IsFillWindow U)
    (hC : Bornology.IsBounded (connectedComponentIn (fillBalls H 3.6) x)) :
    let C := connectedComponentIn (fillBalls H 3.6) x
    let I := labelsInside H 3.6 C
    fillBalls I 3.6 = C ∧ IsOpen C ∧ FillHypII p n I (U ∩ C) := by
  intro C I
  have ho : IsOpen (fillBalls H 3.6) :=
    isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _
  have hEq : fillBalls I 3.6 = C := by
    refine Subset.antisymm (iUnion₂_subset fun β hβ => hβ.2) ?_
    intro y hy
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
    refine mem_iUnion₂.mpr ⟨β, ⟨hβ, ?_⟩, hb⟩
    change _ ⊆ connectedComponentIn (fillBalls H 3.6) x
    rw [connectedComponentIn_eq hy]
    exact ball_subset_component (by norm_num) hH hβ hb
  have hI : I.Finite := by
    apply (finite_labels_meeting_ten hH hC).subset
    intro β hβ
    have hr := expanded_radius_pos hH hβ.1
    have hc : β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact mul_pos (by norm_num) hr
    have hten : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) :=
      (show vecEuclideanNorm (β.center - β.center) < _ from hc).trans
        (mul_lt_mul_of_pos_right (by norm_num) hr)
    exact ⟨hβ.1, β.center, hten, hβ.2 hc⟩
  refine ⟨hEq, ho.connectedComponentIn, H, hH, fun _ hβ => hβ.1, hI, ?_, ?_,
    Or.inr ⟨U, hU, ?_⟩⟩
  · rw [hEq]
    exact fun y hy => (connectedComponentIn_eq hy).symm.le
  · rw [hEq]
    exact fun β hβ h => ⟨hβ, h⟩
  · rw [hEq]

/-- On an active component the label family and connected component seen by
the global cut fill agree with those of the original hierarchy. -/
theorem active_fill_labels_on_component (hx : x ∈ fillBalls H 3.6 ∩ U) :
    let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
    let I := labelsInside H 3.6 A
    let C := connectedComponentIn (fillBalls H 3.6) x
    C ⊆ A ∧ connectedComponentIn A x = C ∧ labelsInside I 3.6 C = labelsInside H 3.6 C := by
  intro A I C
  have hCA : C ⊆ A := fun _ h => mem_iUnion₂.mpr ⟨x, hx, h⟩
  have hAH : A ⊆ fillBalls H 3.6 :=
    iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _
  refine ⟨hCA, Subset.antisymm (connectedComponentIn_mono x hAH) ?_, ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) hCA
  · ext β
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hCA⟩, h.2⟩⟩

end IsotropicDrift.Foundations.DirichletCore
