/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# Components and the constitutive current representative

The paper, Section 11.
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)}

/-- A ball of the hierarchy lies in the component containing any of its points. -/
theorem ball_subset_component {a : ℝ} (ha : 0 < a)
    (hH : IsAdmissibleHierarchy p.S N H) {β : Label d} (hβ : β ∈ H)
    {x : Vec d} (hx : x ∈ eBall β.center (a * (cRad d * β.radius))) :
    eBall β.center (a * (cRad d * β.radius)) ⊆ connectedComponentIn (fillBalls H a) x :=
  IsPreconnected.subset_connectedComponentIn
    (isPreconnected_eBall β.center (mul_pos ha (expanded_radius_pos hH hβ))) hx (fun _ hy => mem_iUnion₂.mpr ⟨β, hβ, hy⟩)

/-- Finitely many components of the `a r̂`-balls meet a bounded comparison
domain, for `0 < a ≤ 10` (Section 11). -/
theorem finite_components_meeting {a : ℝ} (ha : 0 < a) (ha' : a ≤ 10)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : Bornology.IsBounded U) :
    {C : Set (Vec d) | ∃ x ∈ fillBalls H a ∩ U, C = connectedComponentIn (fillBalls H a) x}.Finite := by
  have hF := finite_labels_meeting_ten hH hU
  refine (hF.image fun β => connectedComponentIn (fillBalls H a) β.center).subset ?_
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨β, hβ, hxB⟩ := mem_iUnion₂.mp hx.1
  have hR := expanded_radius_pos hH hβ
  have hTen : x ∈ eBall β.center (10 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (x - β.center) < _ from hxB).trans_le
      (mul_le_mul_of_nonneg_right ha' hR.le)
  refine ⟨β, ⟨hβ, x, hTen, hx.2⟩, ?_⟩
  symm
  apply connectedComponentIn_eq
  apply ball_subset_component ha hH hβ hxB
  rw [eBall, mem_ofPred_eq, sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
  exact mul_pos ha hR

/-- The branch of the constitutive current representative on a whole component
whose closure lies in `U` (Section 11). -/
theorem constitutiveQhat_eqOn_component (kit : Kit d) {x : Vec d}
    (hC : closure (connectedComponentIn (fillBalls H 10) x) ⊆ U)
    (q : Vec d → Vec d) (f : Vec d → ℝ) :
    let C := connectedComponentIn (fillBalls H 10) x
    EqOn (constitutiveQhat kit H U q f)
      (kit.currentRep C (sampLabel '' labelsInside H 10 C) (sampCutoff H) q f) C := by
  intro C y hy
  have hB := connectedComponentIn_subset _ _ hy
  have hEq : connectedComponentIn (fillBalls H 10) y = C := (connectedComponentIn_eq hy).symm
  have hsub : closure C ⊆ U := hC
  simp only [constitutiveQhat, hEq, hB, hsub, and_self, ite_true, labelsInside]

/-- Off the whole components used for the flattening, the current representative
equals the input current (Section 11). -/
theorem constitutiveQhat_eq_of_not_interior (kit : Kit d) {y : Vec d}
    (hy : ¬(y ∈ fillBalls H 10 ∧ closure (connectedComponentIn (fillBalls H 10) y) ⊆ U))
    (q : Vec d → Vec d) (f : Vec d → ℝ) :
    constitutiveQhat kit H U q f y = q y := by
  unfold constitutiveQhat
  exact ite_eq_right fun h => (hy h).elim

end IsotropicDrift.Foundations.ConstitutiveCore
