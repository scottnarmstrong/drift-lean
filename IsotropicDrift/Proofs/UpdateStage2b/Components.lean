/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Defs
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry

/-!
# The finite list of the components meeting `U` (Section 11)

The components `D̂` of `H(3.6)` meeting the window `U` form a finite list `s2bComps st U`; the sets
`D_i = U ∩ D̂_i` are open, pairwise disjoint, and cover `testHoleSet st U = ⋃ D_i`.  The labels of
one component are the input of `p.fill`(ii) on `D_i`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateStage2
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {st : State d} {U : Set (Vec d)}

/-- The components `D̂` of `H(3.6)` meeting `U`. -/
@[expose] def s2bComps (st : State d) (U : Set (Vec d)) : Set (Set (Vec d)) :=
  comp st '' (fillBalls st.labels 3.6 ∩ U)

theorem s2b_isOpen_fill (I : Set (Label d)) (c : ℝ) : IsOpen (fillBalls I c) :=
  isOpen_biUnion fun β _ => Foundations.ConstitutiveCore.isOpen_eBall β.center _

theorem s2b_isOpen_comp (st : State d) (x : Vec d) : IsOpen (comp st x) :=
  (s2b_isOpen_fill st.labels 3.6).connectedComponentIn

theorem s2b_comp_subset (st : State d) (x : Vec d) : comp st x ⊆ fillBalls st.labels 3.6 :=
  connectedComponentIn_subset _ _

theorem s2b_mem_comp_self {x : Vec d} (hx : x ∈ fillBalls st.labels 3.6) : x ∈ comp st x :=
  mem_connectedComponentIn hx

theorem s2b_comp_eq {x y : Vec d} (hy : y ∈ comp st x) : comp st y = comp st x :=
  (connectedComponentIn_eq hy).symm

/-- A member of the list is the component through each of its points. -/
theorem s2b_eq_comp_of_mem {C : Set (Vec d)} (hC : C ∈ s2bComps st U) {y : Vec d} (hy : y ∈ C) :
    comp st y = C := by
  obtain ⟨x, _, rfl⟩ := hC
  exact s2b_comp_eq hy

theorem s2b_isOpen_of_mem {C : Set (Vec d)} (hC : C ∈ s2bComps st U) : IsOpen C := by
  obtain ⟨x, _, rfl⟩ := hC
  exact s2b_isOpen_comp st x

/-- Every component of the list meets `U`. -/
theorem s2b_nonempty_inter {C : Set (Vec d)} (hC : C ∈ s2bComps st U) : (U ∩ C).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact ⟨x, hx.2, s2b_mem_comp_self hx.1⟩

theorem s2b_comp_mem {x : Vec d} (hx : x ∈ fillBalls st.labels 3.6) (hxU : x ∈ U) :
    comp st x ∈ s2bComps st U :=
  ⟨x, ⟨hx, hxU⟩, rfl⟩

theorem s2b_disjoint {C C' : Set (Vec d)} (hC : C ∈ s2bComps st U) (hC' : C' ∈ s2bComps st U)
    (h : C ≠ C') : Disjoint C C' :=
  disjoint_left.mpr fun _ hy hy' => h <| by
    rw [← s2b_eq_comp_of_mem hC hy, s2b_eq_comp_of_mem hC' hy']

theorem s2b_testHoleSet_eq (st : State d) (U : Set (Vec d)) :
    testHoleSet st U = U ∩ fillBalls st.labels 3.6 := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun x _ y hy => ⟨hy.2, s2b_comp_subset st x hy.1⟩
  · intro y hy
    exact mem_iUnion₂.mpr ⟨y, ⟨hy.2, hy.1⟩, s2b_mem_comp_self hy.2, hy.1⟩

theorem s2b_isOpen_testHoleSet (hU : IsOpen U) : IsOpen (testHoleSet st U) := by
  rw [s2b_testHoleSet_eq]
  exact hU.inter (s2b_isOpen_fill _ _)

theorem s2b_testHoleSet_subset (st : State d) (U : Set (Vec d)) : testHoleSet st U ⊆ U := by
  rw [s2b_testHoleSet_eq]
  exact inter_subset_left

/-- `⋃ D_i` is the union over the finite list. -/
theorem s2b_testHoleSet_eq_iUnion (st : State d) (U : Set (Vec d)) :
    testHoleSet st U = ⋃ C : s2bComps st U, U ∩ (C : Set (Vec d)) := by
  rw [s2b_testHoleSet_eq]
  apply Subset.antisymm
  · intro y hy
    exact mem_iUnion.mpr ⟨⟨_, s2b_comp_mem hy.2 hy.1⟩, hy.1, s2b_mem_comp_self hy.2⟩
  · refine iUnion_subset fun C y hy => ⟨hy.1, ?_⟩
    obtain ⟨x, _, hx⟩ := C.2
    exact s2b_comp_subset st x (hx ▸ hy.2)

theorem s2b_piece_subset {C : Set (Vec d)} (hC : C ∈ s2bComps st U) :
    U ∩ C ⊆ testHoleSet st U := by
  rw [s2b_testHoleSet_eq_iUnion]
  exact subset_iUnion (fun C : s2bComps st U => U ∩ (C : Set (Vec d))) ⟨C, hC⟩

theorem s2b_pairwise_disjoint (st : State d) (U : Set (Vec d)) :
    Pairwise (Function.onFun Disjoint fun C : s2bComps st U => U ∩ (C : Set (Vec d))) :=
  fun C C' h => (s2b_disjoint C.2 C'.2 fun e => h (Subtype.ext e)).mono inter_subset_right
    inter_subset_right

theorem s2b_finite_comps (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hU : Bornology.IsBounded U) : (s2bComps st U).Finite := by
  refine (finite_components_meeting (a := 3.6) (by norm_num) (by norm_num) hH hU).subset ?_
  rintro C ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- The balls of the labels of a component cover exactly the component. -/
theorem s2b_fill_compLabels (hH : IsAdmissibleHierarchy p.S n st.labels) (x : Vec d) :
    fillBalls (compLabels st x) 3.6 = comp st x := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact hβ.2 hyβ
  · intro y hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp (s2b_comp_subset st x hy)
    have h := ball_subset_component (a := 3.6) (by norm_num) hH hβ hyβ
    change _ ⊆ comp st y at h
    rw [s2b_comp_eq hy] at h
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, h⟩, hyβ⟩

/-- A point of `D̂` in a plateau ball `B_β(3.20)` lies in a plateau ball of the component. -/
theorem s2b_comp_inter_plateau (hH : IsAdmissibleHierarchy p.S n st.labels) (x : Vec d) :
    comp st x ∩ fillBalls st.labels 3.20 ⊆ fillBalls (compLabels st x) 3.20 := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy'
  have hr := expanded_radius_pos hH hβ
  have h36 : y ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (y - β.center) < 3.20 * (cRad d * β.radius) from hyβ).trans
      (mul_lt_mul_of_pos_right (by norm_num) hr)
  have h := ball_subset_component (a := 3.6) (by norm_num) hH hβ h36
  change _ ⊆ comp st y at h
  rw [s2b_comp_eq hy] at h
  exact mem_iUnion₂.mpr ⟨β, ⟨hβ, h⟩, hyβ⟩

/-- A component of bounded diameter has finitely many labels. -/
theorem s2b_finite_compLabels (hH : IsAdmissibleHierarchy p.S n st.labels) {x : Vec d}
    (hb : Bornology.IsBounded (comp st x)) : (compLabels st x).Finite := by
  refine (finite_labels_meeting_ten hH hb).subset ?_
  intro β hβ
  have hr := expanded_radius_pos hH hβ.1
  have hc : β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
    change vecEuclideanNorm (β.center - β.center) < _
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    exact mul_pos (by norm_num) hr
  have h10 : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (β.center - β.center) < _ from hc).trans
      (mul_lt_mul_of_pos_right (by norm_num) hr)
  exact ⟨hβ.1, β.center, h10, hβ.2 hc⟩

/-- The hypotheses of `p.fill`(ii) on `D_i = U ∩ D̂_i` (Section 8, Section 11). -/
theorem s2b_fillHypII (hH : IsAdmissibleHierarchy p.S n st.labels) (hU : IsFillWindow U)
    {x : Vec d} (hb : Bornology.IsBounded (comp st x)) :
    FillHypII p n (compLabels st x) (U ∩ comp st x) := by
  have hEq := s2b_fill_compLabels hH x
  refine ⟨st.labels, hH, fun _ h => h.1, s2b_finite_compLabels hH hb, ?_, ?_,
    Or.inr ⟨U, hU, by rw [hEq]⟩⟩
  · rw [hEq]
    intro y hy
    change comp st y ⊆ comp st x
    rw [s2b_comp_eq hy]
  · rw [hEq]
    exact fun β hβ h => ⟨hβ, h⟩

end IsotropicDrift.UpdateStage2b

end
