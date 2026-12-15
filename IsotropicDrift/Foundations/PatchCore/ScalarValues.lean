/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.CutoffGeometry
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Foundations.PatchCore.WeightGeometry
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Scalar values in the compact correction

The scalar from the exact formula Section 11 equals (v+d_F)
on the target, is constant on every other hole, and has the support of
Section 11.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ}

/-- The scalar part of any output of `e.patch` has the values and support
claimed at Section 11. -/
theorem patch_out_scalar_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      ∀ (kit : Kit d) (tr : ℕ) (c : Vec d → Mat d) (F : Vec d → Vec d)
        (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d) (out : PatchOut d),
        IsPatchOut p kit n H tr D c F v Dv ξ out →
        ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
            (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
          (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
          (∀ D' ∈ holeSet H, D' ≠ D → ∃ b : ℝ,
            out.w =ᵐ[volume.restrict D'.carrier] fun _ => b) ∧
          (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0) := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
      (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
        (ForHierarchyScales.and (holeCutoff_eqOn_holes hd)
          (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
            (ForHierarchyScales.and (neighbor_ball_subset_of_meets_patch_ball hd)
              (patch_neighbors_finite hd)))))))
  intro K α S ⟨hRoots, hComp, hSupp, hCut, hNear, hNb, hFin⟩ E η Lam n H hH D hD p
    kit tr c F v Dv ξ out hout
  let I : Set (Hole d) := {i ∈ holeSet H | i ≠ D ∧
    (i.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}
  have hI : I.Finite := hFin n H hH D hD
  let χ := holeCutoff p H D
  let P := fun x => ∏ᶠ i ∈ I, (1 - holeCutoff p H i x)
  let ω := fun (i : Hole d) x => holeCutoff p H i x *
    ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)
  obtain ⟨hData, dF, DdF, Dχ, Dω, hsol, _, _, _, hEval⟩ := hout
  let dbar := fun (i : Hole d) => ⨍ x in clearA i.rootCenter i.rootRadius \ obstacleSet (holeBalls p H), dF x
  have hw : out.w =ᵐ[volume] (fun x => v x + P x * χ x * dF x +
      ∑ᶠ i ∈ I, χ i.rootCenter * ω i x * dbar i) := hEval.1
  obtain ⟨T, _, hTD, hvOutside⟩ := hData.2.2.2.2.2.1
  have hR (i : Hole d) (hi : i ∈ holeSet H) : 0 < i.rootRadius := by
    obtain ⟨⟨β, hβ, _, hr, _⟩, _⟩ := hRoots n H hH i hi
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hopen (i : Hole d) (hi : i ∈ holeSet H) : IsOpen i.carrier := by
    obtain ⟨z, _, he⟩ := hi.1
    rw [← he]
    apply IsOpen.connectedComponentIn
    exact isOpen_iUnion fun Q => isOpen_iUnion fun _ => eBall_isOpen Q.center Q.radius
  have hR₀ := hR D hD
  have hIgen (i : Hole d) (hi : i ∈ I) : holeGen p H i < holeGen p H D := by
    have hsub := eBall_mono_radius D.rootCenter
      (mul_le_mul_of_nonneg_right (by norm_num : (1.4 : ℝ) ≤ 2.2) hR₀.le)
    obtain ⟨x, hxi, hx⟩ := hi.2.2
    exact (hNear n H hH D hD i hi.1 hi.2.1 ⟨x, hxi, hsub hx⟩).1
  have hzero (i : Hole d) (hi : i ∈ I) (x : Vec d) (hx : x ∈ D.carrier) :
      holeCutoff p H i x = 0 :=
    (hCut E η Lam n H hH i hi.1).2 D hD hi.2.1.symm |>.2 (hIgen i hi).le hx
  have hωzero (i : Hole d) {x : Vec d} (h : holeCutoff p H i x = 0) : ω i x = 0 := by
    simp only [ω, h, zero_mul]
  have hωconst (D' : Hole d) (hD' : D' ∈ holeSet H)
      (i : Hole d) (hi : i ∈ I) {x : Vec d} (hx : x ∈ D'.carrier) :
      ω i x = ω i D'.rootCenter := by
    have hcen : D'.rootCenter ∈ D'.carrier :=
      (hRoots n H hH D' hD').2.2.1 (eBall_center_mem (hR D' hD'))
    have hval (j : Hole d) (hj : j ∈ I) :
        holeCutoff p H j x = holeCutoff p H j D'.rootCenter := by
      by_cases he : D' = j
      · subst j
        have h1 := (hCut E η Lam n H hH D' hD').1
        exact (h1 hx).trans (h1 hcen).symm
      · exact (hCut E η Lam n H hH j hj.1).2 D' hD' he |>.1 hx
    dsimp only [ω]
    rw [hval i hi]
    congr 1
    apply finprod_mem_congr rfl
    intro j hj
    apply finprod_congr
    intro _
    rw [hval j hj]
  refine ⟨dF, DdF, hsol, ?_, ?_, ?_⟩
  · filter_upwards [ae_mono Measure.restrict_le_self hw, ae_restrict_mem (hopen D hD).measurableSet]
      with x hx hxD
    have hP : P x = 1 := by
      dsimp only [P]
      rw [finprod_mem_eq_finite_toFinset_prod _ hI]
      exact Finset.prod_eq_one fun i hi => by rw [hzero i (hI.mem_toFinset.mp hi) x hxD, sub_zero]
    have hχ : χ x = 1 := (hCut E η Lam n H hH D hD).1 hxD
    rw [hx, hP, hχ, one_mul, one_mul, finsum_mem_eq_finite_toFinset_sum _ hI]
    have hsum : ∑ i ∈ hI.toFinset, χ i.rootCenter * ω i x * dbar i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hωzero i (hzero i (hI.mem_toFinset.mp hi) x hxD), mul_zero, zero_mul]
    rw [hsum, add_zero]
  · intro D' hD' hne
    refine ⟨∑ᶠ i ∈ I, χ i.rootCenter * ω i D'.rootCenter * dbar i, ?_⟩
    filter_upwards [ae_mono Measure.restrict_le_self hw, ae_mono Measure.restrict_le_self hvOutside,
      ae_restrict_mem (hopen D' hD').measurableSet] with x hx hvOutside hxD'
    have hxD : x ∉ D.carrier := by
      intro hxD
      apply hne
      apply (hComp n H hH).1.2 hD' hD
      exact (component_eq_at hD'.1 hxD').symm.trans (component_eq_at hD.1 hxD)
    have hv : v x = 0 := (hvOutside (fun h => hxD (hTD h))).1
    have hmask : P x * χ x = 0 := by
      by_cases hi : D' ∈ I
      · have hζ : holeCutoff p H D' x = 1 := (hCut E η Lam n H hH D' hD').1 hxD'
        have hP : P x = 0 := by
          dsimp only [P]
          rw [finprod_mem_eq_finite_toFinset_prod _ hI]
          exact Finset.prod_eq_zero (hI.mem_toFinset.mpr hi) (by rw [hζ, sub_self])
        rw [hP, zero_mul]
      · have hxχ : x ∉ tsupport χ := by
          intro h
          have hxball := hSupp E η Lam n H hH D hD h
          have hsmall := eBall_mono_radius D.rootCenter
            (mul_le_mul_of_nonneg_right (by norm_num : (1.39 : ℝ) ≤ 1.4) hR₀.le)
          exact hi ⟨hD', hne, x, hxD', hsmall hxball⟩
        rw [image_eq_zero_of_notMem_tsupport hxχ, mul_zero]
    rw [hx, hv, hmask, zero_mul, zero_add, zero_add]
    apply finsum_mem_congr rfl
    intro i hi
    rw [hωconst D' hD' i hi hxD']
  · filter_upwards [hw, hvOutside] with x hx hvOutside hOff
    have hv : v x = 0 := (hvOutside fun h => hOff (eBall_mono_radius _
      (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le)
      ((hRoots n H hH D hD).2.2.2 (hTD h)))).1
    have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hOff (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le)
        (hSupp E η Lam n H hH D hD h))
    rw [hx, hv, hχ, mul_zero, zero_mul, zero_add, zero_add, finsum_mem_eq_finite_toFinset_sum _ hI]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := hI.mem_toFinset.mp hi
    have hζ : holeCutoff p H i x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hOff (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR₀.le)
        ((hNb n H hH D hD i hi'.1 hi'.2.1 hi'.2.2).2
          (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hR i hi'.1).le)
            (hSupp E η Lam n H hH i hi'.1 h))))
    rw [hωzero i hζ, mul_zero, zero_mul]

end IsotropicDrift.Foundations.PatchCore
