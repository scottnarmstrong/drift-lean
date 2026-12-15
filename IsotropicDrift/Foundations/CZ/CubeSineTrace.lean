/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CZ.CubeSine
public import IsotropicDrift.Foundations.Extension.Cube
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.Gluing.ContinuousTrace
import PDEFoundation.Geometry.AxisBox
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Sobolev.H1.ZeroBoundaryLimit

/-! # Zero trace of cube eigenfunctions

Section 16 of an earlier version. The explicit product modes
belong to the supported smooth closure in the manuscript cube.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE
variable {d : ℕ}

private theorem memH10_of_continuous_frontier_zero {U : Set (Vec d)} (hU : IsOpen U)
    (hcompact : IsCompact (closure U)) (u : H1Function U)
    (hc : Continuous u.toFun) (hz : ∀ x ∈ frontier U, u.toFun x = 0) :
    MemH10 U u.toFun := by
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨w, hw, hval, hgrad⟩ :=
    Gluing.hasRelativeZeroTrace_of_frontier_tendsto (U := univ)
      (by norm_num : (2 : ENNReal) ≠ ⊤) hU u.toW1pFunction (by
        intro x hx
        have h := (hc.continuousWithinAt (s := U) (x := x)).tendsto
        rw [hz x hx.2] at h
        exact h)
  let v (n : ℕ) := (w n).toH1Function
  have hs (n : ℕ) : tsupport ((w n).toFun) ⊆ U := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp (hw n) ⟨Set.mem_univ _, hn⟩ hx
  refine memH10_of_tendsto_H1 hU u v (fun n => ?_) ?_ (fun i => ?_)
  · apply (v n).memH10_of_hasSupportedSmoothApproximation
    exact Ch4Infra.nonempty_supportedSmoothApproximation_of_compact hU (v n) (hs n)
      (hcompact.of_isClosed_subset (isClosed_tsupport _) ((hs n).trans subset_closure))
      (fun x _ hx => image_eq_zero_of_notMem_tsupport hx)
  · apply hval.congr
    intro n
    exact eLpNorm_sub_swap (v n).toFun u.toFun
  · apply (hgrad i).congr
    intro n
    exact eLpNorm_sub_swap (fun x => (v n).grad x i) (fun x => u.grad x i)

/-- The product-sine mode has supported smooth (H^1) approximants on the
cube of side (R) centered at (z). -/
theorem mem_h10_cube_dirichlet_sine (z : Vec d) {R : ℝ} (hR : 0 < R) (k : Fin d → ℕ) :
    MemH10 (Extension.openCube z (R / 2)) (cubeDirichletSine z R k) := by
  let U := Extension.openCube z (R / 2)
  let Q := closedCenteredAxisCube z (R / 2)
  have hD : IsOpenBoundedConvexDomain U :=
    isOpenBoundedConvexDomain_axisBox (fun i => z i - R / 2) (fun i => z i + R / 2)
  have hsub : U ⊆ Q := by
    intro x hx
    apply mem_univ_pi.mpr
    intro i
    exact ⟨(mem_univ_pi.mp hx i).1.le, (mem_univ_pi.mp hx i).2.le⟩
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : closure U ⊆ Q := closure_minimal hsub hQ.isClosed
  let u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hD
    ((cont_diff_cube_dirichlet_sine z R k).of_le (by simp))
  change MemH10 U u.toFun
  apply memH10_of_continuous_frontier_zero hD.isOpen
    (hQ.of_isClosed_subset isClosed_closure hcl) u (cont_diff_cube_dirichlet_sine z R k).continuous
  intro x hx
  have hn : x ∉ U := by
    rw [hD.isOpen.frontier_eq] at hx
    exact hx.2
  have hb := mem_univ_pi.mp (hcl hx.1)
  have hface : ∃ i, x i = z i - R / 2 ∨ x i = z i + R / 2 := by
    classical
    by_contra h
    apply hn
    apply mem_univ_pi.mpr
    intro i
    have hi : ¬ (x i = z i - R / 2 ∨ x i = z i + R / 2) := fun hi => h ⟨i, hi⟩
    exact ⟨lt_of_le_of_ne (hb i).1 (Ne.symm (fun he => hi (Or.inl he))),
      lt_of_le_of_ne (hb i).2 (fun he => hi (Or.inr he))⟩
  obtain ⟨i, hi⟩ := hface
  exact cube_dirichlet_sine_eq_zero_of_face z hR k x i hi

end IsotropicDrift.Foundations.CZ
