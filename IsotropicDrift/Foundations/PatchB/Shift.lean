/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import PDEFoundation.Sobolev.WeakDerivative.Algebra
import PDEFoundation.Sobolev.W1p.Local

/-!
# The unit-trace problem from the zero-trace problem

For `u = 1 + d_F` (Section 11) the zero-trace relation for `d_F` is the relation with
boundary datum `1` for `u`, and the local Sobolev regularity of `d_F` passes to `u`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ}

private theorem locallyIntegrable_of_memLp {B : Set (Vec d)} {v : Vec d → ℝ}
    (hv : MemLp v 2 (volume.restrict B)) : LocallyIntegrable v (volumeOn B) :=
  hv.locallyIntegrable (by norm_num)

/-- The unit shift of a zero-trace solution is a solution with boundary datum `1`. -/
theorem isDirichletSolution_one_add {B : Set (Vec d)} (hB : volume B ≠ ⊤) {A : Vec d → Mat d}
    {F : Vec d → Vec d} {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (h : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw) :
    IsDirichletSolution B A F (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun x => 1 + w x) Dw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.lt_top⟩
  have hconst : HasWeakGradientOn B (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
    convert HasWeakGradientOn.of_contDiff (U := B) (f := fun _ : Vec d => (1 : ℝ))
      contDiff_const using 1
    funext x i
    simp only [fderiv_const_apply, zero_apply, Pi.zero_apply]
  have hone : MemLp (fun _ : Vec d => (1 : ℝ)) 2 (volume.restrict B) := memLp_const 1
  refine ⟨hone, h2, hconst, hone.add h4, h5, ?_, ?_, h8⟩
  · have := hconst.add h6 (locallyIntegrable_of_memLp hone) (locallyIntegrable_of_memLp h4)
      (fun i => locallyIntegrable_const 0) (fun i => locallyIntegrable_of_memLp (h5 i))
    convert this using 1
    funext x
    simp
  · have e : (fun x => (1 + w x) - 1) = fun x => w x - 0 := funext fun x => by ring
    rw [e]
    exact h7

private theorem hasWeakGradientOn_const_one (B : Set (Vec d)) :
    HasWeakGradientOn B (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
  convert HasWeakGradientOn.of_contDiff (U := B) (f := fun _ : Vec d => (1 : ℝ))
    contDiff_const using 1
  funext x i
  simp only [fderiv_const_apply, zero_apply, Pi.zero_apply]

/-- Local `W^{1,q}` membership is preserved by adding the constant `1`. -/
theorem w1pLoc_one_add {U : Set (Vec d)} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Vec d → ℝ}
    (h : W1pLoc U q f) : W1pLoc U q (fun x => 1 + f x) := by
  intro V hV hcomp hVU
  obtain ⟨v0, hv0⟩ := h V hV hcomp hVU
  have hfin : volume V ≠ ⊤ :=
    ((hcomp.measure_lt_top (μ := volume)).trans_le' (measure_mono subset_closure)).ne
  have : IsFiniteMeasure (volumeOn V) := ⟨by simpa using hfin.lt_top⟩
  have hone : MemLp (fun _ : Vec d => (1 : ℝ)) q (volumeOn V) := memLp_const 1
  refine ⟨⟨fun x => 1 + v0.toFun x, v0.grad, hone.add v0.memLp, v0.gradMemLp, ?_⟩, ?_⟩
  · have hl : ∀ {v : Vec d → ℝ}, MemLp v q (volumeOn V) → LocallyIntegrable v (volumeOn V) :=
      fun hv => hv.locallyIntegrable hq
    have := (hasWeakGradientOn_const_one V).add v0.hasWeakGradient (hl hone) (hl v0.memLp)
      (fun i => locallyIntegrable_const 0) (fun i => hl (v0.gradMemLp i))
    convert this using 1
    funext x
    simp
  · filter_upwards [hv0] with x hx
    simp only [hx]

/-- The local regularity of `d_F` passes to `u = 1 + d_F`. -/
theorem isW1pLocOnWithGrad_one_add {U : Set (Vec d)} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (h : IsW1pLocOnWithGrad U q f Df)
    (hw : HasWeakGradientOn U (fun x => 1 + f x) Df) :
    IsW1pLocOnWithGrad U q (fun x => 1 + f x) Df :=
  ⟨w1pLoc_one_add hq h.1, hw, h.2.2⟩

end IsotropicDrift.Foundations.PatchB

end
