/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Graph
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.RoughDrift.Rellich.Hilbert

/-!
# Sobolev graph representatives for solution operators

Trace equations become affine identities in the Hilbert realization of the
Sobolev graph, so convergence is strong in the value and gradient.
-/

public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The (H^1) class of a concrete Sobolev function in the Hilbert graph. -/
@[expose] def sobolevClass (u : H1Function U) : H1HilbertGraph U :=
  H1HilbertGraph.ofH1Graph u.toW1pFunction.toW1pGraph

/-- The (H^1) class retains the value almost everywhere. -/
theorem coeFn_sobolevClass_value (u : H1Function U) :
    ⇑(sobolevClass u).value =ᵐ[volumeOn U] u.toFun :=
  u.toW1pFunction.coeFn_toW1pGraph_fst

/-- The (H^1) class retains the gradient almost everywhere. -/
theorem coeFn_sobolevClass_gradient (u : H1Function U) :
    ⇑(sobolevClass u).gradient =ᵐ[volumeOn U] toHilbertVecField u.grad :=
  u.toW1pFunction.coeFn_toW1pGraph_snd

theorem sobolevClass_value (u : H1Function U) :
    (sobolevClass u).value = u.memL2.toLp u.toFun :=
  Lp.ext ((coeFn_sobolevClass_value u).trans u.memL2.coeFn_toLp.symm)

theorem sobolevClass_gradient (u : H1Function U) :
    (sobolevClass u).gradient = u.gradMemL2.toHilbertVectorLp :=
  Lp.ext ((coeFn_sobolevClass_gradient u).trans u.gradMemL2.coeFn_toHilbertVectorLp.symm)

theorem sobolevClass_eq_add (hU : IsOpen U) {u g : H1Function U} {w : H10Function U}
    (hval : ∀ᵐ x ∂volumeOn U, u.toFun x - g.toFun x = w.toFun x)
    (hgrad : ∀ᵐ x ∂volumeOn U, u.grad x - g.grad x = w.grad x) :
    sobolevClass u = sobolevClass g + (toH10HilbertGraph hU w : H1HilbertGraph U) := by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · change (sobolevClass u).value =
      (sobolevClass g).value + h10Value hU (toH10HilbertGraph hU w)
    rw [h10Value_toH10HilbertGraph]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (sobolevClass g).value (w.memL2.toLp w.toFun),
      coeFn_sobolevClass_value u, coeFn_sobolevClass_value g, w.memL2.coeFn_toLp, hval]
      with x hadd hu hg hw hx
    rw [hadd, Pi.add_apply, hu, hg, hw, ← hx, add_sub_cancel]
  · change (sobolevClass u).gradient =
      (sobolevClass g).gradient + h10Gradient hU (toH10HilbertGraph hU w)
    rw [h10Gradient_toH10HilbertGraph]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (sobolevClass g).gradient w.gradMemL2.toHilbertVectorLp,
      coeFn_sobolevClass_gradient u, coeFn_sobolevClass_gradient g,
      w.gradMemL2.coeFn_toHilbertVectorLp, hgrad] with x hadd hu hg hw hx
    rw [hadd, Pi.add_apply, hu, hg, hw]
    change (u.grad x).toHilbertVec = (g.grad x + w.grad x).toHilbertVec
    rw [← hx, add_sub_cancel]

end

end IsotropicDrift.Foundations.SolutionOperators
