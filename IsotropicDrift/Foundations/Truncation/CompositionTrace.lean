/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import PDEFoundation.Sobolev.Ch4.H10

/-!
# Zero trace for the multiplicative tests

A Lipschitz function of h has zero trace if the scalar map fixes the
prescribed constant trace, or if the composed function vanishes near
the outer boundary. Both constructions preserve its weak gradient.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Truncation

/-- Replace a Sobolev representative supported on a compact subset of the
domain by its zero extension there, preserving its weak gradient. -/
theorem exists_h10_of_compact_inside {d : ℕ} {U K : Set (Vec d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (u : H1Function U)
    (hzero : EqOn u.toFun 0 (U \ K)) :
    ∃ v : H10Function U, EqOn v.toFun u.toFun U ∧ v.grad = u.grad := by
  let f := U.indicator u.toFun
  have hf : MemLp f 2 (volumeOn U) := u.memL2.indicator hU.measurableSet
  have heq : EqOn f u.toFun U := fun _ hx => indicator_of_mem hx _
  let z : H1Function U :=
    { toFun := f
      grad := u.grad
      memL2 := hf
      gradMemL2 := u.gradMemL2
      hasWeakGradient := fun i =>
        (u.hasWeakPartialDerivOn i).congr_value_eqOn hU.measurableSet
          (locallyIntegrableOn_of_memL2On u.memL2) (locallyIntegrableOn_of_memL2On hf)
          (locallyIntegrableOn_of_memL2On (u.gradMemL2 i)) heq.symm }
  have hs : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    apply hx
    by_cases hxu : x ∈ U
    · exact (heq hxu).trans (hzero ⟨hxu, hn⟩)
    · exact indicator_of_notMem hxu _
  let v := toH10OfCompact hU z (hs.trans hKU)
    (hK.of_isClosed_subset isClosed_closure hs)
    (fun _ _ hx => image_eq_zero_of_notMem_tsupport hx)
  exact ⟨v, heq, rfl⟩

/-- Transferring the constant trace 1 through a globally Lipschitz scalar
map which vanishes at 1. -/
theorem exists_h10_comp_of_trace_one {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ∞) (h : H1Function U)
    (htrace : MemH10 U (fun x => h x - 1)) {G : ℝ → ℝ} {B : ℝ≥0}
    (hG : LipschitzWith B G) (hG1 : G 1 = 0) :
    ∃ v : H10Function U, v.toFun = G ∘ h.toFun ∧
      ∀ x, v.grad x = deriv G (h x) • h.grad x := by
  obtain ⟨q, hq⟩ := htrace
  have hshift : LipschitzWith 1 (fun t : ℝ => t + 1) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
  have hG' : LipschitzWith B (fun t => G (t + 1)) := by
    simpa only [mul_one, Function.comp_def] using hG.comp hshift
  have hz := SobolevAdapt.memH10_compLipschitz hU hfin q hG' (by simpa using hG1)
  let u := SobolevAdapt.compLipschitz hU h hG (Or.inr hfin)
  have hv : MemH10 U u.toFun := by
    have he : u.toFun = fun x => G (q.toH1Function.toFun x + 1) := by
      funext x
      change G (h x) = G (q.toH1Function.toFun x + 1)
      rw [congrFun hq x]
      congr 1
      ring
    exact he.symm ▸ hz
  exact ⟨ofMemH10 hU u hv, rfl, fun _ => rfl⟩

end IsotropicDrift.Foundations.Truncation
