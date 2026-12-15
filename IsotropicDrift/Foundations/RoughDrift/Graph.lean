/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
public import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative
import all IsotropicDrift.Foundations.RoughDrift.Rellich.Hilbert

/-!
# Representatives for the zero-trace Hilbert graph

The representative form of the weak equation and the compact operator on the Hilbert graph use
the same value and gradient classes.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Cache the standard operator-norm group on the energy dual for nested linear maps. -/
scoped instance h10DualNormedAddCommGroup (hU : IsOpen U) :
    NormedAddCommGroup (Rellich.H10HilbertGraph hU →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Cache the standard real normed-space structure on the energy dual. -/
scoped instance h10DualNormedSpace (hU : IsOpen U) :
    NormedSpace ℝ (Rellich.H10HilbertGraph hU →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- A zero-trace representative determines a point of the library Hilbert graph. -/
def toH10HilbertGraph (hU : IsOpen U) (v : H10Function U) : Rellich.H10HilbertGraph hU :=
  ⟨H1HilbertGraph.ofH1Graph (v.toH10Graph hU).1, by
    change Rellich.h1HilbertToGraph (H1HilbertGraph.ofH1Graph (v.toH10Graph hU).1) ∈
      (h10GraphClosedSubmodule hU).toSubmodule
    change H1HilbertGraph.toH1Graph (H1HilbertGraph.ofH1Graph (v.toH10Graph hU).1) ∈ _
    rw [H1HilbertGraph.toH1Graph_ofH1Graph]
    exact (v.toH10Graph hU).2⟩

/-- Forgetting the Hilbert norm preserves the representative's graph point. -/
theorem h10HilbertToGraph_toH10HilbertGraph (hU : IsOpen U) (v : H10Function U) :
    Rellich.h10HilbertToGraph hU (toH10HilbertGraph hU v) = v.toH10Graph hU := by
  apply Subtype.ext
  change H1HilbertGraph.toH1Graph (H1HilbertGraph.ofH1Graph (v.toH10Graph hU).1) = _
  exact H1HilbertGraph.toH1Graph_ofH1Graph _

/-- Every element of the Hilbert graph has a zero-trace Sobolev representative. -/
theorem exists_toH10HilbertGraph (hU : IsOpen U) (z : Rellich.H10HilbertGraph hU) :
    ∃ v : H10Function U, toH10HilbertGraph hU v = z := by
  obtain ⟨v, hv⟩ := H10Graph.exists_toH10Function hU (Rellich.h10HilbertToGraph hU z)
  refine ⟨v, Subtype.ext ?_⟩
  change H1HilbertGraph.ofH1Graph (v.toH10Graph hU).1 = z.1
  rw [hv]
  change H1HilbertGraph.ofH1Graph (H1HilbertGraph.toH1Graph z.1) = z.1
  exact H1HilbertGraph.ofH1Graph_toH1Graph _

/-- The gradient projection on the zero-boundary Hilbert graph. -/
@[expose] def h10Gradient (hU : IsOpen U) :
    Rellich.H10HilbertGraph hU →L[ℝ] HilbertVectorLp U 2 :=
  H1HilbertGraph.gradientCLM.comp (Rellich.h10HilbertClosedSubmodule hU).toSubmodule.subtypeL

/-- The gradient projection extracts the representative's Euclidean gradient class. -/
theorem h10Gradient_toH10HilbertGraph (hU : IsOpen U) (v : H10Function U) :
    h10Gradient hU (toH10HilbertGraph hU v) = v.toH1Function.gradMemL2.toHilbertVectorLp := by
  let z := toH10HilbertGraph hU v
  have h := congrArg (fun w : H10Graph hU => w.1.1.2)
      (h10HilbertToGraph_toH10HilbertGraph hU v)
  change h10Gradient hU z = _ at h
  exact h

/-- The value projection on the zero-boundary Hilbert graph. -/
@[expose] def h10Value (hU : IsOpen U) :
    Rellich.H10HilbertGraph hU →L[ℝ] ScalarLp U 2 :=
  H1HilbertGraph.valueCLM.comp (Rellich.h10HilbertClosedSubmodule hU).toSubmodule.subtypeL

/-- The value projection extracts the representative's scalar class. -/
theorem h10Value_toH10HilbertGraph (hU : IsOpen U) (v : H10Function U) :
    h10Value hU (toH10HilbertGraph hU v) = v.toH1Function.memL2.toLp v.toFun := by
  let z := toH10HilbertGraph hU v
  have h := congrArg (fun w : H10Graph hU => w.1.1.1)
      (h10HilbertToGraph_toH10HilbertGraph hU v)
  change h10Value hU z = _ at h
  exact h

/-- The graph norm is the Hilbert product of the value and Euclidean gradient norms. -/
theorem norm_sq_h10HilbertGraph (hU : IsOpen U) (v : Rellich.H10HilbertGraph hU) :
    ‖v‖ ^ 2 = ‖h10Value hU v‖ ^ 2 + ‖h10Gradient hU v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 v.1.1

/-- Poincaré on a bounded open set controls the Hilbert graph norm by the gradient.
The constant depends on the dimension and domain. -/
theorem exists_norm_sq_le_gradient (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Rellich.H10HilbertGraph hU,
      ‖v‖ ^ 2 ≤ C * ‖h10Gradient hU v‖ ^ 2 := by
  have hq : (2 : ℝ≥0∞) < testExponent d := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [← (show ENNReal.ofReal 2 = 2 by norm_num), testExponent,
      ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (by linarith))]
    exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hp : (2 : ℝ≥0∞) < sobolevTwoStar d := hq.trans (testExponent_lt_twoStar hd)
  let r := 1 / (2 : ℝ≥0∞).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal
  have hr : 0 < r := subcritical_volume_exponent_pos (by norm_num) hp
  let C := ((zeroBoundarySobolevConstantTwo d : ℝ≥0∞) * (volumeOn U) univ ^ r).toReal
  refine ⟨C ^ 2 + 1, by positivity, fun z => ?_⟩
  obtain ⟨v, rfl⟩ := exists_toH10HilbertGraph hU z
  have hv := eLpNorm_indicator_h10_le hd hp.le v MeasurableSet.univ
  rw [Set.indicator_univ, euclideanFieldELpNormOn_two_eq_enorm v.toH1Function.gradMemL2] at hv
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUB.measure_lt_top.ne
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hr.le (measure_lt_top (volumeOn U) univ).ne).ne) hv
  have hbound : ‖h10Value hU (toH10HilbertGraph hU v)‖ ≤
      C * ‖h10Gradient hU (toH10HilbertGraph hU v)‖ := by
    rw [h10Value_toH10HilbertGraph, h10Gradient_toH10HilbertGraph, Lp.norm_toLp]
    simp only [C, ENNReal.toReal_mul, toReal_enorm] at hb ⊢
    linarith only [hb]
  rw [norm_sq_h10HilbertGraph, add_mul, one_mul]
  gcongr
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- The subcritical inclusion extracts the representative's value almost everywhere. -/
theorem coeFn_h10HilbertToLp_toH10HilbertGraph (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d)
    (v : H10Function U) :
    ⇑(Rellich.h10HilbertToLp hd hU hUB hq (toH10HilbertGraph hU v)) =ᵐ[volumeOn U] v.toFun := by
  rw [Rellich.h10HilbertToLp, ContinuousLinearMap.comp_apply,
    h10HilbertToGraph_toH10HilbertGraph]
  exact Rellich.coeFn_h10ToLp_toH10Graph hd hU hUB hq v

end

end IsotropicDrift.Foundations.RoughDrift
