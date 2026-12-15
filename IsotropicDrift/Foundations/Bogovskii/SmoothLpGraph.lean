/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SmoothLpDensity
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative

/-!
# Linear readout of supported smooth scalar data

On an open set, continuous compactly supported test functions
with the same scalar Lebesgue class agree everywhere.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The scalar (L^p) readout is an injective linear map on the
bundled smooth tests of an open set. -/
@[expose] noncomputable def weakTestScalarLpLinearMap {d : ℕ} {U : Set (Vec d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hU : IsOpen U) :
    WeakTestFunction U →ₗ[ℝ] ScalarLp U p :=
  (((ContinuousLinearMap.fst ℝ (ScalarLp U p) (HilbertVectorLp U p)).comp
    (weakGradientGraph U p).toSubmodule.subtypeL).toLinearMap).comp
    (smoothCompactlySupportedW1pGraphLinearMap (p := p) hU)

/-- The linear readout and the direct scalar class of a smooth test agree. -/
@[simp] theorem weakTestScalarLpLinearMap_apply {d : ℕ} {U : Set (Vec d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hU : IsOpen U) (φ : WeakTestFunction U) :
    weakTestScalarLpLinearMap (p := p) hU φ = φ.toScalarLp p := rfl

/-- Two smooth tests of an open set with the same scalar class are equal. -/
theorem weakTestScalarLpLinearMap_injective {d : ℕ} {U : Set (Vec d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hU : IsOpen U) :
    Function.Injective (weakTestScalarLpLinearMap (p := p) hU) := by
  intro f g h
  rw [weakTestScalarLpLinearMap_apply, weakTestScalarLpLinearMap_apply] at h
  have he : f.toFun =ᵐ[volumeOn U] g.toFun := (f.coeFn_toScalarLp p).symm.trans
    (by rw [h]; exact g.coeFn_toScalarLp p)
  have hx := Measure.eqOn_open_of_ae_eq he hU
    f.contDiff.continuous.continuousOn g.contDiff.continuous.continuousOn
  apply WeakTestFunction.ext
  funext x
  by_cases hx' : x ∈ U
  · exact hx hx'
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx' (f.tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hx' (g.tsupport_subset h))]

end IsotropicDrift.Foundations.Bogovskii
