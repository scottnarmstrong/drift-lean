/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.ScalarLpDuality
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Representing a bounded scalar testing functional

The weak derivative functional need only be defined on a space of tests with a linear
map into the conjugate (L^q) space. The testing bound passes it to the
range, Hahn–Banach extends it, and EllipticRegularityLean gives its (L^p) density.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Extend a linear functional bounded by the norm of a linear image. -/
theorem exists_dual_extension_of_bound {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : X →ₗ[ℝ] Y) (T : X →ₗ[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hT : ∀ x, ‖T x‖ ≤ A * ‖j x‖) :
    ∃ L : Y →L[ℝ] ℝ, ‖L‖ ≤ A ∧ ∀ x, L (j x) = T x := by
  have hj : LinearMap.ker j ≤ LinearMap.ker T := by
    intro x hx
    have h := hT x
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let R := LinearMap.range j
  let S : R →ₗ[ℝ] ℝ :=
    ((LinearMap.ker j).liftQ T hj).comp j.quotKerEquivRange.symm.toLinearMap
  have hS (x : X) : S (j.rangeRestrict x) = T x := by
    change ((LinearMap.ker j).liftQ T hj) (j.quotKerEquivRange.symm (j.rangeRestrict x)) = _
    rw [show j.quotKerEquivRange.symm (j.rangeRestrict x) = (LinearMap.ker j).mkQ x by
      exact j.quotKerEquivRange_symm_apply_image x (LinearMap.mem_range_self j x)]
    rfl
  have hSb (y : R) : ‖S y‖ ≤ A * ‖y‖ := by
    obtain ⟨x, hx⟩ := y.property
    have he : j.rangeRestrict x = y := Subtype.ext hx
    rw [← he, hS]
    exact hT x
  let S' := S.mkContinuous A hSb
  obtain ⟨L, hL, hN⟩ := exists_extension_norm_eq R S'
  exact ⟨L, hN.trans_le (S.mkContinuous_norm_le hA hSb), fun x =>
    (hL (j.rangeRestrict x)).trans (hS x)⟩

/-- A bounded testing functional has a scalar (L^p) density with the
same bound. This applies even when the tests are parametrized by a
linear map with a kernel. -/
theorem exists_scalarLp_density_of_test_bound {X α : Type*}
    [AddCommGroup X] [Module ℝ X] [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (p / (p - 1)))]
    (j : X →ₗ[ℝ] Lp ℝ (ENNReal.ofReal (p / (p - 1))) μ)
    (T : X →ₗ[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A) (hT : ∀ x, ‖T x‖ ≤ A * ‖j x‖) :
    ∃ g : Lp ℝ (ENNReal.ofReal p) μ, ‖g‖ ≤ A ∧
      ∀ x, T x = ∫ a, g a * j x a ∂μ := by
  obtain ⟨L, hL, hLt⟩ := exists_dual_extension_of_bound j T hA hT
  obtain ⟨g, hg, hG⟩ := exists_scalarLp_dual_density hp L
  exact ⟨g, hG.trans_le hL, fun x => (hLt x).symm.trans (hg _)⟩

end IsotropicDrift.Foundations.DeRham
