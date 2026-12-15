/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.NativeLpInjectedDuality
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Dual functionals controlled only by a gradient

Section 4 of an earlier version (E.4), a scalar mean-zero datum defines a linear
functional of the gradient alone by a Sobolev–Poincaré estimate.
The descended functional extends with the same bound.
-/

public section

namespace IsotropicDrift.Foundations.Poincare

/-- A linear functional bounded by the norm of the image extends through
the image with the same bound, even if the map has a kernel. -/
theorem exists_extension_of_norm_le_image {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →ₗ[ℝ] Y) (L : X →ₗ[ℝ] ℝ)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖L x‖ ≤ K * ‖A x‖) :
    ∃ F : Y →L[ℝ] ℝ, (∀ x, F (A x) = L x) ∧ ‖F‖ ≤ K := by
  have hker : LinearMap.ker A ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hle := h x
    rw [hx, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let R := LinearMap.range A
  let B : R →ₗ[ℝ] ℝ :=
    ((LinearMap.ker A).liftQ L hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hB (x : X) : B ⟨A x, LinearMap.mem_range_self A x⟩ = L x := by
    dsimp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hb (y : R) : ‖B y‖ ≤ K * ‖y‖ := by
    obtain ⟨x, hx⟩ := y.2
    have he : y = ⟨A x, LinearMap.mem_range_self A x⟩ := Subtype.ext hx.symm
    rw [he, hB]
    exact h x
  obtain ⟨F, hF, hnorm⟩ := exists_extension_norm_eq R (B.mkContinuous K hb)
  refine ⟨F, fun x => ?_, hnorm.trans_le (LinearMap.mkContinuous_norm_le _ hK _)⟩
  rw [hF ⟨A x, LinearMap.mem_range_self A x⟩]
  exact hB x

end IsotropicDrift.Foundations.Poincare
