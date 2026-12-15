/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.RepresentativeCongruence
import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Weak gradients on a level set

At the exceptional level of the capped power, the gradient vanishes almost
everywhere, as used in Section 9.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

private theorem deriv_zero_of_unequal_sides {f : ℝ → ℝ} {a b l : ℝ}
    (h₁ : HasDerivWithinAt f a (Ici l) l) (h₂ : HasDerivWithinAt f b (Iic l) l)
    (hne : a ≠ b) : deriv f l = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro hf
  exact hne ((h₁.derivWithin (uniqueDiffWithinAt_Ici l)).symm.trans
    ((hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici l)).trans
      ((hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic l)).symm.trans
        (h₂.derivWithin (uniqueDiffWithinAt_Iic l)))))

private theorem deriv_min_level (l : ℝ) : deriv (fun t : ℝ => min t l) l = 0 := by
  apply deriv_zero_of_unequal_sides (a := 0) (b := 1)
  · exact (hasDerivAt_const l l).hasDerivWithinAt.congr_of_mem
      (fun t ht => min_eq_right ht) le_rfl
  · exact (hasDerivAt_id l).hasDerivWithinAt.congr_of_mem
      (fun t ht => min_eq_left ht) le_rfl
  · exact zero_ne_one

private theorem deriv_max_level (l : ℝ) : deriv (fun t : ℝ => max (t - l) 0) l = 0 := by
  apply deriv_zero_of_unequal_sides (a := 1) (b := 0)
  · exact ((hasDerivAt_id l).sub_const l).hasDerivWithinAt.congr_of_mem
      (fun t ht => max_eq_left (sub_nonneg.mpr ht)) le_rfl
  · exact (hasDerivAt_const l 0).hasDerivWithinAt.congr_of_mem
      (fun t ht => max_eq_right (sub_nonpos.mpr ht)) le_rfl
  · exact one_ne_zero

/-- The weak gradient of an (H¹) function vanishes a.e. on each level set.
This makes the derivative convention at the cap immaterial in Section 9. -/
theorem ae_grad_eq_zero_on_level {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) (u : H1Function U) (l : ℝ) :
    ∀ᵐ x ∂volume.restrict U, u.toFun x = l → u.grad x = 0 := by
  let u₁ := SobolevAdapt.compLipschitz hU u (LipschitzWith.id.min_const l) (Or.inr hfin)
  have hLip : LipschitzWith 1 (fun t : ℝ => max (t - l) 0) := by
    have hsub : LipschitzWith 1 (fun t : ℝ => t - l) :=
      LipschitzWith.of_dist_le_mul fun x y => by rw [dist_sub_right, NNReal.coe_one, one_mul]
    exact hsub.max_const 0
  let u₂ := SobolevAdapt.compLipschitz hU u hLip (Or.inr hfin)
  have hval : (u₁ + u₂).toFun = u.toFun := by
    rw [H1Function.add_toFun]
    funext x
    change min (u.toFun x) l + max (u.toFun x - l) 0 = u.toFun x
    rcases le_total (u.toFun x) l with hx | hx
    · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), add_zero]
    · rw [min_eq_right hx, max_eq_left (sub_nonneg.mpr hx), add_sub_cancel]
  have hg : ∀ᵐ x ∂volume.restrict U, ∀ i : Fin d, (u₁ + u₂).grad x i = u.grad x i :=
    ae_all_iff.2 (fun i => H1Function.grad_coord_ae_eq_of_toFun_eq hU _ _ hval i)
  filter_upwards [hg] with x hx hlx
  funext i
  have h := hx i
  rw [H1Function.add_grad] at h
  change deriv (fun t : ℝ => min t l) (u.toFun x) * u.grad x i +
    deriv (fun t : ℝ => max (t - l) 0) (u.toFun x) * u.grad x i = u.grad x i at h
  simpa only [hlx, deriv_min_level, deriv_max_level, zero_mul, add_zero, Pi.zero_apply] using h.symm

end IsotropicDrift.Foundations.HarnackCore

end
