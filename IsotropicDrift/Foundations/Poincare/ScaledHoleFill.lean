/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.UnitHoleFill
import PDEFoundation.Sobolev.W1p.ConvexApprox.Kernel

/-!
# Uniform round-hole fills at every scale

For the annular Poincaré estimates we transport the unit collar fill to an arbitrary ball. Both energies
have the same volume factor under the rescaling.
-/

public section

open Set MeasureTheory
open scoped Pointwise

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem classicalGradient_rescale {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u)
    (a : ℝ) (ha : a ≠ 0) (z x : Vec d) :
    classicalGradient (fun w => a⁻¹ * u (a • w + z)) x =
      classicalGradient u (a • x + z) := by
  have h₁ := (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul a).add_const z)
  have h₂ := (hu.differentiable (by simp) (a • x + z)).hasFDerivAt.comp x h₁
  have h₃ := h₂.const_mul a⁻¹
  funext i
  rw [classicalGradient_apply,
    show fderiv ℝ (fun w => a⁻¹ * u (a • w + z)) x = _ from h₃.fderiv,
    classicalGradient_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha,
    one_mul]

private theorem contDiff_rescale {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u)
    (a : ℝ) (z : Vec d) :
    ContDiff ℝ 1 (fun w => a⁻¹ * u (a • w + z)) :=
  contDiff_const.mul (hu.comp ((contDiff_id.const_smul a).add contDiff_const))

/-- A centered smooth datum on any round collar can be filled inside the hole
with the same dimension- and ratio-dependent energy multiplier as at unit scale. -/
theorem exists_smooth_roundHole_fill (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : Vec d → ℝ, ContDiff ℝ 1 u →
        ∃ v : Vec d → ℝ, ContDiff ℝ 1 v ∧ EqOn v u (euclideanSphere z r) ∧
          (∫ x in euclideanBall z r, vecNormSq (classicalGradient v x)) ≤
            C * ∫ x in roundAnnulus z r (q * r), vecNormSq (classicalGradient u x) := by
  obtain ⟨C, hC, hfill⟩ := exists_unitHoleFill_energy hd hq (d := d)
  refine ⟨C, hC, fun z r hr u hu => ?_⟩
  let u₀ : Vec d → ℝ := fun x => r⁻¹ * u (r • x + z)
  obtain ⟨v₀, hv₀, hvEq, hvE⟩ := hfill u₀ (contDiff_rescale hu r z)
  let v : Vec d → ℝ := fun x => r * v₀ (r⁻¹ • (x - z))
  have hv : ContDiff ℝ 1 v :=
    contDiff_const.mul (hv₀.comp ((contDiff_id.sub contDiff_const).const_smul _))
  have hgeom (x : Vec d) : r • (r⁻¹ • (x - z)) + z = x := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hV (x : Vec d) :
      classicalGradient v x = classicalGradient v₀ (r⁻¹ • (x - z)) := by
    have h : v = (fun w => (r⁻¹)⁻¹ * v₀ (r⁻¹ • w + -(r⁻¹ • z))) := by
      funext w
      dsimp only [v]
      rw [inv_inv, smul_sub, sub_eq_add_neg]
    rw [h, classicalGradient_rescale hv₀ (r⁻¹) (inv_ne_zero hr.ne')]
    rw [smul_sub, sub_eq_add_neg]
  refine ⟨v, hv, ?_, ?_⟩
  · intro x hx
    have hx₀ : r⁻¹ • (x - z) ∈ euclideanSphere (0 : Vec d) 1 := by
      change euclideanSqDist _ _ = 1 ^ 2
      change vecNormSq (r⁻¹ • (x - z) - 0) = 1 ^ 2
      rw [sub_zero, vecNormSq_smul, show vecNormSq (x - z) = r ^ 2 from hx,
        ← mul_pow, inv_mul_cancel₀ hr.ne']
    dsimp only [v]
    rw [hvEq hx₀]
    dsimp only [u₀]
    rw [hgeom, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · have hBall := euclideanBall_eq_translateSet_smul_unit_of_pos z hr
    have hAnn : roundAnnulus z r (q * r) =
        translateSet z (r • roundAnnulus (0 : Vec d) 1 q) := by
      rw [smul_roundAnnulus hr, translateSet_roundAnnulus, smul_zero, zero_add, mul_one, mul_comm r q]
    simp_rw [hV]
    rw [hBall, setIntegral_comp_subRight_translateSet z
      (r • euclideanBall (0 : Vec d) 1) (fun x => vecNormSq (classicalGradient v₀ (r⁻¹ • x))),
      setIntegral_comp_inv_smul_smul_set_of_pos hr (euclideanBall (0 : Vec d) 1)
        (fun x => vecNormSq (classicalGradient v₀ x)), hAnn]
    have huE : (∫ x in roundAnnulus (0 : Vec d) 1 q, vecNormSq (classicalGradient u₀ x)) =
        ∫ x in roundAnnulus (0 : Vec d) 1 q, vecNormSq (classicalGradient u (r • x + z)) := by
      simp_rw [show ∀ x, classicalGradient u₀ x = classicalGradient u (r • x + z) from
        classicalGradient_rescale hu r hr.ne' z]
    rw [huE] at hvE
    rw [setIntegral_comp_smul_add_of_pos hr z
      (roundAnnulus (0 : Vec d) 1 q) (fun x => vecNormSq (classicalGradient u x)),
      smul_eq_mul] at hvE
    rw [smul_eq_mul]
    have hfac : r ^ d * (C * ((r ^ d)⁻¹ *
        ∫ x in translateSet z (r • roundAnnulus (0 : Vec d) 1 q),
          vecNormSq (classicalGradient u x))) =
        C * ∫ x in translateSet z (r • roundAnnulus (0 : Vec d) 1 q),
          vecNormSq (classicalGradient u x) := by
      calc
        _ = (r ^ d * (r ^ d)⁻¹) *
            (C * ∫ x in translateSet z (r • roundAnnulus (0 : Vec d) 1 q),
              vecNormSq (classicalGradient u x)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    exact (mul_le_mul_of_nonneg_left hvE (by positivity : 0 ≤ r ^ d)).trans_eq hfac

end IsotropicDrift.Foundations.Poincare
