/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Cutoff.Ball
public import PDEFoundation.Measure.BallVolume

/-! # Capacity cutoffs for Euclidean balls (Section 13, capacitary decay; AN-24)

For `B_r(x) ⊆ B_R(x)` there is a smooth cutoff `ψ`, equal to `1` on `B_r(x)`, supported in
`B_R(x)`, with `|∇ψ| ≤ 32/(R-r)` and `∫|∇ψ|² ≤ C_d R^d/(R-r)²`, `C_d = 32²|B_1|`; at the scale
`r = aℓ`, `R = bℓ` this is `≤ C_d b^d (b-a)^{-2} ℓ^{d-2}`, the energy bound `I ≤ C ℓ^{d-2}` used
for the capacitary potential. Built from EllipticRegularityLean's `quantitativeBallCutoff`.
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open MeasureTheory PDE

variable {d : ℕ}

/-- The cutoff between two concentric Euclidean balls with the quantitative gradient bound and the
energy bound. -/
theorem exists_capacity_cutoff (x : Vec d) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ euclideanBall x R ∧ (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
      (∀ y ∈ euclideanBall x r, ψ y = 1) ∧
      (∀ y, vecEuclideanNorm (classicalGradient ψ y) ≤ 32 / (R - r)) ∧
      ∫ y, vecEuclideanNorm (classicalGradient ψ y) ^ 2 ≤
        (32 / (R - r)) ^ 2 * (volume (euclideanBall x R)).toReal := by
  let η := quantitativeBallCutoff x hr hrR
  refine ⟨η.toFun, η.smooth, η.hasCompactSupport, η.tsupport_subset, fun y => ⟨η.nonneg y,
    η.le_one y⟩, η.eq_one_on_inner, η.gradient_bound, ?_⟩
  have hzero : ∀ y ∉ euclideanBall x R, vecEuclideanNorm (classicalGradient η.toFun y) ^ 2 = 0 := by
    intro y hy
    have hy' : y ∉ tsupport η.toFun := fun h => hy (η.tsupport_subset h)
    have hf : fderiv ℝ η.toFun y = 0 := fderiv_of_notMem_tsupport ℝ hy'
    have : classicalGradient η.toFun y = 0 := by
      funext i; rw [classicalGradient_apply, hf]; rfl
    rw [this, vecEuclideanNorm_eq_zero_iff.mpr rfl]; ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hK : 0 ≤ 32 / (R - r) := div_nonneg (by norm_num) (sub_pos.mpr hrR).le
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := euclideanBall x R)
    (f := fun y => vecEuclideanNorm (classicalGradient η.toFun y) ^ 2)
    (C := (32 / (R - r)) ^ 2) (lt_top_iff_ne_top.mpr (volume_euclideanBall_ne_top x (hr.trans hrR.le)))
    (fun y _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (η.gradient_bound y) 2)
  exact (le_abs_self _).trans (this.trans_eq (by rw [Measure.real]))

/-- Scaling: for `0 < a < b` and `ℓ > 0` the cutoff between `B_{aℓ}` and `B_{bℓ}` has energy
`≤ C_d b^d (b-a)^{-2} ℓ^{d-2}`, `C_d = 32² |B_1|`. -/
theorem exists_capacity_cutoff_scaled (x : Vec d) {a b ℓ : ℝ} (ha : 0 < a) (hab : a < b)
    (hℓ : 0 < ℓ) :
    ∃ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ euclideanBall x (b * ℓ) ∧ (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
      (∀ y ∈ euclideanBall x (a * ℓ), ψ y = 1) ∧
      (∀ y, vecEuclideanNorm (classicalGradient ψ y) ≤ 32 / ((b - a) * ℓ)) ∧
      ∫ y, vecEuclideanNorm (classicalGradient ψ y) ^ 2 ≤
        (32 ^ 2 * (volume (euclideanBall (0 : Vec d) 1)).toReal) * b ^ d / (b - a) ^ 2 *
          ℓ ^ d / ℓ ^ 2 := by
  have hr : 0 ≤ a * ℓ := by positivity
  have hrR : a * ℓ < b * ℓ := by nlinarith
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_capacity_cutoff x hr hrR
  refine ⟨ψ, h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro y; refine (h6 y).trans_eq ?_; congr 1; ring
  · refine h7.trans_eq ?_
    have hb : 0 < b * ℓ := by nlinarith
    rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos x hb]
    have : b * ℓ - a * ℓ = (b - a) * ℓ := by ring
    rw [this]
    have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    rw [mul_pow]; ring

end IsotropicDrift.Foundations.HarnackTools
