/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitBumps
public import IsotropicDrift.Construction.KitFlat
public import IsotropicDrift.Foundations.UpdateKernel.Distribution
import PDEFoundation.Sobolev.ClassicalLaplacian

/-!
# Scaled bounds for a general admissible mollifier

Section 11. For any `Φ` with `MollifierSpec Φ`, `Φ_S = S^{-d} Φ(·/S)` obeys
`|Φ_S| ≤ A S^{-d}`, `|∂_i Φ_S| ≤ M S^{-d-1}`, and `|∂_iΦ_S(x') - ∂_iΦ_S(x)| ≤ M S^{-d-2}|x'-x|`,
with `A, M` depending on `Φ` alone. Ported (adapted from the radial case) from
`Foundations/NewtonForms/MollifierScaling.lean`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE Foundations.UpdateKernel

variable {d : ℕ} {Φ : Vec d → ℝ}

theorem contDiff_mollifierScaled (hΦ : MollifierSpec Φ) (S : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifierScaled Φ S) :=
  contDiff_const.mul (hΦ.1.comp (contDiff_id.const_smul S⁻¹))

/-- The derivative of the scaled mollifier is the rescaled derivative. -/
theorem coordDeriv_mollifierScaled (hΦ : MollifierSpec Φ) {S : ℝ} (hS : 0 < S) (i : Fin d)
    (x : Vec d) :
    euclideanCoordDeriv i (mollifierScaled Φ S) x =
      S⁻¹ ^ d * S⁻¹ * euclideanCoordDeriv i Φ (S⁻¹ • x) := by
  have hpow : S ^ (-(d : ℝ)) = S⁻¹ ^ d := by
    rw [Real.rpow_neg hS.le, Real.rpow_natCast, inv_pow]
  have hf : mollifierScaled Φ S = fun y => S⁻¹ ^ d * Φ (S⁻¹ • y) := by
    funext y
    simp only [mollifierScaled, hpow]
  have hd : DifferentiableAt ℝ Φ (S⁻¹ • x) := (hΦ.1.differentiable (by simp)) _
  have h : HasFDerivAt (fun y : Vec d => S⁻¹ ^ d * Φ (S⁻¹ • y))
      (S⁻¹ ^ d • (fderiv ℝ Φ (S⁻¹ • x)).comp
        (S⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) x :=
    (hd.hasFDerivAt.comp x
      ((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt.const_smul S⁻¹)).const_mul _
  unfold euclideanCoordDeriv
  rw [hf, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  ring

/-- The topological support of the scaled mollifier lies in the closed scale ball. -/
theorem tsupport_mollifierScaled_subset (hΦ : MollifierSpec Φ) {S : ℝ} (hS : 0 < S) :
    tsupport (mollifierScaled Φ S) ⊆ euclideanClosedBall (0 : Vec d) S := by
  refine closure_minimal (fun w hw => ?_) (isClosed_euclideanClosedBall _ _)
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero]
  by_contra hn
  exact hw (mollifierScaled_eq_zero hΦ hS (not_le.mp hn).le)

/-- The derivative of the scaled mollifier vanishes outside the closed scale ball. -/
theorem fderiv_mollifierScaled_eq_zero (hΦ : MollifierSpec Φ) {S : ℝ} (hS : 0 < S) {y : Vec d}
    (hy : S < vecEuclideanNorm y) : fderiv ℝ (mollifierScaled Φ S) y = 0 := by
  refine fderiv_of_notMem_tsupport ℝ fun h => ?_
  have := tsupport_mollifierScaled_subset hΦ hS h
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero] at this
  linarith

/-- Uniform scaled bounds for `Φ_S`, its first derivatives and their increments. -/
theorem exists_mollifierScaled_bounds (hΦ : MollifierSpec Φ) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ {S : ℝ}, 0 < S →
      (∀ y, |mollifierScaled Φ S y| ≤ A * S ^ (-(d : ℝ))) ∧
      ∀ (i : Fin d) (x : Vec d),
        |euclideanCoordDeriv i (mollifierScaled Φ S) x| ≤ M * (S⁻¹ ^ d * S⁻¹) ∧
        ∀ x' : Vec d,
          |euclideanCoordDeriv i (mollifierScaled Φ S) x' -
              euclideanCoordDeriv i (mollifierScaled Φ S) x| ≤
            M * (S⁻¹ ^ d * S⁻¹ * S⁻¹) * vecEuclideanNorm (x' - x) := by
  have hcs : HasCompactSupport Φ := by
    apply (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).of_isClosed_subset isClosed_closure
    intro y hy
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mpr
      (show vecEuclideanNorm (y - 0) < 1 from hΦ.2.2.2 hy).le
  obtain ⟨A, hA'⟩ := hΦ.1.continuous.abs.bounded_above_of_compact_support hcs.abs
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hD (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i Φ) :=
    contDiff_euclideanCoordDeriv hΦ.1 i
  have hDc (i : Fin d) : HasCompactSupport (euclideanCoordDeriv i Φ) :=
    hasCompactSupport_euclideanCoordDeriv hcs i
  have h0 (i : Fin d) := (hDc i).exists_bound_of_continuous (hD i).continuous
  have h1 (i : Fin d) := ((hDc i).fderiv ℝ).exists_bound_of_continuous
    ((hD i).continuous_fderiv (by simp))
  choose A' hA'' using h0
  choose B hB using h1
  have hA0' (i : Fin d) : 0 ≤ A' i := (norm_nonneg _).trans (hA'' i 0)
  have hB0 (i : Fin d) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  let C : ℝ := ∑ i, (A' i + B i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => add_nonneg (hA0' i) (hB0 i)
  have hAC (i : Fin d) : A' i ≤ C :=
    (le_add_of_nonneg_right (hB0 i)).trans (Finset.single_le_sum (f := fun i => A' i + B i)
      (fun i _ => add_nonneg (hA0' i) (hB0 i)) (Finset.mem_univ i))
  have hBC (i : Fin d) : B i ≤ C :=
    (le_add_of_nonneg_left (hA0' i)).trans (Finset.single_le_sum (f := fun i => A' i + B i)
      (fun i _ => add_nonneg (hA0' i) (hB0 i)) (Finset.mem_univ i))
  refine ⟨A, C, hA0, hC, fun {S} hS => ⟨fun y => ?_, fun i x => ?_⟩⟩
  · unfold mollifierScaled
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hS.le _), mul_comm]
    have hb := hA' (S⁻¹ • y)
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hS.le _)
  have hs : 0 ≤ S⁻¹ := inv_nonneg.mpr hS.le
  have hc : 0 ≤ S⁻¹ ^ d * S⁻¹ := mul_nonneg (pow_nonneg hs _) hs
  constructor
  · rw [coordDeriv_mollifierScaled hΦ hS, abs_mul, abs_of_nonneg hc, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [← Real.norm_eq_abs]
    exact (hA'' i _).trans (hAC i)
  intro x'
  rw [coordDeriv_mollifierScaled hΦ hS, coordDeriv_mollifierScaled hΦ hS, ← mul_sub,
    abs_mul, abs_of_nonneg hc]
  have hlip : ‖euclideanCoordDeriv i Φ (S⁻¹ • x') - euclideanCoordDeriv i Φ (S⁻¹ • x)‖ ≤
      C * ‖S⁻¹ • x' - S⁻¹ • x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hD i).differentiable (by simp) y)
      (fun y _ => (hB i y).trans (hBC i)) (mem_univ _) (mem_univ _)
  have hnorm : ‖S⁻¹ • x' - S⁻¹ • x‖ ≤ S⁻¹ * vecEuclideanNorm (x' - x) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ?_ hs
    refine (pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg _)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    exact abs_apply_le_vecEuclideanNorm (x' - x) k
  rw [Real.norm_eq_abs] at hlip
  refine (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hnorm hC))
    hc).trans_eq ?_
  ring

end IsotropicDrift.Construction

end
