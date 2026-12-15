/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Foundations.NewtonForms.BallRepresentation
import IsotropicDrift.Foundations.NewtonForms.BallSolve
import IsotropicDrift.Foundations.NewtonGreen.GreenSolve

/-!
# The Dirichlet solution `∇w` of `-Δw = ∇·V` and the field `F = V + ∇w` (general mollifier)

Section 11. Adapted from the library `Foundations/NewtonForms/TestPairs.lean` (radial mollifier).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ} {Φ : Vec d → ℝ}

/-- `F = V + ∇Ψ` for a weak solution `Ψ ∈ H¹₀(B_{6S}(z))` of `-Δ Ψ = ∇·V`. -/
theorem exists_current_solution (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) (z : Vec d)
    (i : Fin d) {x : Vec d} (hx : x ∈ euclideanClosedBall z (2 * S)) :
    ∃ Ψ : H10Function (euclideanBall z (6 * S)),
      (∀ ψ : H10Function (euclideanBall z (6 * S)),
        (∫ y in euclideanBall z (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
          -∫ y in euclideanBall z (6 * S),
            vecDot (currentTest Φ S i x y) (ψ.grad y)) ∧
      ∀ᵐ y ∂volumeOn (euclideanBall z (6 * S)),
        currentField Φ S z i x y = currentTest Φ S i x y + Ψ.grad y := by
  have : NeZero d := ⟨by omega⟩
  have hR : 0 < 6 * S := by positivity
  have hθ0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hθ1 : (2 / 3 : ℝ) < 1 := by norm_num
  let B := euclideanBall z (6 * S)
  let A := euclideanBall z (2 / 3 * (6 * S))
  let f := currentSource Φ S i x
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hx
  have hfc : Continuous f :=
    (continuous_const.mul ((contDiff_euclideanCoordDeriv
      (contDiff_mollifierScaled hΦ S) i).continuous.comp
        (continuous_const.sub continuous_id))).neg
  -- the support of the test field lies in the source ball
  have hsmall : ∀ y : Vec d, x - y ∈ tsupport (mollifierScaled Φ S) → y ∈ A := by
    intro y hy
    replace hy := tsupport_mollifierScaled_subset hΦ hS hy
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero] at hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - x) (x - z)
    rw [show y - x + (x - z) = y - z by abel, vecEuclideanNorm_sub_comm y x] at htri
    linarith
  have hAB : A ⊆ B := by
    intro y hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
    have := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : (0 : ℝ) <
      2 / 3 * (6 * S))).mp hy
    linarith
  have hf0 : ∀ y ∉ A, f y = 0 := by
    intro y hy
    have h : x - y ∉ tsupport (mollifierScaled Φ S) := fun h => hy (hsmall y h)
    change -(S * fderiv ℝ (mollifierScaled Φ S) (x - y) (basisVec i)) = 0
    rw [fderiv_of_notMem_tsupport ℝ h]
    simp
  have hind : A.indicator f = f := by
    funext y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hf0 y hy]
  have hfmem : MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict A) := by
    have hsupp : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_euclideanClosedBall z (by positivity : (0 : ℝ) ≤ 2 / 3 * (6 * S)))
        fun y hy => by
          have hyA : y ∈ A := by
            by_contra h
            exact hy (hf0 y h)
          rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)]
          exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hyA).le
    exact (hfc.memLp_of_hasCompactSupport hsupp).mono_measure Measure.restrict_le_self
  obtain ⟨Ψ, -, hgrad, hsol⟩ := exists_ballGreen_h10_solution hd hR hθ0 hθ1 hfmem
  refine ⟨Ψ, fun ψ => ?_, Eventually.of_forall fun y => ?_⟩
  swap
  · funext k
    rw [Pi.add_apply, hgrad]
    rfl
  have h := (hsol ψ).2
  have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  have hzero : (∫ y in B, vecDot ((0 : Vec d → Vec d) y) (ψ.grad y)) = 0 := by
    simp [vecDot]
  simp only [hone] at h
  change (∫ y in B, vecDot (Ψ.grad y) (ψ.grad y)) =
    (∫ y in B, A.indicator f y * ψ.toFun y) -
      ∫ y in B, vecDot ((0 : Vec d → Vec d) y) (ψ.grad y) at h
  rw [hzero, sub_zero, hind] at h
  rw [h]
  -- integration by parts for the single nonzero component of the test field
  let V : Vec d → ℝ := fun y => S * mollifierScaled Φ S (x - y)
  have hV : ContDiff ℝ (⊤ : ℕ∞) V :=
    contDiff_const.mul ((contDiff_mollifierScaled hΦ S).comp (contDiff_const.sub contDiff_id))
  have hVs : Function.support V ⊆ {y | x - y ∈ tsupport (mollifierScaled Φ S)} :=
    fun y hy => subset_tsupport _ (right_ne_zero_of_mul hy)
  have hclosedS : IsCompact (euclideanClosedBall x S) :=
    isCompact_euclideanClosedBall x hS.le
  have hVs' : tsupport V ⊆ euclideanClosedBall x S := by
    refine closure_minimal (fun y hy => ?_) (isClosed_euclideanClosedBall _ _)
    have h' := hVs hy
    change x - y ∈ tsupport (mollifierScaled Φ S) at h'
    replace h' := tsupport_mollifierScaled_subset hΦ hS h'
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero,
      vecEuclideanNorm_sub_comm] at h'
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr h'
  have hVc : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hclosedS
      ((subset_tsupport V).trans hVs')
  have hVB : tsupport V ⊆ B := by
    intro y hy
    have h' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp (hVs' hy)
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - x) (x - z)
    rw [show y - x + (x - z) = y - z by abel] at htri
    linarith
  have hw := ψ.hasWeakGradient i V hV hVc hVB
  have hl : (∫ y in B, f y * ψ.toFun y) =
      ∫ y in B, ψ.toFun y * fderiv ℝ V y (basisVec i) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change f y * ψ.toFun y = ψ.toFun y * fderiv ℝ V y (basisVec i)
    rw [fderiv_currentTest_apply hΦ, mul_comm]
  rw [hl, hw]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ψ.grad y i * V y = ∑ k, currentTest Φ S i x y k * ψ.grad y k
  rw [Finset.sum_eq_single i]
  · simp only [currentTest, Pi.single_eq_same, V]
    ring
  · intro k _ hk
    simp only [currentTest, Pi.single_eq_of_ne hk, zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- Every weak solution `Ψ ∈ H¹₀(B_{6S}(z))` of `-Δ Ψ = ∇·V` satisfies
`F = V + ∇Ψ` almost everywhere. -/
theorem currentField_ae_eq_of_solution (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    (z : Vec d) (i : Fin d) {x : Vec d} (hx : x ∈ euclideanClosedBall z (2 * S))
    (Ψ : H10Function (euclideanBall z (6 * S)))
    (hΨ : ∀ ψ : H10Function (euclideanBall z (6 * S)),
      (∫ y in euclideanBall z (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
        -∫ y in euclideanBall z (6 * S),
          vecDot (currentTest Φ S i x y) (ψ.grad y)) :
    ∀ᵐ y ∂volumeOn (euclideanBall z (6 * S)),
      currentField Φ S z i x y = currentTest Φ S i x y + Ψ.grad y := by
  obtain ⟨Φ', hΦ', hfield⟩ := exists_current_solution hΦ hd hS z i hx
  have heq := h10_grad_ae_eq_of_forall_integral_eq (isOpen_euclideanBall _ _) Ψ Φ'
    fun ψ => (hΨ ψ).trans (hΦ' ψ).symm
  filter_upwards [heq, hfield] with y h₁ h₂
  rw [h₂, h₁]


end IsotropicDrift.Construction

end
