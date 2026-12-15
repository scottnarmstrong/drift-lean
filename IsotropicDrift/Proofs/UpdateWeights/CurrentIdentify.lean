/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentSolution
public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Measure.BallVolume

/-!
# Identification of the Dirichlet solution of `IsCurrentWeight`

Section 11. If `w ∈ H¹₀(B_{6S}(z₀))` with weak gradient `Dw` solves `-Δw = ∇·V` in the sense of
`IsDirichletSolution`, `V = S Φ_S(x - ·) e_i`, then `V + Dw = currentField` almost everywhere
on the ball.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE Foundations Foundations.NewtonGreen Foundations.NewtonForms Foundations.UpdateKernel

variable {d : ℕ} {Φ : Vec d → ℝ}

theorem eBall_eq_euclideanBall {c : Vec d} {r : ℝ} (hr : 0 < r) :
    eBall c r = euclideanBall c r := by
  ext y
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

theorem currentTest_eq_smul (S : ℝ) (i : Fin d) (x y : Vec d) :
    currentTest Φ S i x y = (S * mollifierScaled Φ S (x - y)) • (Pi.single i (1 : ℝ) : Vec d) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [currentTest]
  · simp [currentTest, Pi.single_eq_of_ne hk]

theorem memVectorL2_currentTest (hΦ : MollifierSpec Φ) {S : ℝ} (hS : 0 < S) (i : Fin d)
    (x : Vec d) (U : Set (Vec d)) :
    MemVectorL2On U (currentTest Φ S i x) := by
  intro k
  have hc : Continuous (fun y : Vec d => S * mollifierScaled Φ S (x - y)) :=
    continuous_const.mul ((contDiff_mollifierScaled hΦ S).continuous.comp
      (continuous_const.sub continuous_id))
  have hcs : HasCompactSupport (fun y : Vec d => S * mollifierScaled Φ S (x - y)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_euclideanClosedBall x hS.le)
      fun y hy => by
        rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le]
        by_contra hn
        refine hy ?_
        have : mollifierScaled Φ S (x - y) = 0 := by
          refine mollifierScaled_eq_zero hΦ hS ?_
          rw [vecEuclideanNorm_sub_comm]
          exact (not_le.mp hn).le
        simp [this]
  by_cases hk : k = i
  · subst hk
    have h1 : Continuous (fun y => currentTest Φ S k x y k) := by
      simpa [currentTest] using hc
    have h2 : HasCompactSupport (fun y => currentTest Φ S k x y k) := by
      simpa [currentTest] using hcs
    exact (h1.memLp_of_hasCompactSupport h2).mono_measure Measure.restrict_le_self
  · have : (fun y => currentTest Φ S i x y k) = fun _ => 0 := by
      funext y; simp [currentTest, Pi.single_eq_of_ne hk]
    rw [this]
    exact MemLp.zero

/-- **Identification.** A zero-data Dirichlet solution `(w, Dw)` of `-Δw = ∇·V` on `B_{6S}(z)` has
`Dw = ∇Ψ` almost everywhere, hence `V + Dw = currentField`. -/
theorem currentField_ae_eq_of_isDirichletSolution (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) {S : ℝ}
    (hS : 0 < S) (z : Vec d) (i : Fin d) {x : Vec d} (hx : x ∈ euclideanClosedBall z (2 * S))
    {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (hsol : IsDirichletSolution (euclideanBall z (6 * S)) (fun _ => 1)
      (currentTest Φ S i x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw) :
    ∀ᵐ y ∂(volume.restrict (euclideanBall z (6 * S))),
      currentField Φ S z i x y = currentTest Φ S i x y + Dw y := by
  have hU : IsOpen (euclideanBall z (6 * S)) := isOpen_euclideanBall _ _
  obtain ⟨-, -, -, -, hDw, -, ⟨W, hW, hWu, hWD⟩, htest⟩ := hsol
  obtain ⟨w', hw'⟩ := H1Function.memH10_of_hasSupportedSmoothApproximation W.toH1Function hW
  have hg := RoughDrift.grad_ae_eq_of_ae_eq hU W.toH1Function w'.toH1Function
    (Filter.Eventually.of_forall fun y => (congrFun hw' y).symm)
  have hD : w'.grad =ᵐ[volume.restrict (euclideanBall z (6 * S))] Dw := by
    filter_upwards [hg, hWD] with y h1 h2
    exact (h1.symm.trans (by simpa using h2))
  have hVL2 := memVectorL2_currentTest hΦ hS i x (euclideanBall z (6 * S))
  have hweak : ∀ ψ : H10Function (euclideanBall z (6 * S)),
      (∫ y in euclideanBall z (6 * S), vecDot (w'.grad y) (ψ.grad y)) =
        -∫ y in euclideanBall z (6 * S), vecDot (currentTest Φ S i x y) (ψ.grad y) := by
    intro ψ
    obtain ⟨-, -, he⟩ := htest ψ
    have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
    have h1 := integrableOn_vecDot_of_memVectorL2On hDw ψ.toH1Function.gradMemL2
    have h2 := integrableOn_vecDot_of_memVectorL2On hVL2 ψ.toH1Function.gradMemL2
    simp only [hone, zero_mul, integral_zero] at he
    have hsum : (∫ y in euclideanBall z (6 * S), vecDot (Dw y) (ψ.grad y)) +
        ∫ y in euclideanBall z (6 * S), vecDot (currentTest Φ S i x y) (ψ.grad y) = 0 := by
      rw [← integral_add h1 h2, ← he]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hww : (∫ y in euclideanBall z (6 * S), vecDot (w'.grad y) (ψ.grad y)) =
        ∫ y in euclideanBall z (6 * S), vecDot (Dw y) (ψ.grad y) := by
      refine integral_congr_ae ?_
      filter_upwards [hD] with y hy
      rw [hy]
    linarith
  have hfield := currentField_ae_eq_of_solution hΦ hd hS z i hx w' hweak
  filter_upwards [hfield, hD] with y h1 h2
  rw [h1, h2]

end IsotropicDrift.Construction

end
