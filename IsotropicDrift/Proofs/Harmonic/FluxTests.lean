/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.WeakTesting
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.ClassicalLaplacian
import PDEFoundation.Analysis.LocalDivergenceIBP
import PDEFoundation.PDE.HarmonicMeanValueLocal

/-!
# The two test equations of the energy estimate

The flux of `h` and the gradient of the harmonic `g` annihilate the squared-cutoff tests
(Section 8). The test for `g` is taken on a ball on which `∇g` is bounded.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A weak flux equation tested with a squared Lipschitz cutoff times an `H¹` function. -/
theorem harmonic_flux_test_h {Ω : Set (Vec d)} (hΩ : IsOpen Ω) {J : Vec d → Vec d}
    (hJ : GradMemL2On Ω J)
    (hweak : ∀ ψ : H10Function Ω, ∫ y in Ω, vecDot (J y) (ψ.grad y) = 0)
    (w : H1Function Ω) {L : ℝ} {ξ : Vec d → ℝ} (hξ : EucLip L ξ) (hL : 0 ≤ L)
    (hξb : ∀ x, |ξ x| ≤ 1) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ Ω) :
    ∫ y in Ω, vecDot (J y) (ξ y ^ 2 • w.grad y +
      (2 * ξ y * w.toFun y) • classicalGradient ξ y) = 0 :=
  Foundations.HarnackCore.flux_test_sq hΩ hJ
    (fun φ => hweak (H10Function.ofContDiff hΩ φ.contDiff φ.hasCompactSupport φ.tsupport_subset))
    w hξ hL hξb hξc hξU

/-- The same for the gradient of a function that is harmonic on an open set. -/
theorem harmonic_flux_test_g {U : Set (Vec d)} (hU : IsOpen U) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hh : ∀ y ∈ U, euclideanCoordLaplacian g y = 0)
    (hF : GradMemL2On U (classicalGradient g))
    (w : H1Function U) {L : ℝ} {ξ : Vec d → ℝ} (hξ : EucLip L ξ) (hL : 0 ≤ L)
    (hξb : ∀ x, |ξ x| ≤ 1) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) :
    ∫ y in U, vecDot (classicalGradient g y) (ξ y ^ 2 • w.grad y +
      (2 * ξ y * w.toFun y) • classicalGradient ξ y) = 0 := by
  refine Foundations.HarnackCore.flux_test_sq hU hF ?_ w hξ hL hξb hξc hξU
  intro φ
  have hJ : ∀ i, ContDiffOn ℝ 1 (fun x => classicalGradient g x i) U := fun i =>
    ((contDiffOn_euclideanCoordDeriv_and_harmonic hU hg hh i).1).of_le (by simp)
  rw [integral_vecDot_weakTestFunction_grad_eq_neg_integral_divergence_mul hU
    (classicalGradient g) hJ φ]
  have hz : ∀ x ∈ U, (∑ i : Fin d, classicalGradient (fun y => classicalGradient g y i) x i) *
      φ x = 0 := by
    intro x hx
    have : (∑ i : Fin d, classicalGradient (fun y => classicalGradient g y i) x i) =
        euclideanCoordLaplacian g x := rfl
    rw [this, hh x hx, zero_mul]
  rw [setIntegral_congr_fun hU.measurableSet hz]
  simp

end IsotropicDrift.Construction

end
