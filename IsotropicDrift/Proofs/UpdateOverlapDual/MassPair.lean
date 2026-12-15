/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Foundations.NewtonForms.TestPairs
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The test pair `(φ 1_{V₂}/|V₂|, 0)` of the duality paragraph

Section 11: for `φ ∈ L^{2d}(V₂)` vanishing on `H(3.6)` with
`‖φ‖_{L̲^{2d}(V₂)} ≤ 1` and a centre `z` with `|z - z₀| ≤ 2.1 S`, the pair
`(a, 𝐕) = (φ 1_{V₂}/|V₂|, 0)` is a test pair on `U = B_{6S}(z)` (Green bounds, the `W^{2,2d}`
estimate and Morrey's inequality), with `p_W = ⨍_{3W/2} F` the Green average of `φ`.
The Dirichlet solution `Ψ̄` of `-σ ΔΨ̄ = a` and the bounds of `F = ∇Ψ̄` are those of
`Foundations/NewtonForms/TestPairs.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE Foundations.NewtonForms

variable {d : ℕ}

/-- A weak solution `Ψ ∈ H¹₀(B)` of `-σ ΔΨ = s` with `s ∈ L²(B)` is a `Dirichlet solution` of
the relation of `d.update` for the coefficient `σ Id`, the flux `0` and the source `s`. -/
theorem isDirichletSolution_of_h10 {B : Set (Vec d)} {σ : ℝ} {s : Vec d → ℝ}
    (hs : MemLp s 2 (volume.restrict B)) (Ψ : H10Function B)
    (h : ∀ ψ : H10Function B, σ * (∫ y in B, vecDot (Ψ.grad y) (ψ.grad y)) =
      ∫ y in B, s y * ψ.toFun y) :
    IsDirichletSolution B (fun _ => σ • (1 : Mat d)) (fun _ => σ • (0 : Vec d)) s
      (fun _ => 0) (fun _ => 0) Ψ.toFun Ψ.grad := by
  have h0 : HasWeakGradientOn B (fun _ : Vec d => (0 : ℝ)) (fun _ => (0 : Vec d)) := by
    convert HasWeakGradientOn.of_contDiff (U := B) (f := fun _ : Vec d => (0 : ℝ))
      contDiff_const using 1
    funext x i
    simp only [fderiv_const_apply, zero_apply, Pi.zero_apply]
  refine ⟨MemLp.zero, fun _ => MemLp.zero, h0, Ψ.memL2, fun i => Ψ.gradMemL2 i,
    Ψ.hasWeakGradient, ?_, fun φ => ?_⟩
  · refine ⟨Ψ.toH1Function.toW1pFunction, Ψ.hasSupportedSmoothApproximation, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => by simp
    · exact Filter.Eventually.of_forall fun x => by simp
  · have hI : IntegrableOn (fun x => vecDot (σ • Ψ.grad x) (φ.grad x)) B := by
      have := integrableOn_vecDot_of_memVectorL2On Ψ.toH1Function.gradMemL2
        φ.toH1Function.gradMemL2
      refine (this.const_mul σ).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hsI : IntegrableOn (fun x => s x * φ x) B :=
      integrableOn_mul_of_memL2On hs φ.toH1Function.memL2
    have e1 : ∀ x, matVecMul (σ • (1 : Mat d)) (Ψ.grad x) + σ • (0 : Vec d) = σ • Ψ.grad x := by
      intro x
      ext i
      simp [matVecMul, Matrix.one_apply]
    simp only [e1]
    refine ⟨hI, hsI, ?_⟩
    rw [← h φ]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [vecDot, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end IsotropicDrift.UpdateOverlapDual

end
