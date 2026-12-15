/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
public import IsotropicDrift.Foundations.PoincareForms.ZeroTrace
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceProof

/-! # The Sobolev inequality in the paper's forms

`‖v‖_{L^{2d/(d-2)}(U)} ≤ C(d) ‖∇v‖_{L²(U)}` for `v ∈ H¹₀(U)` on an arbitrary open
set, on the whole space for `H¹`, and for `H¹(U)` functions vanishing outside a
compact subset of `U` (used at Section 6 and Section 9).

All three wrap `PDE.SobolevWholeSpaceProof.result` (the proof of
`PDE.exists_sobolev_constant`) at `p = 2`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal

/-- The three Sobolev inequalities with one dimensional constant. -/
theorem exists_sobolev_two (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (U : Set (Vec d)), IsOpen U → ∀ u : H10Function U,
        eLpNorm u.toH1Function.toFun (ENNReal.ofReal (sobolevConjugate d 2)) (volume.restrict U) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x => vecEuclideanNorm (u.toH1Function.grad x)) 2 (volume.restrict U)) ∧
      (∀ u : H1Function (univ : Set (Vec d)),
        eLpNorm u.toFun (ENNReal.ofReal (sobolevConjugate d 2)) volume ≤
          ENNReal.ofReal C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 volume) ∧
      (∀ (U K : Set (Vec d)), IsOpen U → IsCompact K → K ⊆ U → ∀ u : H1Function U,
        (∀ x ∈ U, x ∉ K → u.toFun x = 0) →
        eLpNorm u.toFun (ENNReal.ofReal (sobolevConjugate d 2)) (volume.restrict U) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volume.restrict U)) := by
  obtain ⟨C, hC, h⟩ := SobolevWholeSpaceProof.result d (by omega)
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have h2 := h 2 one_le_two hd'
  have hK : 0 < C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) :=
    mul_pos hC (div_pos (mul_pos two_pos (by linarith)) (sub_pos.mpr hd'))
  refine ⟨_, hK, ?_, ?_, ?_⟩
  · intro U hU u
    have := h2.2 U hU (toW1pTwo u.toH1Function) (hasSupportedSmoothApproximation_toW1pTwo u)
    simpa only [toW1pTwo_toFun, toW1pTwo_grad, ENNReal.ofReal_ofNat, volumeOn] using this
  · intro u
    have := h2.1 (toW1pTwo u)
    simpa only [toW1pTwo_toFun, toW1pTwo_grad, ENNReal.ofReal_ofNat] using this
  · intro U K hU hKc hKU u h0
    obtain ⟨w, hw, heq, hgrad⟩ := exists_supportedSmoothApproximation_of_eqOn_zero_compl
      one_le_two hU hKc hKU (toW1pTwo u) h0
    have := h2.2 U hU w hw
    have hval : w.toFun =ᵐ[volume.restrict U] u.toFun :=
      (ae_restrict_iff' hU.measurableSet).mpr (ae_of_all _ fun x hx => heq hx)
    have hg : (fun x => vecEuclideanNorm (w.grad x)) =ᵐ[volume.restrict U]
        fun x => vecEuclideanNorm (u.grad x) :=
      hgrad.mono fun x hx => congrArg vecEuclideanNorm hx
    change eLpNorm w.toFun _ (volume.restrict U) ≤
      _ * eLpNorm (fun x => vecEuclideanNorm (w.grad x)) _ (volume.restrict U) at this
    rw [eLpNorm_congr_ae hval, eLpNorm_congr_ae hg] at this
    simpa only [ENNReal.ofReal_ofNat] using this

/-- The exponent `2d/(d-2)` of the paper. -/
theorem sobolevConjugate_two (d : ℕ) :
    sobolevConjugate d 2 = 2 * (d : ℝ) / ((d : ℝ) - 2) := by
  rw [sobolevConjugate, mul_comm]

end IsotropicDrift.Foundations.PoincareForms

end
