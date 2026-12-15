/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.Ch4.SqTest
public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.PDE.WeakDivergenceForm

/-!
# Sobolev tests for the adjoint flux

The extension of smooth testing and the cutoff-square product rule in
Section 9 of an earlier version.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter Set

namespace IsotropicDrift.Foundations.HarnackCore

variable {d : ℕ} {U : Set (Vec d)} {F : Vec d → Vec d}

private theorem flux_test_h10 (hF : MemVectorL2On U F)
    (hsol : ∀ φ : WeakTestFunction U, ∫ x in U, vecDot (F x) (φ.grad x) = 0)
    (v : H10Function U) :
    ∫ x in U, vecDot (F x) (v.grad x) = 0 := by
  let φ (n : ℕ) : WeakTestFunction U :=
    ⟨v.approx n, v.approx_smooth n, v.approx_hasCompactSupport n, v.approx_support_subset n⟩
  have hlim := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm hF
    (fun n => (φ n).grad_memVectorL2On) v.gradMemL2 v.tendsto_approx_grad
  rw [show (fun n => ∫ x in U, vecDot (F x) ((φ n).grad x)) =
    (fun _ : ℕ => 0) from funext fun n => hsol (φ n)] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A compact Lipschitz cutoff squared times an (H¹) function is an admissible test,
with its usual weak gradient, in Section 9 of an earlier version. -/
theorem flux_test_sq (hU : IsOpen U) (hF : MemVectorL2On U F)
    (hsol : ∀ φ : WeakTestFunction U, ∫ x in U, vecDot (F x) (φ.grad x) = 0)
    (v : H1Function U) {L : ℝ} {ξ : Vec d → ℝ}
    (hξ : EucLip L ξ) (hL : 0 ≤ L) (hξb : ∀ x, |ξ x| ≤ 1)
    (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) :
    ∫ x in U, vecDot (F x)
      ((ξ x ^ 2) • v.grad x + (2 * ξ x * v.toFun x) • classicalGradient ξ x) = 0 := by
  let w := mulLipH10 hU v (eucLip_sq hξ hξb) (by positivity)
    (abs_sq_le hξb) (hasCompactSupport_sq' hξc) (tsupport_sq_subset' hξU)
  have htest := flux_test_h10 hF hsol w
  refine (integral_congr_ae ?_).trans htest
  filter_upwards [ae_restrict_of_ae (classicalGradient_sq_ae hξ hL)] with x hx
  congr 1
  change (ξ x ^ 2) • v.grad x + (2 * ξ x * v.toFun x) • classicalGradient ξ x =
    (ξ x ^ 2) • v.grad x + v.toFun x • classicalGradient (fun y => ξ y ^ 2) x
  rw [hx, smul_smul, mul_comm (v.toFun x)]

end IsotropicDrift.Foundations.HarnackCore

end
