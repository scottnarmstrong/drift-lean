/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Testing the drift equation with the squared cutoff

The paper, Section 15.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem vecDot_smul_right (v w : Vec d) (a : ℝ) :
    vecDot v (a • w) = a * vecDot v w := by
  change v ⬝ᵥ (a • w) = a * (v ⬝ᵥ w)
  rw [dotProduct_smul, smul_eq_mul]

/-- Testing with ψ²z gives the weighted energy identity behind
Section 15. The source in this identity is the complete source of
the difference equation at Section 15. -/
theorem cutoff_squared_energy_identity (hU : IsOpen U)
    {c : Vec d → Mat d} {b : Vec d → Vec d} {κ M : ℝ}
    (hc : RoughDrift.IsBoundedCoercive c U κ M)
    {S : Vec d → ℝ} (z : H10Function U) (hz : IsWeakSolution U c b S z.toH1Function)
    {ψ : Vec d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hψ : EucLip L ψ)
    (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    (∫ x in U, ψ x ^ 2 * vecDot (z.grad x) (matVecMul (symmPart (c x)) (z.grad x))) =
      (∫ x in U, S x * (ψ x ^ 2 * z.toFun x)) -
      (∫ x in U, vecDot (b x) (z.grad x) * (ψ x ^ 2 * z.toFun x)) -
      2 * ∫ x in U, (ψ x * z.toFun x) *
        vecDot (matVecMul (c x) (z.grad x)) (classicalGradient ψ x) := by
  have hM (x : Vec d) : |ψ x| ≤ 1 := (abs_of_nonneg (hRange x).1).trans_le (hRange x).2
  let w := mulLipOfH10 hU z hψ hL hM
  let t := mulLipOfH10 hU w hψ hL hM
  have ht : t.toFun = fun x => ψ x ^ 2 * z.toFun x := by
    funext x
    change ψ x * (ψ x * z.toFun x) = _
    rw [pow_two, mul_assoc]
  have htD (x : Vec d) :
      t.grad x = (ψ x ^ 2) • z.grad x + (2 * ψ x * z.toFun x) • classicalGradient ψ x := by
    funext i
    change ψ x * (ψ x * z.grad x i + z.toFun x * classicalGradient ψ x i) +
      (ψ x * z.toFun x) * classicalGradient ψ x i = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let A : Vec d → Vec d := fun x => (ψ x ^ 2) • z.grad x
  let B : Vec d → Vec d := fun x => (2 * ψ x * z.toFun x) • classicalGradient ψ x
  have hψ2 : MemLp (fun x => ψ x ^ 2) ⊤ (volume.restrict U) := by
    apply memLp_top_of_bound ((hψ.continuous hL).pow 2).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖ψ x ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hRange x).1 (hRange x).2 2).trans_eq (one_pow _)
  have hA : MemVectorL2On U A := fun i => hψ2.fun_mul (z.toH1Function.gradMemL2 i)
  have hB : MemVectorL2On U B := by
    intro i
    refine ((t.toH1Function.gradMemL2 i).sub (hA i)).ae_eq ?_
    exact Filter.Eventually.of_forall fun x => by
      change t.grad x i - A x i = B x i
      rw [htD, Pi.add_apply, add_sub_cancel_left]
  let q := fun x => matVecMul (c x) (z.grad x)
  have hq := hc.memVectorL2On_matVecMul z.toH1Function.gradMemL2
  have hAInt := integrableOn_vecDot_of_memVectorL2On hq hA
  have hBInt := integrableOn_vecDot_of_memVectorL2On hq hB
  have heq := (hz t).2.2.2
  have hsplit : (∫ x in U, vecDot (q x) (t.grad x)) =
      (∫ x in U, vecDot (q x) (A x)) + ∫ x in U, vecDot (q x) (B x) := by
    rw [← integral_add hAInt hBInt]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change q x ⬝ᵥ t.grad x = q x ⬝ᵥ A x + q x ⬝ᵥ B x
      rw [htD, dotProduct_add]
  rw [ht, hsplit] at heq
  have hAeq : (∫ x in U, vecDot (q x) (A x)) =
      ∫ x in U, ψ x ^ 2 * vecDot (z.grad x) (matVecMul (symmPart (c x)) (z.grad x)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change vecDot (q x) ((ψ x ^ 2) • z.grad x) =
        ψ x ^ 2 * vecDot (z.grad x) (matVecMul (symmPart (c x)) (z.grad x))
      rw [vecDot_smul_right, vecDot_comm (q x), vecDot_symmPart_matVecMul]
  have hBeq : (∫ x in U, vecDot (q x) (B x)) =
      2 * ∫ x in U, (ψ x * z.toFun x) * vecDot (q x) (classicalGradient ψ x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change vecDot (q x) ((2 * ψ x * z.toFun x) • classicalGradient ψ x) =
        2 * (ψ x * z.toFun x * vecDot (q x) (classicalGradient ψ x))
      rw [vecDot_smul_right, ← mul_assoc, ← mul_assoc]
  rw [hAeq, hBeq] at heq
  linarith only [heq]

end IsotropicDrift.Foundations.DirichletCore
