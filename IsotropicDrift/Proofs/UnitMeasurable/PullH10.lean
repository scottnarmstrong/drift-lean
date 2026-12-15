/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitMeasurable.Affine
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.Scaling.ZeroTrace
import PDEFoundation.Sobolev.H1.Algebra

/-!
# Pulling an `H¹₀` function on `B_s(z)` back to the unit ball (Section 13)

For `s > 0` and `v ∈ H¹₀(B_s(z))` the function `y ↦ v (z + s y)` belongs to `H¹₀(B_1(0))`, with
gradient `y ↦ s ∇v (z + s y)`.  The proof composes the amplitude-normalized transport
`Foundations.Scaling.affineH10` with the dilation `s • ·` of `H¹₀`.
-/

public section

open MeasureTheory Set PDE Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

/-- Multiplication of an `H¹₀` function by a constant. -/
theorem exists_h10_smul {V : Set (Vec d)} (c : ℝ) (v : H10Function V) :
    ∃ w : H10Function V, (∀ x, w.toH1Function.toFun x = c * v.toH1Function.toFun x) ∧
      ∀ x, w.toH1Function.grad x = c • v.toH1Function.grad x := by
  have hc : ‖c‖ₑ ≠ ∞ := by finiteness
  refine ⟨{ toH1Function := c • v.toH1Function
            approx := fun n x => c * v.approx n x
            approx_smooth := fun n => contDiff_const.mul (v.approx_smooth n)
            approx_hasCompactSupport := fun n =>
              HasCompactSupport.mul_left (f := fun _ => c) (v.approx_hasCompactSupport n)
            approx_support_subset := fun n =>
              (tsupport_mul_subset_right (f := fun _ => c) (g := v.approx n)).trans
                (v.approx_support_subset n)
            tendsto_approx := ?_
            tendsto_approx_grad := fun i => ?_ }, fun x => rfl, fun x => rfl⟩
  · have h : ∀ n, eLpNorm (fun x => c * v.approx n x - (c • v.toH1Function).toFun x) 2
        (volume.restrict V) = ‖c‖ₑ * eLpNorm (fun x => v.approx n x - v.toH1Function.toFun x) 2
        (volume.restrict V) := by
      intro n
      rw [← eLpNorm_const_smul]
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [H1Function.smul_toFun, Pi.smul_apply, smul_eq_mul, mul_sub]
    simp_rw [h]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul v.tendsto_approx (Or.inr hc)
  · have h : ∀ n, eLpNorm (fun x => fderiv ℝ (fun x => c * v.approx n x) x (basisVec i) -
        (c • v.toH1Function).grad x i) 2 (volume.restrict V) =
        ‖c‖ₑ * eLpNorm (fun x => fderiv ℝ (v.approx n) x (basisVec i) -
          v.toH1Function.grad x i) 2 (volume.restrict V) := by
      intro n
      rw [← eLpNorm_const_smul]
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      have hd : DifferentiableAt ℝ (v.approx n) x :=
        ((v.approx_smooth n).differentiable (by simp)) x
      simp only [fderiv_const_mul hd, H1Function.smul_grad, Pi.smul_apply, smul_eq_mul, mul_sub,
        smul_apply]
    simp_rw [h]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (v.tendsto_approx_grad i) (Or.inr hc)

/-- Change of the domain index of an `H¹₀` function along an equality of sets. -/
theorem exists_h10_congr_set {V V' : Set (Vec d)} (h : V = V') (v : H10Function V) :
    ∃ w : H10Function V', w.toH1Function.toFun = v.toH1Function.toFun ∧
      w.toH1Function.grad = v.toH1Function.grad := by
  subst h
  exact ⟨v, rfl, rfl⟩

private theorem affineDomain_eBall (z : Vec d) {s : ℝ} (hs : 0 < s) :
    Foundations.Scaling.affineDomain (-(s⁻¹ • z)) s⁻¹ (eBall z s) = eBall 0 1 := by
  ext y
  rw [Foundations.Scaling.mem_affineDomain_iff (inv_ne_zero hs.ne'), inv_inv]
  have hy : s • (y - -(s⁻¹ • z)) = affMap z s y := by
    rw [affMap, sub_neg_eq_add, smul_add, smul_inv_smul₀ hs.ne', add_comm]
  rw [hy, ← affMap_preimage_eBall z hs]
  rfl

/-- **Pull-back of `H¹₀` to the unit ball.** -/
theorem exists_h10_affPull (z : Vec d) {s : ℝ} (hs : 0 < s) (v : H10Function (eBall z s)) :
    ∃ w : H10Function (eBall (0 : Vec d) 1),
      (∀ y, w.toH1Function.toFun y = v.toH1Function.toFun (affMap z s y)) ∧
      ∀ y, w.toH1Function.grad y = s • v.toH1Function.grad (affMap z s y) := by
  have hr : 0 < s⁻¹ := inv_pos.2 hs
  let a := Foundations.Scaling.affineH10 v (-(s⁻¹ • z)) hr
  obtain ⟨b, hb1, hb2⟩ := exists_h10_congr_set (affineDomain_eBall z hs) a
  obtain ⟨w, hw1, hw2⟩ := exists_h10_smul s b
  refine ⟨w, fun y => ?_, fun y => ?_⟩
  · rw [hw1, hb1]
    change s * (s⁻¹ * v.toH1Function.toFun (s⁻¹⁻¹ • (y - -(s⁻¹ • z)))) = _
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, inv_inv]
    congr 1
    rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ hs.ne', add_comm]
    rfl
  · rw [hw2, hb2]
    change s • v.toH1Function.grad (s⁻¹⁻¹ • (y - -(s⁻¹ • z))) = _
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hs.ne', add_comm]
    rfl

end IsotropicDrift.Proofs.UnitMeasurable

end
