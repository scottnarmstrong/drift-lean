/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The scalar part of the flux test

The affine error pairs with the divergence of a zero-trace vector test.
The dimension factor is the Euclidean bound for the trace
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {S : Set (Vec d)}

private theorem integral_partial_mul_h10 (u : H1Function S) (v : H10Function S) (i : Fin d) :
    (∫ x in S, u.grad x i * v.toFun x) = -(∫ x in S, u.toFun x * v.grad x i) := by
  let A (n : ℕ) (x : Vec d) := fderiv ℝ (v.approx n) x (basisVec i)
  have hAm (n : ℕ) : MemLp (A n) 2 (volume.restrict S) :=
    ((((v.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((v.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict S
  have hvm (n : ℕ) : MemLp (v.approx n) 2 (volume.restrict S) :=
    (((v.approx_smooth n).continuous).memLp_of_hasCompactSupport (v.approx_hasCompactSupport n)).restrict S
  have hL := tendsto_setIntegral_mul_of_tendsto_eLpNorm
    (U := S) (u.gradMemL2 i) hvm v.memL2 v.tendsto_approx
  have hR := tendsto_setIntegral_mul_of_tendsto_eLpNorm
    (U := S) u.memL2 hAm (v.gradMemL2 i) (v.tendsto_approx_grad i)
  have he (n : ℕ) : (∫ x in S, u.toFun x * A n x) = -(∫ x in S, u.grad x i * v.approx n x) :=
    u.hasWeakPartialDerivOn i (v.approx n) (v.approx_smooth n) (v.approx_hasCompactSupport n)
      (v.approx_support_subset n)
  have hL' := hL.neg
  simp_rw [← he] at hL'
  exact neg_eq_iff_eq_neg.mp (tendsto_nhds_unique hL' hR)

/-- Integration by parts in the inner cube in Section 11, bounded by the
unnormalized scalar (L^2) error and the full vector-test gradient. -/
theorem abs_setIntegral_gradient_zeroTrace_test_le (u : H1Function S) (t : Fin d → H10Function S) :
    |∫ x in S, vecDot (u.grad x) (fun i => (t i).toFun x)| ≤
      Real.sqrt d * Real.sqrt (∫ x in S, u.toFun x ^ 2) *
        Real.sqrt (∑ i, ∫ x in S, vecNormSq ((t i).grad x)) := by
  let a := fun x (_ : Fin d) => u.toFun x
  let b := fun x (i : Fin d) => (t i).grad x i
  have ha : MemVectorL2On S a := fun _ => u.memL2
  have hb : MemVectorL2On S b := fun i => (t i).gradMemL2 i
  have ht : (∫ x in S, vecDot (u.grad x) (fun i => (t i).toFun x)) =
      -(∫ x in S, vecDot (a x) (b x)) := by
    simp only [vecDot, a, b]
    rw [integral_finsetSum _ (fun i _ => integrableOn_mul_of_memL2On (u.gradMemL2 i) (t i).memL2),
      integral_finsetSum _ (fun i _ => integrableOn_mul_of_memL2On u.memL2 ((t i).gradMemL2 i)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => integral_partial_mul_h10 u (t i) i
  have hA : (∫ x in S, vecNormSq (a x)) = (d : ℝ) * (∫ x in S, u.toFun x ^ 2) := by
    simp only [vecNormSq_eq_sum_sq, a, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, integral_const_mul]
  have hB : (∫ x in S, vecNormSq (b x)) ≤ ∑ i, ∫ x in S, vecNormSq ((t i).grad x) := by
    simp only [vecNormSq_eq_sum_sq]
    rw [integral_finsetSum _ (fun i _ => (hb i).integrable_sq)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_finsetSum _ (fun j _ => ((t i).gradMemL2 j).integrable_sq)]
    exact Finset.single_le_sum (fun j _ => integral_nonneg fun x => sq_nonneg ((t i).grad x j))
      (Finset.mem_univ i)
  rw [ht, abs_neg]
  refine (abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul ha hb).trans ?_
  rw [hA, Real.sqrt_mul (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity)

end IsotropicDrift.Foundations.ConstitutiveCore
