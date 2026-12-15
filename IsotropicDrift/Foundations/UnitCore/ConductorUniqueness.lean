/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# Uniqueness of the conductor solution

The potential of Section 13, is independent of its cutoff lift.
The difference of two solutions is an admissible zero-trace test vanishing
on the conductor.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

/-- The conductor equation in Section 13, determines both the
potential and its weak gradient almost everywhere. -/
theorem conductor_potential_ae_eq {d : ℕ} (hd : 3 ≤ d) {B G : Set (Vec d)}
    (hB : IsOpen B) {a : CoeffField d} {κ M : ℝ} (hκ : 0 < κ)
    (ha : IsBoundedCoercive a B κ M) (p q : H10Function B)
    (hp : ∀ᵐ x ∂volumeOn G, p x = 1) (hq : ∀ᵐ x ∂volumeOn G, q x = 1)
    (hpEq : ∀ v : H10Function B, (∀ᵐ x ∂volumeOn G, v x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) (p.grad x)) (v.grad x) = 0)
    (hqEq : ∀ v : H10Function B, (∀ᵐ x ∂volumeOn G, v x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) (q.grad x)) (v.grad x) = 0) :
    p.toFun =ᵐ[volumeOn B] q.toFun ∧ p.grad =ᵐ[volumeOn B] q.grad := by
  let w := h10Sub p q
  have hw : ∀ᵐ x ∂volumeOn G, w x = 0 := by
    filter_upwards [hp, hq] with x hx hy
    change p x - q x = 0
    rw [hx, hy, sub_self]
  have hi (v : H10Function B) := integrableOn_vecDot_of_memVectorL2On
    (ha.memVectorL2On_matVecMul v.gradMemL2) w.gradMemL2
  have he (x : Vec d) : vecDot (matVecMul (a x) (w.grad x)) (w.grad x) =
      vecDot (matVecMul (a x) (p.grad x)) (w.grad x) -
        vecDot (matVecMul (a x) (q.grad x)) (w.grad x) := by
    change vecDot ((a x).mulVec (p.grad x - q.grad x)) (w.grad x) = _
    rw [Matrix.mulVec_sub]
    simp only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
  have hzero : (∫ x in B, vecDot (matVecMul (a x) (w.grad x)) (w.grad x)) = 0 := by
    simp_rw [he]
    rw [integral_sub (hi p) (hi q), hpEq w hw, hqEq w hw, sub_zero]
  have henergy : κ * ‖w.gradMemL2.toHilbertVectorLp‖ ^ 2 ≤ 0 := by
    rw [← hzero, ← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp w.gradMemL2,
      ← integral_const_mul]
    refine integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On w.gradMemL2).const_mul κ)
      (hi w) ?_
    filter_upwards [ha.coercive] with x hx
    rw [vecDot_comm (matVecMul (a x) (w.grad x))]
    exact hx _
  have hn : ‖w.gradMemL2.toHilbertVectorLp‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge henergy) (mul_pos hκ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))))
  have hpq : p.toFun =ᵐ[volumeOn B] q.toFun := by
    filter_upwards [ae_eq_zero_of_grad_norm_zero hd w hn] with x hx
    exact sub_eq_zero.mp hx
  exact ⟨hpq, grad_ae_eq_of_ae_eq hB p.toH1Function q.toH1Function hpq⟩

end IsotropicDrift.Foundations.UnitCore
