/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import IsotropicDrift.Proofs.UnitB.HarnackBridge
import IsotropicDrift.Proofs.UnitB.HarnackSkew
import IsotropicDrift.Proofs.UnitB.HarnackAlg

/-!
# Dividing the equation by `b` and removing a constant skew matrix

If `v ∈ H¹(U)` solves `-div (aᵀ ∇v + v D) = 0` and `k ᵀ = -k`, then it also solves the equation with
coefficient `a' = c a - k` and drift `c D`, where `c = 1 / b` (Section 13).
-/

public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem harnack_vecDot_smul_left' (c : ℝ) (x y : Vec d) : vecDot (c • x) y = c * vecDot x y := by
  simp [vecDot, Finset.mul_sum, mul_assoc]

theorem harnack_matVecMul_add' (A B : Mat d) (ξ : Vec d) :
    matVecMul (A + B) ξ = matVecMul A ξ + matVecMul B ξ := by
  funext i
  simp [matVecMul, add_mul, Finset.sum_add_distrib]

theorem harnack_solution_rescale_skew {U : Set (Vec d)} {a : CoeffField d} {D : Vec d → Vec d}
    {v : H1Function U} {k : Mat d} (hk : k.transpose = -k) (c : ℝ)
    (hsol : IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) U v 0
      (fun w => v w • D w)) :
    IsWeakDivergenceFormSolutionOn (fun w => (c • a w - k).transpose) U v 0
      (fun w => v w • (c • D w)) := by
  intro φ
  obtain ⟨⟨hf, hs, hF⟩, he⟩ := hsol φ
  obtain ⟨hk1, hk2⟩ := harnack_skew_flux_zero hk v φ
  have hT : ∀ w, (c • a w - k).transpose = c • (a w).transpose + k := fun w => by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hk]; abel
  have hflux : (fun x => vecDot (matVecMul (c • a x - k).transpose (v.grad x)) (φ.grad x)) =
      fun x => c * vecDot (matVecMul (a x).transpose (v.grad x)) (φ.grad x) +
        vecDot (matVecMul k (v.grad x)) (φ.grad x) := by
    funext x
    rw [hT, harnack_matVecMul_add', harnack_matVecMul_smul', harnack_vecDot_add_left', harnack_vecDot_smul_left']
  have hforce : (fun x => vecDot (v x • (c • D x)) (φ.grad x)) =
      fun x => c * vecDot (v x • D x) (φ.grad x) := by
    funext x
    rw [smul_comm, harnack_vecDot_smul_left']
  refine ⟨⟨?_, hs, ?_⟩, ?_⟩
  · simp only [hflux]
    exact (hf.const_mul c).add hk1
  · simp only [hforce]
    exact hF.const_mul c
  · simp only [hflux, hforce]
    rw [integral_add (hf.const_mul c) hk1, integral_const_mul, hk2, integral_const_mul]
    have := he
    simp only [Pi.zero_apply, zero_mul, integral_zero] at this ⊢
    rw [add_zero, this]
    ring

end IsotropicDrift.Construction

end
