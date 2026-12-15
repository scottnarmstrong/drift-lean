/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# Stage 3 of the comparison: the integrand algebra (Section 11)

With `Ṽ + ∇Ψ⁰ = F + Σ_W [π_W (∇u_W - p_W) + t_W ∇π_W] + ℛ₀` (`e.upd.expand`) and
`∇Ψ_# = ∇Ψ⁰ + e`, the integrand of the energy identity is

`A(Ṽ + ∇Ψ_#) - σ F = Σ_W π_W (A ∇u_W - σ p_W) + (A - σ Id)(F - Σ_W π_W p_W)
  + A(Σ_W t_W ∇π_W + ℛ₀ + e)`.

This is pure linear algebra, proved pointwise for a finite family of cells.
-/

public section

open PDE

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

theorem stage3_matVecMul_sum {ι : Type*} (s : Finset ι) (A : Mat d) (f : ι → Vec d) :
    matVecMul A (∑ i ∈ s, f i) = ∑ i ∈ s, matVecMul A (f i) := by
  funext j
  simp only [matVecMul, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem stage3_matVecMul_add (A : Mat d) (x y : Vec d) :
    matVecMul A (x + y) = matVecMul A x + matVecMul A y := by
  funext j
  simp [matVecMul, mul_add, Finset.sum_add_distrib]

theorem stage3_matVecMul_smul (A : Mat d) (c : ℝ) (x : Vec d) :
    matVecMul A (c • x) = c • matVecMul A x := by
  funext j
  simp [matVecMul, Finset.mul_sum, mul_left_comm]

theorem stage3_matVecMul_sub (A : Mat d) (x y : Vec d) :
    matVecMul A (x - y) = matVecMul A x - matVecMul A y := by
  funext j
  simp [matVecMul, mul_sub, Finset.sum_sub_distrib]

theorem stage3_matVecMul_one (x : Vec d) : matVecMul (1 : Mat d) x = x := by
  funext j
  simp [matVecMul, Matrix.one_apply]

theorem stage3_vecDot_add_left (x y z : Vec d) : vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem stage3_vecDot_sub_left (x y z : Vec d) : vecDot (x - y) z = vecDot x z - vecDot y z := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem stage3_vecDot_smul_left (c : ℝ) (x z : Vec d) : vecDot (c • x) z = c * vecDot x z := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem stage3_vecDot_add_right (x y z : Vec d) : vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem stage3_vecDot_sub_right (x y z : Vec d) : vecDot x (y - z) = vecDot x y - vecDot x z := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem stage3_vecDot_smul_right (c : ℝ) (x z : Vec d) : vecDot x (c • z) = c * vecDot x z := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem stage3_vecDot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec d) (z : Vec d) :
    vecDot (∑ i ∈ s, f i) z = ∑ i ∈ s, vecDot (f i) z := by
  simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem stage3_vecDot_zero_left (z : Vec d) : vecDot (0 : Vec d) z = 0 := by
  simp [vecDot]

theorem stage3_vecDot_zero_right (z : Vec d) : vecDot z (0 : Vec d) = 0 := by
  simp [vecDot]

/-- The integrand of the Stage 3 energy identity, pointwise. -/
theorem stage3_integrand {ι : Type*} (s : Finset ι) (A : Mat d) (σ : ℝ)
    (π : ι → ℝ) (Du p dπ : ι → Vec d) (t : ι → ℝ)
    (Vt DΨ0 DΨs F R0 e : Vec d)
    (hexp : Vt + DΨ0 = F + ∑ k ∈ s, (π k • (Du k - p k) + t k • dπ k) + R0)
    (hs : DΨs = DΨ0 + e) :
    matVecMul A (Vt + DΨs) - σ • F =
      ∑ k ∈ s, π k • (matVecMul A (Du k) - σ • p k) +
      (matVecMul A (F - ∑ k ∈ s, π k • p k) - σ • (F - ∑ k ∈ s, π k • p k)) +
      matVecMul A (∑ k ∈ s, t k • dπ k + R0 + e) := by
  have h1 : Vt + DΨs = F + ∑ k ∈ s, π k • (Du k - p k) + (∑ k ∈ s, t k • dπ k + R0 + e) := by
    rw [hs, ← add_assoc, hexp, Finset.sum_add_distrib]
    abel
  rw [h1, stage3_matVecMul_add, stage3_matVecMul_add, stage3_matVecMul_sum, stage3_matVecMul_sub, stage3_matVecMul_sum]
  simp only [stage3_matVecMul_smul, stage3_matVecMul_sub, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [show ∑ x ∈ s, σ • π x • p x = ∑ x ∈ s, π x • σ • p x from
    Finset.sum_congr rfl fun x _ => smul_comm _ _ _]
  abel

end IsotropicDrift.UpdateStage3
