/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.Defs

/-! # Algebra of the change-of-gauge identities

These identities use the product-rule formulas for the density and
the entries of the skew field.
-/

public section

namespace IsotropicDrift.Foundations

open PDE

/-- The coefficient identity for a change of gauge. -/
theorem gaugedCoeff_change_at {d : ℕ} {x : Vec d} {a : Vec d → Mat d}
    {ρp ρm χ : Vec d → ℝ} {hp hm : Vec d → Mat d}
    (hρ : ρp x = χ x * ρm x) :
    gaugedCoeff a ρp hp x =
      χ x • gaugedCoeff a ρm hm x - (hp x - χ x • hm x) := by
  ext i j
  simp only [gaugedCoeff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hρ]
  ring

/-- The drift identity for a change of gauge, at a point where the two
weak product rules hold. -/
theorem gaugedDrift_change_at {d : ℕ} {x : Vec d} {a hm : Vec d → Mat d}
    {bp bm Dρp Dρm Dχ : Vec d → Vec d} {ρp ρm χ : Vec d → ℝ}
    {Dhp Dhm Dj : Fin d → Fin d → Vec d → Vec d}
    (hρ : ρp x = χ x * ρm x)
    (hDρ : ∀ i, Dρp x i = χ x * Dρm x i + ρm x * Dχ x i)
    (hDh : ∀ i j, Dhp i j x i = Dj i j x i + χ x * Dhm i j x i + hm x i j * Dχ x i) :
    ∀ j, matVecMul (gaugedCoeff a ρm hm x).transpose (Dχ x) j - (∑ i, Dj i j x i) =
      gaugedDrift a bp ρp Dρp Dhp x j - χ x * gaugedDrift a bm ρm Dρm Dhm x j -
        ρp x * (bp x j - bm x j) := by
  intro j
  simp only [gaugedCoeff, gaugedDrift, matVecMul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hρ, hDρ, hDh, mul_add, mul_sub,
    sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, mul_left_comm (a x _ _)]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end IsotropicDrift.Foundations
