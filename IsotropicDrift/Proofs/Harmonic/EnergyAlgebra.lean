/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise identities and Young's inequality for the energy estimate -/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem dot_add_l (x y z : Vec d) : vecDot (x + y) z = vecDot x z + vecDot y z := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_sub_l (x y z : Vec d) : vecDot (x - y) z = vecDot x z - vecDot y z := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dot_add_r (x y z : Vec d) : vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul_r (x y : Vec d) (c : ℝ) : vecDot x (c • y) = c * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exterior part of the subtraction of the two test equations in
Section 8. The fill has the same value and gradient as the original
solution at the point. -/
theorem harmonic_energy_off_identity (p q J r t : Vec d) (χ u g v : ℝ) :
    vecDot J (χ ^ 2 • (p - r) + (2 * χ * (u - v)) • t) -
      vecDot q (χ ^ 2 • (p - r) + (2 * χ * (u - v)) • t) =
    χ ^ 2 * vecNormSq (p - q) + χ ^ 2 * vecDot (J - p) (p - q) +
      vecDot (J - q) (χ ^ 2 • (q - r) + (2 * χ * (g - v)) • t) +
      (2 * χ * (u - g)) * vecDot (J - q) t := by
  have hp : p - r = (p - q) + (q - r) := by abel
  rw [hp]
  simp only [dot_add_r, dot_smul_r, dot_sub_l, vecNormSq]
  ring

/-- Interior part of Section 8. Both flattened gradients vanish on the
obstacle wherever the cutoff is nonzero. -/
theorem harmonic_energy_on_identity (p P q J r t : Vec d) (χ u H v : ℝ)
    (h : χ ≠ 0 → r = 0 ∧ t = 0) :
    vecDot J (χ ^ 2 • (p - r) + (2 * χ * (u - v)) • t) -
      vecDot q (χ ^ 2 • (P - r) + (2 * χ * (H - v)) • t) =
    χ ^ 2 * vecDot J p - χ ^ 2 * vecDot q P := by
  by_cases hχ : χ = 0
  · simp [hχ, vecDot]
  · obtain ⟨hr, ht⟩ := h hχ
    simp only [hr, ht, sub_zero, smul_zero, add_zero, dot_smul_r]

/-- Young's inequality after the exterior error terms are bounded. `T` is the contrast,
`Q` bounds the exterior norm of the harmonic gradient, `B` collects the two
test-gradient errors, and `S` is the interior error. -/
theorem harmonic_energy_young {X Y T Q B S : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hT : 0 ≤ T)
    (hT2 : T ≤ 1 / 2) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (h : X ^ 2 + Y ≤ T * X * (X + Q) + ((1 + T) * X + T * Q) * B + S) :
    Real.sqrt (X ^ 2 + Y) ≤ 3 * (T * Q + 2 * B) + 2 * Real.sqrt S := by
  have hTQ : 0 ≤ T * Q := mul_nonneg hT hQ
  have hm : 0 ≤ T * Q + 3 / 2 * B := by positivity
  have h1 : T * X * (X + Q) ≤ X ^ 2 / 2 + T * Q * X := by
    have : T * X ^ 2 ≤ X ^ 2 / 2 := by nlinarith only [hT2, sq_nonneg X]
    nlinarith only [this]
  have h2 : ((1 + T) * X + T * Q) * B ≤ 3 / 2 * B * X + T * Q * B := by
    nlinarith only [mul_nonneg hB hX, hT2]
  have h3 : (T * Q + 3 / 2 * B) * X ≤ X ^ 2 / 4 + (T * Q + 3 / 2 * B) ^ 2 := by
    nlinarith only [sq_nonneg (X / 2 - (T * Q + 3 / 2 * B))]
  have h4 : T * Q * B ≤ (T * Q + 3 / 2 * B) ^ 2 := by
    nlinarith only [mul_nonneg hTQ hB, mul_nonneg hB hB, mul_nonneg hTQ hTQ]
  have hb : X ^ 2 + Y ≤ 8 * (T * Q + 3 / 2 * B) ^ 2 + 4 * S := by
    nlinarith only [h, h1, h2, h3, h4, hY]
  refine (Real.sqrt_le_sqrt hb).trans ?_
  have hn : 0 ≤ 3 * (T * Q + 2 * B) + 2 * Real.sqrt S := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨hn, ?_⟩
  have hh := Real.sq_sqrt hS
  have hc1 : 0 ≤ (T * Q + 3 / 2 * B) * Real.sqrt S := mul_nonneg hm (Real.sqrt_nonneg _)
  have hc2 : 0 ≤ B * (T * Q + 3 / 2 * B) := mul_nonneg hB hm
  nlinarith only [hh, hc1, hc2, sq_nonneg (T * Q + 3 / 2 * B), sq_nonneg B, hB, hTQ,
    Real.sqrt_nonneg S]

end IsotropicDrift.Construction

end
