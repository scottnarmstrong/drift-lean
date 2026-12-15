/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.StageZero.Tiles
public import IsotropicDrift.Foundations.LABlocks.OpNorm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # From class averages to the operator norm -/

public section

namespace IsotropicDrift.StageZero

open Matrix Foundations

/-- The residue-class estimate in Section 10. The full tile
average uses the same weight for every tile, and the residue classes have
equal cardinality. -/
theorem opNormLE_tile_average {d q N : ℕ} (h : N * 3 = 2 * q + 1)
    (Y : (Fin d → Fin (2 * q + 1)) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    {s : ℝ} (hb : ∀ k : Fin d → Fin 3, ∀ i j,
      |(∑ u : Fin d → Fin N, Y (tileClassEquiv h (k, u)) i j) / ((N : ℝ) ^ d)| ≤ s) :
    OpNormLE ((((2 * q + 1 : ℕ) : ℝ) ^ d)⁻¹ • ∑ j, Y j) (2 * d * s) := by
  classical
  apply opNormLE_blocks_of_abs_apply_le
  intro i j
  let I := Fin d → Fin 3
  let J := Fin d → Fin N
  let F (k : I) (u : J) := Y (tileClassEquiv h (k, u)) i j
  have hN : 0 < N := by omega
  have hn : 0 < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN) _
  have hk : 0 < (3 : ℝ) ^ d := by positivity
  have hden : (((2 * q + 1 : ℕ) : ℝ) ^ d) = (N : ℝ) ^ d * (3 : ℝ) ^ d := by
    rw [← h, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hsum : (∑ u, Y u i j) = ∑ k : I, ∑ u : J, F k u := by
    rw [← (tileClassEquiv (d := d) h).sum_comp (fun u => Y u i j), Fintype.sum_prod_type]
  have hclass (k : I) : |∑ u : J, F k u| ≤ s * (N : ℝ) ^ d := by
    have he := hb k i j
    rw [abs_div, abs_of_pos hn] at he
    exact (div_le_iff₀ hn).mp he
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hsum, hden, ← div_eq_inv_mul,
    abs_div, abs_of_nonneg (mul_nonneg hn.le hk.le)]
  apply (div_le_iff₀ (mul_pos hn hk)).mpr
  calc
    _ ≤ ∑ k : I, |∑ u : J, F k u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : I, s * (N : ℝ) ^ d := Finset.sum_le_sum fun k _ => hclass k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [I]; ring

end IsotropicDrift.StageZero
