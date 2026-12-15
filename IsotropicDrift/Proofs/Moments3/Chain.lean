/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.EBall
import Mathlib.Analysis.Convex.Basic

/-!
# Chaining oscillation bounds over a cube (Section 14)

"On a connected cover of `2.6u` by `C` balls": if the oscillation of `g` over every ball
`B_t(z)`, `z` in the open cube of side `R`, is at most `A`, and `t` is at least `R/24`, then the
oscillation of `g` over the cube is at most `(25d + 1) A`. The balls are centred on the segment
between the two points.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Telescoping along `M` points at which consecutive values differ by at most `A`. -/
private theorem momRatio_abs_sub_le_of_steps {u : ℕ → ℝ} {A : ℝ} (M : ℕ)
    (h : ∀ k < M, |u (k + 1) - u k| ≤ A) : |u M - u 0| ≤ M * A := by
  rw [← Finset.sum_range_sub u M]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Two points of an open cube of side `R` are at Euclidean distance at most `√d R`. -/
private theorem momRatio_norm_sub_le {c x y : Vec d} {R : ℝ} (hR : 0 ≤ R) (hx : x ∈ cube c R)
    (hy : y ∈ cube c R) : vecEuclideanNorm (y - x) ≤ d * R := by
  have h : ∀ i, |(y - x) i| ≤ R := fun i => by
    have h1 := hx i (mem_univ i)
    have h2 := hy i (mem_univ i)
    rw [Pi.sub_apply, abs_le]
    exact ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
  have hsum : vecNormSq (y - x) ≤ d * R ^ 2 := by
    have := Finset.sum_le_sum (s := Finset.univ)
      (f := fun i => (y - x) i * (y - x) i) (g := fun _ : Fin d => R ^ 2) fun i _ => by
        rw [← pow_two, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    · exact le_self_pow₀ (by exact_mod_cast h0) two_ne_zero
  have h2 : vecEuclideanNorm (y - x) ^ 2 ≤ (d * R) ^ 2 := by
    rw [vecEuclideanNorm_sq, mul_pow]
    exact hsum.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg R))
  exact (sq_le_sq₀ (vecEuclideanNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) hR)).mp h2

/-- **Chaining over a cube.** If the oscillation of `g` over `B_t(z)` is at most `A` for every
`z` in the open cube of side `R`, and `R ≤ 24 t`, then `|g x - g y| ≤ (25d + 1) A` for all `x, y`
in the cube. -/
theorem momRatio_chain_cube (hd : 0 < d) {c : Vec d} {R t : ℝ} (hR : 0 < R) (ht : R ≤ 24 * t)
    {g : Vec d → ℝ} {A : ℝ}
    (h : ∀ z ∈ cube c R, ∀ x ∈ eBall z t, ∀ y ∈ eBall z t, |g x - g y| ≤ A) :
    ∀ x ∈ cube c R, ∀ y ∈ cube c R, |g x - g y| ≤ (25 * d + 1) * A := by
  intro x hx y hy
  set M : ℕ := 25 * d + 1 with hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ht0 : 0 < t := by linarith only [hR, ht]
  set z : ℕ → Vec d := fun k => x + ((k : ℝ) / M) • (y - x) with hz
  have hmem : ∀ k ≤ M, z k ∈ cube c R := by
    intro k hk
    have hk1 : (k : ℝ) / M ≤ 1 := (div_le_one hM0).mpr (by exact_mod_cast hk)
    have hconv : Convex ℝ (cube c R) := convex_pi fun i _ => convex_Ioo _ _
    exact hconv.add_smul_sub_mem hx hy ⟨by positivity, hk1⟩
  have hstep : ∀ k < M, |g (z (k + 1)) - g (z k)| ≤ A := by
    intro k hk
    refine h (z k) (hmem k hk.le) _ ?_ _ ?_
    · have e : z (k + 1) - z k = (1 / (M : ℝ)) • (y - x) := by
        simp only [hz]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        push_cast
        ring
      change vecEuclideanNorm (z (k + 1) - z k) < t
      rw [e, vecEuclideanNorm_smul, abs_of_pos (one_div_pos.mpr hM0), one_div,
        inv_mul_lt_iff₀ hM0]
      refine (momRatio_norm_sub_le hR.le hx hy).trans_lt ?_
      have h1 : (d : ℝ) * R ≤ d * (24 * t) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)
      have h2 : (M : ℝ) = 25 * d + 1 := by
        rw [hM]
        push_cast
        ring
      have h3 : (0 : ℝ) ≤ d * t := mul_nonneg (Nat.cast_nonneg d) ht0.le
      rw [h2]
      linarith only [h1, h3, ht0]
    · change vecEuclideanNorm (z k - z k) < t
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact ht0
  have htel := momRatio_abs_sub_le_of_steps (u := fun k => g (z k)) M hstep
  have h0 : z 0 = x := by simp [hz]
  have h1 : z M = y := by
    simp only [hz]
    rw [div_self hM0.ne', one_smul, add_sub_cancel]
  rw [h0, h1] at htel
  rw [abs_sub_comm]
  refine htel.trans_eq ?_
  rw [hM]
  push_cast
  ring

end IsotropicDrift.Construction

end
