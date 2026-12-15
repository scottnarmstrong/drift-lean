/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Chaining along a segment (Section 14, outer boundary)

"Center the balls along a path at spacing `s/2`": if a function `g` satisfies
`|g z - g w| ≤ K` whenever `z` lies on the segment `[x, y]` and `|w - z| < ρ`, then
`|g x - g y| ≤ (⌊|y - x|/ρ⌋ + 1) K`. This is the telescoping count of balls along a segment.
-/

public section

open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem telescope_abs (f : ℕ → ℝ) (N : ℕ) (K : ℝ) (h : ∀ k < N, |f k - f (k + 1)| ≤ K) :
    |f 0 - f N| ≤ N * K := by
  have h1 : f 0 - f N = ∑ k ∈ Finset.range N, (f k - f (k + 1)) := by
    rw [Finset.sum_range_sub']
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range N, |f k - f (k + 1)| ≤ ∑ _k ∈ Finset.range N, K :=
        Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)
    _ = N * K := by simp

/-- **Chaining along a segment.** If `|g z - g w| ≤ K` for `z` on the segment `[x, y]` and
`|w - z| < ρ`, then `|g x - g y| ≤ (⌊|y - x|/ρ⌋ + 1) K`. -/
theorem chain_segment (g : Vec d → ℝ) (x y : Vec d) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ w : Vec d,
      vecEuclideanNorm (w - (x + t • (y - x))) < ρ → |g (x + t • (y - x)) - g w| ≤ K) :
    |g x - g y| ≤ ((⌊vecEuclideanNorm (y - x) / ρ⌋₊ : ℝ) + 1) * K := by
  set N : ℕ := ⌊vecEuclideanNorm (y - x) / ρ⌋₊ + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hlt : vecEuclideanNorm (y - x) / ρ < N := by
    rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  let t : ℕ → Vec d := fun k => x + ((k : ℝ) / N) • (y - x)
  have hstep : ∀ k < N, |g (t k) - g (t (k + 1))| ≤ K := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine hK ((k : ℝ) / N) (by positivity) ?_ _ ?_
    · rw [div_le_one hNpos]; linarith only [hk']
    · have e : t (k + 1) - t k = (1 / (N : ℝ)) • (y - x) := by
        simp only [t]; push_cast
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; field_simp; ring
      rw [e, vecEuclideanNorm_smul, abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hρ] at hlt
      linarith only [hlt]
  have h := telescope_abs (fun k => g (t k)) N K hstep
  have h0 : t 0 = x := by simp [t]
  have hN1 : t N = y := by
    simp only [t]; rw [div_self hNpos.ne', one_smul]; abel
  rw [h0, hN1] at h
  simpa [hN] using h

end IsotropicDrift.Construction

end
