/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
import IsotropicDrift.Foundations.Params.Exponents

/-! # The tiling of a stage cube by cubes of side `r_n` (Section 10, Step 2)

The parent cube of side `r_{n+1}` is tiled by `(2q+1)^d` cubes of side `r_n`, with
integer centers. -/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open Foundations.ContractionClaim

variable {d : ℕ}

/-- The cube of side `r_{n+1}` is an odd multiple of the cube of side `r_n`, and the tile
centers are integer lattice points. -/
theorem exists_rTiles (p : ConstructionParams d) (n : ℕ) :
    ∃ (q : ℕ) (zt : (Fin d → Fin (2 * q + 1)) → Fin d → ℤ),
      ((2 * q + 1 : ℕ) : ℝ) * p.S.r n = p.S.r (n + 1) ∧
      ∀ i, childCenter (0 : PDE.Vec d) (p.S.r n) q i = latticePoint (zt i) := by
  have hle : p.S.m n ≤ p.S.m (n + 1) := by
    change p.S.mShifted (n + 2) ≤ p.S.mShifted (n + 2 + 1)
    nth_rewrite 2 [ScaleParameters.mShifted]
    have ht := p.K.tau_pos p.S.one_lt_alpha
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (p.S.mShifted (n + 2)))
      (by linarith only [ht] : 1 ≤ 1 + p.K.tau p.α / 2)).trans (Nat.le_ceil _)
  let k := p.S.m (n + 1) - p.S.m n
  obtain ⟨q, hq⟩ : ∃ q, (3 : ℕ) ^ k = 2 * q + 1 :=
    (show Odd ((3 : ℕ) ^ k) from (show Odd (3 : ℕ) by decide).pow)
  refine ⟨q, fun i j => (3 : ℤ) ^ p.S.m n * (((i j : ℕ) : ℤ) - q), ?_, ?_⟩
  · have hk : k + p.S.m n = p.S.m (n + 1) := by omega
    unfold ScaleParameters.r
    rw [← hq, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, hk]
  · intro i
    funext j
    rw [childCenter_apply]
    simp only [latticePoint, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sub,
      Int.cast_natCast]
    unfold ScaleParameters.r
    simp only [Pi.zero_apply, zero_add]

end IsotropicDrift.Construction
