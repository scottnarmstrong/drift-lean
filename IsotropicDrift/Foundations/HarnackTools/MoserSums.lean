/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Geometric sums in Moser's iteration

`Σ_{i<j} r^i ≤ (1-r)⁻¹` and `Σ_{i<j} (1+i) r^i ≤ (1-r)⁻²` for `0 ≤ r < 1`
(Section 9: `Σ_j (1+j) κ^{-j} < ∞`).
-/

public section

namespace IsotropicDrift.Foundations.HarnackTools

open Finset

theorem sum_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (j : ℕ) :
    ∑ i ∈ range j, r ^ i ≤ (1 - r)⁻¹ :=
  sum_le_hasSum (range j) (fun i _ => pow_nonneg h0 i) (hasSum_geometric_of_lt_one h0 h1)

theorem sum_arith_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (j : ℕ) :
    ∑ i ∈ range j, ((1 : ℝ) + i) * r ^ i ≤ ((1 - r)⁻¹) ^ 2 := by
  have hs : HasSum (fun n : ℕ => (n : ℝ) * r ^ n + r ^ n) (r / (1 - r) ^ 2 + (1 - r)⁻¹) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg h0])).add
      (hasSum_geometric_of_lt_one h0 h1)
  have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ = ((1 - r)⁻¹) ^ 2 := by
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring
  rw [hval] at hs
  have := sum_le_hasSum (range j) (fun i _ => by positivity) hs
  refine le_of_eq_of_le ?_ this
  exact sum_congr rfl fun i _ => by ring

end IsotropicDrift.Foundations.HarnackTools
