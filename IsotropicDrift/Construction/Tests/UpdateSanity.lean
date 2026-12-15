/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift.Construction.ConstitutiveDefs

/-!
# Sanity checks of the update objects (proved; edge cases of the update)

`u_*` of the empty hierarchy, the first substep scale, and the ramp on both sides.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- At the empty hierarchy there are no labels, so `u_* = 0`. -/
example (U : Set (PDE.Vec d)) : uStar (∅ : Set (Label d)) U = 0 := by
  simp [uStar]

/-- `s_0 = r_n`: the first substep scale is the stage scale. -/
example (p : ConstructionParams d) (n : ℕ) : substepScale p n 0 = p.S.r n := by
  simp [substepScale]

/-- The ramp is `1` on `(-∞, a]`. -/
example (a b t : ℝ) (hab : a < b) (ht : t ≤ a) : ramp a b t = 1 := by
  unfold ramp
  have h1 : 1 ≤ (b - t) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left h1]; simp

/-- The ramp is `0` on `[b, ∞)`. -/
example (a b t : ℝ) (ht : b ≤ t) (hab : a < b) : ramp a b t = 0 := by
  unfold ramp
  have h1 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (le_trans h1 zero_le_one)]
  simp [h1]

end IsotropicDrift.Construction
