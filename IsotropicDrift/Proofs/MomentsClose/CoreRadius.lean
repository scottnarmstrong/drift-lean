/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Moments2.Hit
import IsotropicDrift.Proofs.Probability.ContactGeometry

/-! # Cores of admitted groups have radius at least `20√d` (Section 14)

The hypothesis `hcorepos` of `unit_factor_bound`: every core of a group admitted at output
`n + 1` lies in `c.cores (c.activeAfter n) n` (`contactGroup_candidate_data`), and the radius of
such a core is at least `20√d` (`mom_core_radius_large`), in particular positive.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (Section 14) A core of a group admitted at output `n + 1` has radius at least `20 √d`. -/
theorem admitted_core_radius_large (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {co : CoreBall d} (hco : co ∈ groupCores γ) :
    20 * Real.sqrt d ≤ co.radius :=
  mom_core_radius_large hd c ((contactGroup_candidate_data (c := c) (n := n) hγ).2.1 co hco)

/-- The hypothesis `hcorepos` of `unit_factor_bound`: cores of admitted groups have positive
radius. -/
theorem admitted_core_radius_pos (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {co : CoreBall d} (hco : co ∈ groupCores γ) : 0 < co.radius :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast hd)))
    (admitted_core_radius_large hd c hγ hco)

end IsotropicDrift.Construction

end
