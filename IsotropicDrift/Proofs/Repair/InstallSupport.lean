/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Repair.Support
import IsotropicDrift.Proofs.Merge.Repair

/-!
# Pointwise finite installation support

Isolation of the groups gives disjoint repair balls for the admitted groups.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- At each point, only finitely many admitted groups have a nontrivial installation factor. -/
theorem install_finite_support_of_ctx (c : RepairCtx d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (x : PDE.Vec d) :
    {γ ∈ c.admitted n | c.gGroup n γ (w γ) x ≠ 1}.Finite := by
  apply install_finite_support c n w _ x
  intro γ hγ γ' hγ' hne
  exact c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne

end IsotropicDrift.Construction
