/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install

/-!
# Installation before the first possible admission (Section 13)
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Before output stage nine the installation uses the updated pair directly (Section 13). -/
theorem RepairCtx.installRel_of_lt_eight (c : RepairCtx d) (kit : Kit d) {n : ℕ}
    (hn : n < 8) (hup : (c.upd n).IsRepresentative) : c.InstallRel kit n (c.upd n) := by
  have hadm : c.admitted n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro γ hγ
    change 9 ≤ n + 1 ∧ _ at hγ
    omega
  let w : GroupBall d → InstallWitness d := fun _ => ⟨fun _ => 1, fun _ => 0, fun _ => 0⟩
  refine ⟨hup, w, ?_, ?_, ?_⟩
  · simp only [hadm, Set.mem_empty_iff_false, false_implies, implies_true]
  · apply Filter.Eventually.of_forall
    intro x
    change (c.upd n).rho x = (∏ᶠ γ ∈ c.admitted n, c.gGroup n γ (w γ) x) * (c.upd n).rho x
    rw [hadm, finprod_mem_empty, one_mul]
  · apply Filter.Eventually.of_forall
    intro x
    change (c.upd n).h x = (∏ᶠ γ ∈ c.admitted n, c.gGroup n γ (w γ) x) • (c.upd n).h x +
      ∑ᶠ γ ∈ c.admitted n, c.haddGroup kit n γ (w γ) x
    rw [hadm, finprod_mem_empty, finsum_mem_empty, one_smul, add_zero]

end IsotropicDrift.Construction
