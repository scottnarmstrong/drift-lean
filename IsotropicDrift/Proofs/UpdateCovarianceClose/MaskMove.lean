/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.RunMoved
public import IsotropicDrift.Proofs.UpdateCovarianceClose.StageMove

/-!
# The mask `𝒫_n^-` of the run moves with the realization (Section 11, Section 13)

`mask_move_of_runMoved`: if the stage-`n` data of the run move with `g` (`RunMoved`), so does the
mask. This is `mask_move` of `UpdateCovariance.Mask` for the repair histories of the run.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

theorem mask_move_of_runMoved {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hd : 1 ≤ d) (hrun : IsRunUpTo p kit P X run n) (hI : InductionHypothesis p kit P X run n)
    {g : UpdCovMotion d} {ω ω' : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hω' : InRealizationSpace p.Lam ω')
    (M : RunMoved p kit run n g ω ω') :
    (RepairCtx.ofRun p (good p kit run) run ω').mask n =
      g.T '' (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
  have hbRad : ∀ k, 0 < (RepairCtx.ofRun p (good p kit run) run ω).bRad k := fun k => by
    change 0 < 66 * Real.sqrt d * p.S.r k
    have h0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hr : 0 < p.S.r k := by
      unfold ScaleParameters.r
      positivity
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr h0)) hr
  have hchar (ω₀ : Realization d) (hω₀ : InRealizationSpace p.Lam ω₀) :
      (n = 0 ∧ (run.state n ω₀).pending = ∅) ∨
        ∃ m, n = m + 1 ∧ (run.state n ω₀).pending =
          (RepairCtx.ofRun p (good p kit run) run ω₀).pendingNext m := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine Or.inl ⟨h0, ?_⟩
      rw [h0, hrun.state_zero]
      rfl
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      refine Or.inr ⟨m, hm, ?_⟩
      have h := (hrun.step m (by omega) ω₀ hω₀).2.2.1
      rwa [← Nat.succ_eq_add_one, ← hm] at h
  have hn : ∀ β ∈ (run.state n ω).labels, β.generation ≤ n := fun β hβ =>
    (((hI.h2 ω hω).1).1.1 β hβ).2.2
  have hMD : g.MovedDate n (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run ω') :=
    ⟨rfl, M.good, M.labels, M.pending, M.rho, hn⟩
  exact g.mask_move hMD (hchar ω hω) (hchar ω' hω') hbRad

end IsotropicDrift.Construction

end
