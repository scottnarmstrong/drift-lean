/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
import IsotropicDrift.Proofs.UpdateExistsNl.Assembly
import IsotropicDrift.Proofs.UpdateExists.Final
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix

/-!
# Well-posedness of the update (`d.update`, Section 11)

`update_exists_unique`: under `𝒮(n)` the relation `UpdateRel` has, on every realization of the
realization space, a solution `(upd, f)`, and it is unique: any two solutions have the same
continuous values `ρ, h`, a.e. equal weak gradients and a.e. equal residuals `f_ν`, `ν ≤ n_sub`.
The linear half (Section 11) is
`update_linear_exists_unique_run`; the nonlinear half and the assembly are
`update_exists_unique_of_inputs`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Well-posedness of the update** (Section 11): under `𝒮(n)` the relation `UpdateRel` has, on
every realization of the realization space, a solution, unique up to a.e. equality. -/
theorem update_exists_unique (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
          UpdateRel p kit n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω upd f ∧
          ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
              (run.state n ω) ω upd' f' →
            upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
            upd'.drho =ᵐ[volume] upd.drho ∧
            (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
            ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν := by
  refine update_exists_unique_of_inputs hd fun κ => ?_
  have h : BAt d _ := update_linear_exists_unique_run hd κ
  refine BAt.mono h ?_
  intro K E α S η h Lam h1 h2 Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  have H := h Lam h1 h2 Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  exact ⟨H.1, fun dat dat' hb hb' =>
    ⟨(H.2 dat dat' hb hb').f, (H.2 dat dat' hb hb').rho, (H.2 dat dat' hb hb').h⟩⟩

end IsotropicDrift.Construction

end
