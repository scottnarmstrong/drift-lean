/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.UnitClose.Unit
import IsotropicDrift.Proofs.UnitClose.Run
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statements `unit_trace_solution`, `install_unique` (Lemma `l.unit`, Section 13)

The statements on this part of the construction, from `update_a`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Lemma `l.unit`** (Section 13). For `t = n + 1 ≥ 9` and `𝒮(n)`, with the update of step `n` given (Section 13), for every admitted group `γ`:
the unit-trace problem has exactly one solution (a.e. on `W_γ`), it has a continuous representative,
and every continuous solution is in `W^{1,2d}_loc(W_γ)`, positive, and satisfies (i), (ii). The
threshold `cS = C_shell(d) ≥ 2` and bound `C(d)` precede the dimensional and kit constants.
The estimates hold whenever `cS ≤ K.cShell`, with `H₀ = 2 K.cShell` (Section 13). Reading: the second inequality of (ii),
"`C 𝒫_γ ≤ C r^{-.19τ}`", is taken as in the last line of the proof (Section 13), `𝒫_γ ≤ C r^{-.19τ}`. -/
theorem unit_trace_solution (hd : 3 ≤ d) :
    ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
    ForConstructionsK fun p kit _ _ P X =>
      cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n,
          (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
          (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
              (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
          ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
            c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
            IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
            (∀ x ∈ repairBall γ, 0 < u x) ∧
            (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
              ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
            (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
              |u x - 1| ≤ C * c.profile n γ x ∧
                c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))) :=
  unit_trace_solution_of_update_a hd (update_a hd)

/-- Installation is determined a.e. by the given run prefix and update (Section 6, Section 13).
The representatives supplied by `InstallRel` agree everywhere in their values and a.e. in
their gradients. -/
theorem install_unique (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ next next' : FieldPair d, c.InstallRel kit n next → c.InstallRel kit n next' →
          next.rho = next'.rho ∧ next.h = next'.h ∧
          next.drho =ᵐ[volume] next'.drho ∧
          ∀ i j, next.dh i j =ᵐ[volume] next'.dh i j :=
  install_unique_of_update_a hd (update_a hd)

end IsotropicDrift.Construction
