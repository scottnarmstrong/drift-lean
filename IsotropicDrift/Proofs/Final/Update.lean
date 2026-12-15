/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.UpdateDClose.Main
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statement `update_d` (Proposition `p.update`(d), Section 4)

The statements on this part of the construction, proved from the measurability of the substep
residuals and of the mask of a run (`UpdateAMeas`) by `update_d_of_umease_facts`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.update`(d)** (Section 4): `𝒯_n(z)` is local with reach `29T` (a Borel function
of `ω_{m_n}` on `z + 58T□₀`), covariant, and `ℙ[𝒯_n(z)^c] ≤ exp(-r^{1.8δ₁})`. The covariance clause
is stated on the realization space, and for every realization if the residuals of step `n` are trivial
off it, as they are in a run (`IsRun.off`). -/
theorem update_d (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) :=
  update_d_of_umease_facts hd (uam_subResid_measVecField_of_run hd)
    (uam_mask_measurableSet_of_run hd)

end IsotropicDrift.Construction
