/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.StepRel

/-!
# The good events `𝒢_n(z)` and the stage test (Section 6, Section 4)

`𝒢_0` is `stageZeroGood`, and `𝒢_{n+1} = 𝒯_n ∩ ℐ_n ∩ 𝒞_{n+1}` with
`𝒯_n = Contr_n ∩ ⋂_{ν<n_sub} 𝒯^sub_{n,ν}`. The recursion reads only earlier dates. The substep
test of Section 11 (`substepTest`) reads the mask `𝒫_n^-`, which depends on the good events of
dates `≤ n` (through the activity of records): `substepAt` assembles it from the run.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The substep test `𝒯^sub_{n,ν}(z)` at the realization `ω` of the run, with the good events of
dates `j ≤ n` given by `G` (Section 11): the stage-`n` state, the residuals `f_ν` of the run and
the mask `𝒫_n^-` of the repair of Section 13, which reads the good events of dates `≤ n`. -/
noncomputable def substepAt (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n ν : ℕ)
    (G : ∀ j, j ≤ n → (Fin d → ℤ) → Realization d → Prop) (z : Fin d → ℤ)
    (ω : Realization d) : Prop :=
  substepTest p kit n ν
    ((RepairCtx.ofRun p
      (fun j w ω' => if h : j ≤ n then G j h w ω' else False) run ω).mask n)
    (run.state n ω) ω (run.subResid n ω ν) z

/-- The good events `𝒢_n(z)` (`d.state`(iii), Section 6). -/
noncomputable def good (p : ConstructionParams d) (kit : Kit d) (run : Run d) :
    ℕ → (Fin d → ℤ) → Realization d → Prop
  | 0 => stageZeroGood p run
  | n + 1 => fun z ω =>
      (contrTest p run n (good p kit run n) z ω ∧
        ∀ ν < nSub d, substepAt p kit run n ν
          (fun j (_hj : j ≤ n) => good p kit run j) z ω) ∧
      incrementEvent p n z ω ∧
      capEvent p run (n + 1) (fun j (_hj : j < n + 1) => good p kit run j) z ω
termination_by n => n
decreasing_by all_goals omega

/-- The stage test `𝒯_n(z)` (`e.prop.stagetest`, Section 4). -/
noncomputable def stageTest (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (z : Fin d → ℤ) (ω : Realization d) : Prop :=
  contrTest p run n (good p kit run n) z ω ∧
    ∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) z ω

/-- Sanity (stage zero): `𝒢_0` is the explicit two-clause event (Section 6). -/
theorem good_zero (p : ConstructionParams d) (kit : Kit d) (run : Run d) :
    good p kit run 0 = stageZeroGood p run := by
  rw [good]

/-- The defining equality `𝒢_{n+1} = 𝒯_n ∩ ℐ_n ∩ 𝒞_{n+1}` (Section 6). -/
theorem good_succ (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (z : Fin d → ℤ) (ω : Realization d) :
    good p kit run (n + 1) z ω ↔
      stageTest p kit run n z ω ∧ incrementEvent p n z ω ∧
        capEvent p run (n + 1) (fun j _ => good p kit run j) z ω := by
  rw [good]
  rfl

end IsotropicDrift.Construction

end
