/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.EventsCovariance
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.Probability.Density
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# (H1), the good events, of the induction step (Section 5)

The events of `𝒢_{n+1}(z)` are read inside `z + 60T □₀`: the stage test on `z + 58T □₀`
(`p.update`(d)), the increment event on the cubes of side `r_n` meeting `z + 59.5T □₀`, and each
`F_j(w)`, `w ∈ z + 59T □₀`, on `w + 60 r_j □₀` (`l.separated`(i), proved from (H1) at stage `j`).
The family is covariant: the stage test by `p.update`(d), whose premise (the residuals of step `n`
vanish off the realization space) is part of the run through stage `n + 1`, and the increment event
and the cap by `isCovariantEvents_good_succ`. The input is the statement `update_d`
, repeated verbatim.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H1) for the good events at stage `n + 1`, locality (Section 5). The input is the
statement `update_d`. -/
theorem h1_events_local_succ_of_inputs
    (h_update_d : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))))

    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsLocalEvents p.Lam (p.S.m (n + 1)) (30 * p.S.r (n + 1)) (good p kit run (n + 1)) := by
  refine (h_update_d.and (forConstructionsK_stepScales hd)).mono ?_
  intro p kit Ω _ P X h run n hrun hI
  obtain ⟨hupd, hsc⟩ := h
  intro y
  have hT := hsc.sixty n
  have hr := hsc.r_pos n
  have hmm : p.S.m n ≤ p.S.m (n + 1) := hsc.m_mono n (n + 1) (Nat.le_succ n)
  have hst := (hupd run n (hrun.restrict (Nat.le_succ n)) hI
    (hrun.sigma_succ n (Nat.lt_succ_self n))
    (fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1)).1 y
  have e60 : 2 * (30 * p.S.r (n + 1)) = 60 * p.S.r (n + 1) := by ring
  rw [e60]
  have h1 : MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1))
      (cube (latticePoint y) (60 * p.S.r (n + 1)))]
      {ω : RealSpace d p.Lam | stageTest p kit run n y ω.1} :=
    realSigmaOn_mono' hmm
      (cube_subset_cube_of_le _ (by linarith only [hsc.r_pos (n + 1)])) _ hst
  have h2 := measurableSet_incrementEvent (by omega) p n y hmm hr hT
  have h3 := measurableSet_capEvent p run n (fun j _ => good p kit run j) y
    (fun j hj w hw => by
      have hj' : j ≤ n := Nat.lt_succ_iff.mp hj
      have hf := measurableSet_failure_of_local (kit := kit) (run := run) (hI j hj').h1_state.1
        (fun ω => (hrun.state_representative j (by omega) ω).1) (hI j hj').h1_events.1 w
      refine realSigmaOn_mono' (hsc.m_mono j (n + 1) (by omega)) ?_ _ hf
      refine (cube_subset_of_mem hw).trans (cube_subset_cube_of_le _ ?_)
      have := hsc.r_mono hj'
      have := hsc.sixty n
      have := hsc.r_pos j
      linarith only [this, hT, hsc.r_mono hj'])
  have : {ω : RealSpace d p.Lam | good p kit run (n + 1) y ω.1} =
      {ω : RealSpace d p.Lam | stageTest p kit run n y ω.1} ∩
        ({ω : RealSpace d p.Lam | incrementEvent p n y ω.1} ∩
          {ω : RealSpace d p.Lam | capEvent p run (n + 1) (fun j _ => good p kit run j) y ω.1}) := by
    ext ω
    exact good_succ p kit run n y ω.1
  rw [this]
  exact h1.inter (h2.inter h3)

/-- (H1) for the good events at stage `n + 1`: locality with reach `30 r_{n+1}` and covariance
(Section 5). The input is the statement `update_d`. -/
theorem h1_events_succ_of_inputs
    (h_update_d : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))))

    (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsLocalEvents p.Lam (p.S.m (n + 1)) (30 * p.S.r (n + 1)) (good p kit run (n + 1)) ∧
        IsCovariantEvents (good p kit run (n + 1)) := by
  refine ((h1_events_local_succ_of_inputs h_update_d hd).and h_update_d).mono ?_
  intro p kit Ω _ P X h run n hrun hI
  obtain ⟨hloc, hupd⟩ := h
  refine ⟨hloc run n hrun hI, isCovariantEvents_good_succ hI ?_⟩
  exact (hupd run n (hrun.restrict (Nat.le_succ n)) hI
    (hrun.sigma_succ n (Nat.lt_succ_self n))
    (fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1)).2.2.1
    (fun ω hω => (hrun.off n (Nat.lt_succ_self n) ω hω).2.2)

end IsotropicDrift.Construction

end
