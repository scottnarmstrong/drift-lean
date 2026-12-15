/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.StageZero.Initial
import IsotropicDrift.Proofs.StageZero.Probability
import IsotropicDrift.Proofs.StageZero.EventMeasurable
import IsotropicDrift.Proofs.StageZero.EventCovariance

/-! # The initial step of the construction -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem stage_zero_state_local {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    (h : IsRunUpTo p kit P X run 0) :
    IsLocalState p.Lam (p.S.m 0) (12 * p.S.r 0) (run.state 0) ∧
      IsShiftCovariantState (run.state 0) ∧ IsPermCovariantState (run.state 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U _ _
    simp only [h.state_zero]
    exact ⟨measurable_const, fun _ _ => measurable_const, fun _ _ => measurable_const⟩
  · intro z ω
    rw [h.state_zero, h.state_zero]
    simp [State.SameValues, State.initial, State.shift, FieldPair.shift, FieldPair.one]
    exact ⟨rfl, rfl⟩
  · intro R _ ω
    rw [h.state_zero, h.state_zero]
    simp [State.SameValues, State.initial, State.perm, FieldPair.perm, FieldPair.one]

/-- Proposition `p.stagezero` (Section 3). -/
theorem stage_zero (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRunUpTo p kit P X run 0 →
      InductionHypothesis p kit P X run 0 := by
  intro κ
  have h := stage_zero_scalar_and_probability hd κ
  unfold EventuallyDim at h ⊢
  refine h.mono fun γA hγA => hγA.mono fun cEff hEff => hEff.mono fun rSep hSep =>
    hSep.mono fun cShell hShell => hShell.mono fun cB hB => hB.mono fun cCap hCap =>
    hCap.mono fun cDep hDep => hDep.mono fun c0 hc => ?_
  intro K hKγ hKe hKs hKsh hKc E hEb hEc hEd α hα hαd
  have hs := hc K hKγ hKe hKs hKsh hKc E hEb hEc hEd α hα hαd
  unfold EventuallyScales at hs ⊢
  refine hs.mono fun m hm => hm.mono fun η hη => ?_
  intro S hS Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run hrun
  obtain ⟨hσ, hprob⟩ :=
    hη S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run hrun
  exact
    { h1_state := stage_zero_state_local hrun
      h1_events := ⟨stage_zero_events_local (by omega) _ hLam kit run,
        stage_zero_events_covariant _ kit run⟩
      h2 := fun ω _ => stage_zero_geometry hrun ω
      h3_sigma := hσ
      h3 := fun ω _ => stage_zero_fields hrun ω
      h4 := fun ω _ z hg => stage_zero_good_bounds hrun ω z hg
      h5 := hprob
      h6 := stage_zero_moments hrun }

end IsotropicDrift.Construction

end
