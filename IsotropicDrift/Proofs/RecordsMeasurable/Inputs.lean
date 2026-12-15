/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.InductionStep.Sigma
import IsotropicDrift.Proofs.LocalComp.Composition
import IsotropicDrift.Proofs.ContractionStep.FailureLocal

/-!
# The earlier inputs of step `n` are `F_{m_{n+1}}(ℝ^d)`-measurable (Section 6)

The states and good events at the stages `k ≤ n` are local rules (H1), and the updated pair is a
local rule (`p.update`(a)); a local rule at level `m_k ≤ m_{n+1}` with any reach is measurable for the
σ-algebra `F_{m_{n+1}}` of the whole space.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The states of the stages `k ≤ n` restricted to a bounded open set `V` are
`F_{m_{n+1}}(ℝ^d)`-measurable. -/
theorem recMeas_states_measurable {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hsc : StepScales p) (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    {V : Set (PDE.Vec d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V) {k : ℕ} (hk : k ≤ n) :
    Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, stateSigma V]
      (fun ω : RealSpace d p.Lam => run.state k ω.1) := by
  have h1 := (((hI k hk).h1_state.1.mono (hsc.m_mono k (n + 1) (by omega)) le_rfl)) V hV hVb
  exact (measurable_stateSigma_iff'.mpr h1).mono
    (realSigmaOn_mono_region (subset_univ _)) le_rfl

/-- The good events of the stages `k ≤ n` are `F_{m_{n+1}}(ℝ^d)`-measurable. -/
theorem recMeas_events_measurable {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hsc : StepScales p) (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    {k : ℕ} (hk : k ≤ n) (z : Fin d → ℤ) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
      {ω : RealSpace d p.Lam | good p kit run k z ω.1} :=
  realSigmaOn_mono_region (subset_univ _) _
    (((hI k hk).h1_events.1.mono (hsc.m_mono k (n + 1) (by omega)) le_rfl) z)

/-- The local integrals of the updated pair over a bounded open set are
`F_{m_{n+1}}(ℝ^d)`-measurable, since the pair is a local rule at level `m_{n+1}`. -/
theorem recMeas_upd_measurable {p : ConstructionParams d} {run : Run d} {n : ℕ}
    (hupd : IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n))
    {V : Set (PDE.Vec d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V) :
    Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
      (fun ω : RealSpace d p.Lam => localIntegrals V (run.upd n ω.1).values) :=
  (hupd V hV hVb).mono (realSigmaOn_mono_region (subset_univ _)) le_rfl

end IsotropicDrift.Construction

end
