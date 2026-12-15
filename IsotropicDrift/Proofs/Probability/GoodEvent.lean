/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.CapTail
import IsotropicDrift.Proofs.Probability.GoodTails
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Proofs.Probability.Separated
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.Params.RemainingRows

/-! # The next good event (Section 14) -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A finite run prefix can be restricted to an earlier date. -/
theorem IsRunUpTo.restrict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {N j : ℕ} (h : IsRunUpTo p kit P X run N) (hj : j ≤ N) :
    IsRunUpTo p kit P X run j where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun n hn => h.sigma_succ n (hn.trans_le hj)
  step := fun n hn => h.step n (hn.trans_le hj)
  off := fun n hn => h.off n (hn.trans_le hj)
  state_representative := fun n hn => h.state_representative n (hn.trans hj)
  upd_representative := fun n hn => h.upd_representative n (hn.trans_le hj)

private theorem next_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {n : ℕ} {z : Fin d → ℤ}
    (hT : P {ω | ¬ stageTest p kit run n z (X ω)} ≤
      ENNReal.ofReal ((1 / 3) * Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))))
    (hI : P {ω | ¬ incrementEvent p n z (X ω)} ≤
      ENNReal.ofReal ((1 / 3) * Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))))
    (hC : P {ω | ¬ capEvent p run (n + 1) (fun j _ => good p kit run j) z (X ω)} ≤
      ENNReal.ofReal ((1 / 3) * Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2)))) :
    P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
      ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) := by
  let T := {ω | ¬ stageTest p kit run n z (X ω)}
  let I := {ω | ¬ incrementEvent p n z (X ω)}
  let C := {ω | ¬ capEvent p run (n + 1) (fun j _ => good p kit run j) z (X ω)}
  let e := (1 / 3 : ℝ) * Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hu : {ω | ¬ good p kit run (n + 1) z (X ω)} = T ∪ (I ∪ C) := by
    ext ω
    change (¬ good p kit run (n + 1) z (X ω)) ↔
      (¬ stageTest p kit run n z (X ω)) ∨
      (¬ incrementEvent p n z (X ω)) ∨
      (¬ capEvent p run (n + 1) (fun j _ => good p kit run j) z (X ω))
    rw [good_succ, not_and_or, not_and_or]
  rw [hu]
  calc
    _ ≤ P T + (P I + P C) := (measure_union_le _ _).trans
      (add_le_add_right (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal e + (ENNReal.ofReal e + ENNReal.ofReal e) := add_le_add hT (add_le_add hI hC)
    _ = _ := by
      rw [← ENNReal.ofReal_add he he, ← ENNReal.ofReal_add he (add_nonneg he he)]
      congr 1
      dsimp [e]
      ring

/-- Proposition `p.probability` (Section 4), conditional on the
statement `update_d` (Update.lean, used at Section 14). -/
theorem probability_good_event_of_inputs (hd : 3 ≤ d)
    (hUpdate :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α))))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) := by
  obtain ⟨C, hSep⟩ := separated_failures hd
  obtain ⟨Cb, hCb, hDrift⟩ := DriftLimit.l_drift d hd
  unfold ForConstructionsK EventuallyDim at hSep hUpdate ⊢
  intro κ
  specialize hSep κ
  specialize hUpdate κ
  filter_upwards [hSep, hUpdate] with γA hSep hUpdate
  filter_upwards [hSep, hUpdate] with cEff hSep hUpdate
  filter_upwards [hSep, hUpdate] with rSep hSep hUpdate
  filter_upwards [hSep, hUpdate] with cShell hSep hUpdate
  filter_upwards [hSep, hUpdate, eventually_ge_atTop Cb] with cB hSep hUpdate hcb
  filter_upwards [hSep, hUpdate] with cCap hSep hUpdate
  filter_upwards [hSep, hUpdate] with cDep hSep hUpdate
  filter_upwards [hSep, hUpdate] with c0 hSep hUpdate
  intro K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hSep K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  specialize hUpdate K hγ hEff hR hShell h0 E hB hCap hDep α hα hαd
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_probability_cubic (K := K) hd hα
  unfold EventuallyScales at hSep hUpdate ⊢
  filter_upwards [hSep, hUpdate, eventually_ge_atTop M, eventually_ge_atTop (40 : ℕ)]
    with m hSep hUpdate hm h40
  filter_upwards [hSep, hUpdate, self_mem_nhdsWithin] with η hSep hUpdate hη
  intro S hS Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hX := ae_realize_mem hd hα (show 0 < η from hη) henv hell hscale
  have hbase : 40 ≤ p.S.mBase := hS ▸ h40
  have hB' : Cb ≤ p.E.cDrift := hB ▸ hcb
  have hs := hSep S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hu := hUpdate S hS Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  intro run n hr hi z
  have hCubic := hM S (hS ▸ hm) n
  have hstep := (hu run n (hr.restrict (Nat.le_succ n)) hi
    (hr.sigma_succ n (Nat.lt_succ_self n))
    (fun ω hω => (hr.step n (Nat.lt_succ_self n) ω hω).1)).2.2 z
  have hT := hstep.trans (ENNReal.ofReal_le_ofReal (next_stage_tail p n hd hbase hCubic))
  have hdri (y : Fin d → ℤ) := (hDrift α hα 1 η one_pos (show 0 < η from hη)
    Ω P a bs henv hscale (S.m n) (S.m (n + 1)) (scale_m_mono p (Nat.le_succ n)) y).2
  have hI := next_increment_tail (a := a) p n hd hbase (show 0 < η from hη) hCubic Cb hB' hdri z
  have hSep' (j : ℕ) (hj : j < n + 1) :=
    let H := hi j (Nat.lt_succ_iff.mp hj)
    hs run j (hr.restrict hj.le) H.h1_state H.h1_events H.h5 H.h6
  have hCap' := next_cap_tail (P := P) (X := realize a bs) (p := p) (kit := kit) (run := run) (t := n + 1)
    hd hbase (Nat.succ_pos n) z (failureBound C p)
    (fun j hj w => ?_) (fun j hj => (hSep' j hj).2.1)
    (fun j hj h9 A hA => (hSep' j hj).2.2 _ (Nat.succ_pos n) (by omega) hj A z hA)
  · exact next_union hT hI hCap'
  · obtain ⟨B, hB, he⟩ := exists_fieldSigma_event (S.m j) (cube (latticePoint w) (60 * S.r j)) hX
      (E := {ω | failure p run j (good p kit run j) w ω}) ((hSep' j hj).1 w).1
    exact ⟨⟨B, Foundations.fieldSigma_le henv _ _ _ hB, he⟩, ((hSep' j hj).1 w).2⟩

end IsotropicDrift.Construction
