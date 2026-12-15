/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Passing
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Realization
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Locality of the output of the update from `e.upd.linbd` and the linear regularity (Section 11)

The statements of `Main.lean` and `Realization.lean` with the premises at the passing holes
discharged by `subLoc_passing_premises`: the remaining hypotheses are `e.upd.linbd`
(`h_linbd`) and the `W^{1,2d}_loc` regularity of the linear pair (`h_linreg`), written out as
in `update_clauses_of_linbd`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem subLoc_runUpTo_pred {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (h : IsRunUpTo p kit P X run (n + 1)) : IsRunUpTo p kit P X run n where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun m hm => h.sigma_succ m (hm.trans (Nat.lt_succ_self n))
  step := fun m hm => h.step m (hm.trans (Nat.lt_succ_self n))
  off := fun m hm => h.off m (hm.trans (Nat.lt_succ_self n))
  state_representative := fun m hm => h.state_representative m (hm.trans (Nat.le_succ n))
  upd_representative := fun m hm => h.upd_representative m (hm.trans (Nat.lt_succ_self n))

/-- **Locality of the output with reach `9 r_{n+1}`** (Section 11), from the stage data. -/
theorem update_output_local_of_linreg (hd : 3 ≤ d)
    (h_linbd : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          |chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω x - 1| ≤ 1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) ∧
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ holeUnion p (run.state n ω) ∩ dilatedSet p n (run.state n ω).labels 2 →
            OpNormLe (hLin p kit dat n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x -
              chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
                (run.state n ω) ω x • (run.state n ω).fields.h x)
              (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)))
    (h_linreg : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∃ Dρ : PDE.Vec d → PDE.Vec d, NlW1 (rhoLin p dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) Dρ) ∧
        ∀ i j : Fin d, ∃ Dh : PDE.Vec d → PDE.Vec d, NlW1 (fun x => hLin p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
      ∀ U : Set (PDE.Vec d), IsOpen U →
        (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
          (RepairCtx.ofRun p (good p kit run) run ω') (thicken (9 * p.S.r (n + 1)) U) n →
        (∀ᵐ x ∂(volume.restrict (thicken (9 * p.S.r (n + 1)) U)),
          ω.b (p.S.m (n + 1)) x = ω'.b (p.S.m (n + 1)) x) →
        (RepairCtx.ofRun p (good p kit run) run ω).mask n ∩ U =
            (RepairCtx.ofRun p (good p kit run) run ω').mask n ∩ U ∧
          (∀ ν ≤ nSub d, ∀ᵐ x ∂(volume.restrict U),
            run.subResid n ω ν x = run.subResid n ω' ν x) ∧
          EqOn (run.upd n ω).rho (run.upd n ω').rho U ∧
          EqOn (run.upd n ω).h (run.upd n ω').h U := by
  refine ((subLoc_passing_premises hd h_linbd h_linreg).and (update_output_local hd)).mono ?_
  intro p kit Ω _ P X ⟨hpass, h⟩ run n hRun hInd
  exact h run n hRun hInd
    (hpass run n (subLoc_runUpTo_pred hRun) (hInd n le_rfl))

/-- **The output of the update is determined by `ω_{m_{n+1}}` within `9 r_{n+1}`**
(Section 11). -/
theorem update_output_determined_of_linreg (hd : 3 ≤ d)
    (h_linbd : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          |chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω x - 1| ≤ 1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) ∧
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ holeUnion p (run.state n ω) ∩ dilatedSet p n (run.state n ω).labels 2 →
            OpNormLe (hLin p kit dat n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x -
              chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
                (run.state n ω) ω x • (run.state n ω).fields.h x)
              (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)))
    (h_linreg : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∃ Dρ : PDE.Vec d → PDE.Vec d, NlW1 (rhoLin p dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) Dρ) ∧
        ∀ i j : Fin d, ∃ Dh : PDE.Vec d → PDE.Vec d, NlW1 (fun x => hLin p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ ω ω' : RealSpace d p.Lam,
        ω.1.a =ᵐ[volume.restrict (thicken (9 * p.S.r (n + 1)) U)] ω'.1.a →
        (∀ k ≤ p.S.m (n + 1),
          ω.1.b k =ᵐ[volume.restrict (thicken (9 * p.S.r (n + 1)) U)] ω'.1.b k) →
        EqOn (run.upd n ω.1).rho (run.upd n ω'.1).rho U ∧
          EqOn (run.upd n ω.1).h (run.upd n ω'.1).h U ∧
          localIntegrals U (run.upd n ω.1).values =
            localIntegrals U (run.upd n ω'.1).values := by
  refine ((subLoc_passing_premises hd h_linbd h_linreg).and
    (update_output_determined hd)).mono ?_
  intro p kit Ω _ P X ⟨hpass, h⟩ run n hRun hInd
  exact h run n hRun hInd
    (hpass run n (subLoc_runUpTo_pred hRun) (hInd n le_rfl))

/-- **(Loc) for the update with reach `9 r_{n+1}`** (the first clause of `p.update`(a),
Section 11), from the global measurability of the local integrals of the output. -/
theorem update_isLocalFieldPair_of_linreg (hd : 3 ≤ d)
    (h_linbd : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          |chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω x - 1| ≤ 1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) ∧
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ holeUnion p (run.state n ω) ∩ dilatedSet p n (run.state n ω).labels 2 →
            OpNormLe (hLin p kit dat n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x -
              chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
                (run.state n ω) ω x • (run.state n ω).fields.h x)
              (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)))
    (h_linreg : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∃ Dρ : PDE.Vec d → PDE.Vec d, NlW1 (rhoLin p dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) Dρ) ∧
        ∀ i j : Fin d, ∃ Dh : PDE.Vec d → PDE.Vec d, NlW1 (fun x => hLin p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values)) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) := by
  refine ((subLoc_passing_premises hd h_linbd h_linreg).and
    (update_isLocalFieldPair_of_measurable hd)).mono ?_
  intro p kit Ω _ P X ⟨hpass, h⟩ run n hRun hInd hmeas
  exact h run n hRun hInd
    (hpass run n (subLoc_runUpTo_pred hRun) (hInd n le_rfl)) hmeas

end IsotropicDrift.Construction

end
