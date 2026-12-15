/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.UpdateMeasStep.UpdatePair

/-!
# Application to the run (Section 6, Section 11)

For a run through stage `N` (`IsRunUpTo`) and a step `n < N`, at every realization of the
realization space the step relation provides witnesses `dat` of `d.update` (`IsUpdateData`) tying
the run's update `run.upd n ω` and substep residuals `run.subResid n ω ν` to them.  The family of
witnesses over any parameter `g : Ω → RealSpace d Λ` is *arbitrary*: all the measurability
theorems of this directory hold for every choice of witnesses (they are unique only up to a.e.
equality, which is all that is used).

* `exists_updateData_of_run`: witnesses over a parameter `g`;
* `run_subResid_measVecField`: `run.subResid n (g ω) ν` is a measurable random vector field as
  soon as `f_ν` is;
* `run_upd_eq_loop`: the run's update is *equal* (not only a.e.) to the continuous last pair of the
  generation loop.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ)

omit [MeasurableSpace Ω] in
/-- **Witnesses of `d.update` along a parameter of the realization space.** -/
theorem exists_updateData_of_run {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    {X : Ω' → Realization d} {run : Run d} {N : ℕ} (hrun : IsRunUpTo p kit P X run N) (hn : n < N)
    (g : Ω → RealSpace d p.Lam) :
    ∃ dt : Ω → UpdateData d,
      (∀ ω, IsUpdateData p kit (dt ω) n (run.sigma n)
        ((RepairCtx.ofRun p (good p kit run) run (g ω).1).mask n) (run.state n (g ω).1)
        (g ω).1) ∧
      (∀ ω, (run.upd n (g ω).1).IsRepresentative) ∧
      (∀ ω, ∀ ν ≤ nSub d, run.subResid n (g ω).1 ν =ᵐ[volume] (dt ω).f ν) ∧
      (∀ ω, (run.upd n (g ω).1).rho =ᵐ[volume] (dt ω).rhoSeq (n - 8)) ∧
      (∀ ω, (run.upd n (g ω).1).h =ᵐ[volume] (dt ω).hSeq (n - 8)) ∧
      (∀ ω, ∀ k ≤ n - 8, Continuous ((dt ω).rhoSeq k) ∧ Continuous ((dt ω).hSeq k)) := by
  have h : ∀ ω, ∃ dat : UpdateData d,
      IsUpdateData p kit dat n (run.sigma n)
        ((RepairCtx.ofRun p (good p kit run) run (g ω).1).mask n) (run.state n (g ω).1)
        (g ω).1 ∧
      (run.upd n (g ω).1).IsRepresentative ∧
      (∀ ν ≤ nSub d, run.subResid n (g ω).1 ν =ᵐ[volume] dat.f ν) ∧
      (run.upd n (g ω).1).rho =ᵐ[volume] dat.rhoSeq (n - 8) ∧
      (run.upd n (g ω).1).h =ᵐ[volume] dat.hSeq (n - 8) ∧
      ∀ k ≤ n - 8, Continuous (dat.rhoSeq k) ∧ Continuous (dat.hSeq k) := by
    intro ω
    obtain ⟨hrep, dat, hdat, hf, hrho, hh, hc⟩ := (hrun.step n hn (g ω).1 (g ω).2).1
    exact ⟨dat, hdat, hrep, hf, hrho, hh, hc⟩
  choose dt h1 h2 h3 h4 h5 h6 using h
  exact ⟨dt, h1, h2, h3, h4, h5, h6⟩

/-- **The substep residuals of the run are measurable** whenever the witnesses `f_ν` are. -/
theorem run_subResid_measVecField {run : Run d} {g : Ω → RealSpace d p.Lam}
    {dt : Ω → UpdateData d} {ν : ℕ} (hν : ν ≤ nSub d)
    (hf : MeasVecField (fun ω x => (dt ω).f ν x))
    (hag : ∀ ω, ∀ ν ≤ nSub d, run.subResid n (g ω).1 ν =ᵐ[volume] (dt ω).f ν) :
    MeasVecField (fun ω x => run.subResid n (g ω).1 ν x) :=
  hf.congr fun ω => (hag ω ν hν).symm

omit [MeasurableSpace Ω] in
/-- **The run's update is the continuous last pair of the generation loop.** -/
theorem run_upd_eq_loop {run : Run d} {g : Ω → RealSpace d p.Lam} {dt : Ω → UpdateData d}
    (hcont : ∀ ω, ∀ k ≤ n - 8, Continuous ((dt ω).rhoSeq k) ∧ Continuous ((dt ω).hSeq k))
    (hrep : ∀ ω, (run.upd n (g ω).1).IsRepresentative)
    (hrho : ∀ ω, (run.upd n (g ω).1).rho =ᵐ[volume] (dt ω).rhoSeq (n - 8))
    (hh : ∀ ω, (run.upd n (g ω).1).h =ᵐ[volume] (dt ω).hSeq (n - 8)) (ω : Ω) :
    (run.upd n (g ω).1).rho = (dt ω).rhoSeq (n - 8) ∧ (run.upd n (g ω).1).h = (dt ω).hSeq (n - 8) :=
  ⟨(Continuous.ae_eq_iff_eq volume (hrep ω).1 (hcont ω _ le_rfl).1).1 (hrho ω),
    (Continuous.ae_eq_iff_eq volume (hrep ω).2.1 (hcont ω _ le_rfl).2).1 (hh ω)⟩

end IsotropicDrift.Proofs.UpdateMeasStep

end
