/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.MaskMove
public import IsotropicDrift.Proofs.UpdateCovarianceClose.MotionResid
public import IsotropicDrift.Proofs.UpdateCovarianceClose.PassingPatch
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# The substep tests of the run commute with the motions (Section 11)

`substepAt_move_iff`: for every motion `g`, realizations `ω, ω'` of the realization space with the
stage-`n` data of the run moved by `g` (`RunMoved`), the substep test `𝒯^sub_{n,ν}(g z)` at `ω'` holds
iff `𝒯^sub_{n,ν}(z)` holds at `ω`.

The hypotheses are the statement `update_exists_unique` (the residuals `f_ν` move, by
`update_motion_resid_of_update_unique`, with the passing-hole premises of
`update_passing_patch_of_linbd`), the bounds `h_linbd`, `h_linreg` for that, and `h_cell_move`: the
cell solutions of Section 11 (Dirichlet problems on the cubes `2W` with the free fill of `y ↦ y_k`
as datum) move with the realization. `h_cell_move` is the one statement not proved here.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

theorem substepAt_move_iff (hd : 3 ≤ d)
    (h_update_exists_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
            ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
              UpdateRel p kit n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd' f' →
              upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
              upd'.drho =ᵐ[volume] upd.drho ∧
              (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
              ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν)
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
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh)
    (h_cell_move : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ (g : UpdCovMotion d) (ω ω' : Realization d),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        RunMoved p kit run n g ω ω' →
        ∀ (xW : PDE.Vec d) (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsCellSolution p kit n (run.state n ω) ω xW j u Du →
          ∃ (u' : PDE.Vec d → ℝ) (Du' : PDE.Vec d → PDE.Vec d),
            IsCellSolution p kit n (run.state n ω') ω' (g.T xW) (g.perm j) u' Du' ∧
            ∀ᵐ y ∂(volume : Measure (PDE.Vec d)),
              Du' (g.T y) = g.sgn j • matVecMul g.O (Du y)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (g : UpdCovMotion d) (ω ω' : Realization d),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        RunMoved p kit run n g ω ω' →
        ∀ ν < nSub d, ∀ z : Fin d → ℤ,
          (substepAt p kit run n ν (fun j _ => good p kit run j) (g.lat z) ω' ↔
            substepAt p kit run n ν (fun j _ => good p kit run j) z ω) := by
  intro κ
  have h1 : BAt d _ := (update_motion_resid_of_update_unique hd h_update_exists_unique) κ
  have h2 : BAt d _ := (update_passing_patch_of_linbd hd h_linbd h_linreg) κ
  have h3 : BAt d _ := h_cell_move κ
  refine BAt.mono ((h1.and h2).and h3) ?_
  intro K E α S η ⟨⟨hmot, hpass⟩, hcell⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit
    hkit run n hrun hIH hupd g ω ω' hω hω' M ν hν z
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hmot' := hmot Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hpass' := hpass Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hcell' := hcell Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hΦ : ∀ x y : PDE.Vec d, vecEuclideanNorm x = vecEuclideanNorm y →
      kit.mollifier x = kit.mollifier y := by
    rw [hkit.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec.2.1
  have hπ : ∀ (g : UpdCovMotion d) (x : PDE.Vec d),
      kit.partition (matVecMul g.O x) = kit.partition x := by
    intro g x
    rw [hkit.2.2.2.2.2.2.2.2]
    exact κ.partition_spec.2.1 g.O g.signed x
  have fwd : ∀ (g : UpdCovMotion d) (ω ω' : Realization d), InRealizationSpace p.Lam ω →
      InRealizationSpace p.Lam ω' → RunMoved p kit run n g ω ω' → ∀ z : Fin d → ℤ,
      substepAt p kit run n ν (fun j _ => good p kit run j) z ω →
      substepAt p kit run n ν (fun j _ => good p kit run j) (g.lat z) ω' := by
    intro g ω ω' hω hω' M z h
    have hf := (hmot' run n hrun hIH hupd g ω ω' hω hω' M.a M.b M.labels M.rho M.h M.pending
      M.good (hpass' run n hrun hIH hupd ω hω)).2.2 ν hν.le
    exact substepAt_move p kit run n ν g hΦ (hπ g)
      (mask_move_of_runMoved (by omega) hrun (hIH n le_rfl) hω hω' M) hf
      (hcell' run n hrun hIH g ω ω' hω hω' M) z h
  refine ⟨fun h => ?_, fwd g ω ω' hω hω' M z⟩
  have := fwd g.inv ω' ω hω' hω M.inv (g.lat z) h
  rwa [g.inv_lat_lat] at this

end IsotropicDrift.Construction

end
