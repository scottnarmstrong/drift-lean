/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.Reflect
public import IsotropicDrift.Proofs.UpdateDSymm.CellMove
public import IsotropicDrift.Proofs.UpdateCovarianceClose.Stage
import IsotropicDrift.Proofs.UpdateD.CellMassUnique
import IsotropicDrift.Proofs.UpdateCells.Theorems
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# The cell masses are odd under the inversion through the cell centre (Section 11)

`cell_mass_odd` is the input `hodd` of `update_d_of_inputs` (`UpdateD.Final`): the cell mass `Y_W` of
the realization `(ω^{-1})(· - 2 x_W)` is `-Y_W`. The cell centre `x_W = z + H k`, `H = 3^{m_{n+1}}`, is a
lattice point (so `2 x_W ∈ ℤ^d` and the inversion `y ↦ -y + 2 x_W` is an admissible motion). The
residual, the mask and the cell solutions move (`update_motion_resid_of_update_unique`,
`mask_move_of_runMoved`, `cell_move_det`), the cell mass moves to `O Y_W = -Y_W`
(`isCellMass_move`), and the cell mass is unique (`isCellMass_unique`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance IsotropicDrift.UpdateD PDE

variable {d : ℕ}

theorem cellCenter_eq_latticePoint (p : ConstructionParams d) (n : ℕ) (z k : Fin d → ℤ) :
    cellCenter p n z k = latticePoint (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) := by
  funext i
  simp [cellCenter, latticePoint, ConstructionParams.rShifted]

theorem cell_mass_odd (hd : 3 ≤ d)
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
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, ∀ (z k : Fin d → ℤ) (ω : RealSpace d p.Lam) (Y₁ Y₂ : PDE.Vec d),
        IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run ω.1).mask n) (run.state n ω.1) ω.1 (run.subResid n ω.1 ν)
          (cellCenter p n z k) Y₁ →
        IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1)).mask n)
          (run.state n (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1))
          (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1)
          (run.subResid n (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1) ν)
          (cellCenter p n z k) Y₂ → Y₂ = -Y₁ := by
  intro κ
  have h1 : BAt d _ := (update_motion_resid_of_update_unique hd h_update_exists_unique) κ
  have h2 : BAt d _ := (update_passing_patch_of_linbd hd h_linbd h_linreg) κ
  have h3 : BAt d _ := (forConstructionsK_of_forParamsK (IsotropicDrift.UpdateCells.cell_solution_exists_unique hd)) κ
  have h4 : BAt d _ := (forConstructionsK_of_forParamsK (cell_move_det hd)) κ
  refine BAt.mono (((h1.and h2).and h3).and h4) ?_
  intro K E α S η ⟨⟨⟨hmot, hpass⟩, hsolv⟩, hcell⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale
    hsym kit hkit run n hrun hIH _ hupd ν hν z k ω Y₁ Y₂ h₁ h₂
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hmot' := hmot Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hpass' := hpass Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hsolv' := hsolv Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hcell' := hcell Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit
  have hπ : ∀ (g : UpdCovMotion d) (x : PDE.Vec d),
      kit.partition (matVecMul g.O x) = kit.partition x := by
    intro g x
    rw [hkit.2.2.2.2.2.2.2.2]
    exact κ.partition_spec.2.1 g.O g.signed x
  have hkitpart : kit.partition = κ.partition := hkit.2.2.2.2.2.2.2.2
  set w : Fin d → ℤ := fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i with hw
  have hω := ω.2
  have hω' : InRealizationSpace p.Lam (reflectR w ω.1) := inRealizationSpace_reflectR ω.2 w
  have M : RunMoved p kit run n (reflMotion w) ω.1 (reflectR w ω.1) :=
    runMoved_reflect (hIH n le_rfl) w ω.1
  have hI := hIH n le_rfl
  have hf := (hmot' run n hrun hIH hupd (reflMotion w) ω.1 (reflectR w ω.1) hω hω' M.a M.b
    M.labels M.rho M.h M.pending M.good (hpass' run n hrun hIH hupd ω.1 hω)).2.2 ν hν.le
  have hsol : ∀ (xW : Vec d) (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsCellSolution p kit n (run.state n ω.1) ω.1 xW j u Du →
      ∃ (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
        IsCellSolution p kit n (run.state n (reflectR w ω.1)) (reflectR w ω.1)
          ((reflMotion w).T xW) ((reflMotion w).perm j) u' Du' ∧
        ∀ᵐ y ∂(volume : Measure (Vec d)),
          Du' ((reflMotion w).T y) =
            (reflMotion w).sgn j • matVecMul (reflMotion w).O (Du y) :=
    fun xW j u Du hc => hcell' n (reflMotion w) (run.state n ω.1) (run.state n (reflectR w ω.1))
      ω.1 (reflectR w ω.1) (hI.h2 ω.1 hω).1 (hI.h2 _ hω').1
      ⟨M.a, M.b, M.labels, M.rho, M.h⟩ xW j u Du hc
  have hmask := mask_move_of_runMoved (by omega) hrun hI hω hω' M
  rw [substepAt_mask_eq] at h₁ h₂
  have hmv := (reflMotion w).isCellMass_move p kit (hπ (reflMotion w)) n ν hf (hsol _) h₁
  rw [← hmask, cellCenter_eq_latticePoint, reflMotion_T_center] at hmv
  have hO : matVecMul (reflMotion w).O Y₁ = -Y₁ := by
    rw [reflMotion_O]
    change Matrix.mulVec (-1 : PDE.Mat d) Y₁ = -Y₁
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hO] at hmv
  rw [cellCenter_eq_latticePoint] at h₂
  obtain ⟨-, -, hρ, hskew, -⟩ := hI.h3 _ hω'
  have hrep := hrun.state_representative n le_rfl (reflectR w ω.1)
  exact (isCellMass_unique p kit κ.partition_spec hkitpart n ν _ _ _ _ _
    (IsotropicDrift.UpdateCells.cellSide_pos p n) (fun j u Du u' Du' hs hs' =>
      ((hsolv' n _ _ _ (hI.h2 _ hω').1 hω' hrep hρ hskew j).2 u Du u' Du' hs hs').2) hmv h₂).symm

end IsotropicDrift.Construction

end
