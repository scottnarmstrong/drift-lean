/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.SubstepOff
public import IsotropicDrift.Proofs.UpdateDSymm.MoveData
public import IsotropicDrift.Proofs.UpdateCovarianceClose.Stage
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Covariance of the substep tests (Section 11, Section 13)

`substep_covariant` is the input `hsubcov` of `update_d_of_inputs` (`UpdateD.Final`): the substep
tests `𝒯^sub_{n,ν}` are covariant under the integer translations and the signed permutations on the
realization space (from `substepAt_move_iff`), and, when the residuals vanish off the realization
space, on all realizations (from `substepAt_iff_off`: off the space the states are initial and the
mask is a function of the good events and of the drift, which move with the realization).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

private theorem subcov_space_shift_iff {Lam : ℝ} {ω : Realization d} (z : Fin d → ℤ) :
    InRealizationSpace Lam (ω.shift z) ↔ InRealizationSpace Lam ω := by
  refine ⟨fun h => ?_, fun h => Cover.inRealizationSpace_shift h z⟩
  have h' := Cover.inRealizationSpace_shift h (-z)
  have hz : ∀ x : Vec d, x + latticePoint (-z) + latticePoint z = x := by
    intro x
    funext i
    change x i + (((-z) i : ℤ) : ℝ) + ((z i : ℤ) : ℝ) = x i
    rw [Pi.neg_apply, Int.cast_neg]
    ring
  have e : (ω.shift z).shift (-z) = ω := by
    cases ω with
    | mk a b =>
      change (⟨fun x => a (x + latticePoint (-z) + latticePoint z),
        fun m x => b m (x + latticePoint (-z) + latticePoint z)⟩ : Realization d) = ⟨a, b⟩
      simp only [hz]
  rwa [e] at h'

private theorem subcov_space_perm_iff {Lam : ℝ} {ω : Realization d} {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) :
    InRealizationSpace Lam (ω.perm R) ↔ InRealizationSpace Lam ω := by
  refine ⟨fun h => ?_, fun h => existsrun_inRealizationSpace_perm h hR⟩
  have hRt : Homogenization.IsSignedPermutationMatrix R.transpose := hR.transpose
  have h' := existsrun_inRealizationSpace_perm h hRt
  have hRR : R * R.transpose = 1 := hR.mul_transpose_self
  have hv : ∀ x : Vec d, matVecMul R (matVecMul R.transpose x) = x := fun x => by
    change Matrix.mulVec R (Matrix.mulVec R.transpose x) = x
    rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  have e : (ω.perm R).perm R.transpose = ω := by
    cases ω with
    | mk a b =>
      change (⟨fun x => R.transpose.transpose * (R.transpose * a (matVecMul R (matVecMul
          R.transpose x)) * R) * R.transpose,
        fun m x => matVecMul R.transpose.transpose (matVecMul R.transpose (b m (matVecMul R
          (matVecMul R.transpose x))))⟩ : Realization d) = ⟨a, b⟩
      simp only [Matrix.transpose_transpose, hv]
      have ea : (fun x => R * (R.transpose * a x * R) * R.transpose) = a := by
        funext x
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.mul_assoc,
          hRR, Matrix.mul_one]
      simp only [ea]
  rwa [e] at h'

theorem substep_covariant (hd : 3 ≤ d)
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
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧
        ∀ ν < nSub d, substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (fun z ω => ∀ ν < nSub d,
          substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z ω)) := by
  refine ForConstructionsK.mono ((substepAt_move_iff hd h_update_exists_unique h_linbd h_linreg
    (cell_move_of_run hd)).and (substepAt_iff_off hd)) ?_
  intro p kit Ω _ P X ⟨hmove, hoffiff⟩ run n hrun hIH _ hupd
  have hpl := covariantEvents_of_motion (hIH n le_rfl)
    (fun w ω => ∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) w ω)
    (fun g ω ω' hω hω' M w => forall_congr' fun ν => forall_congr' fun hν =>
      hmove run n hrun hIH hupd g ω ω' hω hω' M ν hν w)
  refine ⟨⟨?_, ?_⟩, fun hoff => ⟨?_, ?_⟩⟩
  · intro z y ω
    show (InRealizationSpace p.Lam (ω.shift z) ∧ ∀ ν < nSub d,
        substepAt p kit run n ν (fun j _ => good p kit run j) y (ω.shift z)) ↔
      (InRealizationSpace p.Lam ω ∧ ∀ ν < nSub d,
        substepAt p kit run n ν (fun j _ => good p kit run j) (y + z) ω)
    rw [subcov_space_shift_iff z]
    exact and_congr_right fun hω => hpl.1 z y ω hω
  · intro R hR y y' hy ω
    show (InRealizationSpace p.Lam (ω.perm R) ∧ ∀ ν < nSub d,
        substepAt p kit run n ν (fun j _ => good p kit run j) y (ω.perm R)) ↔
      (InRealizationSpace p.Lam ω ∧ ∀ ν < nSub d,
        substepAt p kit run n ν (fun j _ => good p kit run j) y' ω)
    rw [subcov_space_perm_iff hR]
    exact and_congr_right fun hω => hpl.2 R hR y y' hy ω hω
  · intro z y ω
    show (∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) y (ω.shift z)) ↔
      ∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) (y + z) ω
    by_cases hω : InRealizationSpace p.Lam ω
    · exact hpl.1 z y ω hω
    · have hω' : ¬ InRealizationSpace p.Lam (ω.shift z) := fun h =>
        hω ((subcov_space_shift_iff z).mp h)
      refine forall_congr' fun ν => forall_congr' fun _ => ?_
      have h := hoffiff run n hrun hIH hoff (shiftMotion z) ω (ω.shift z) hω hω'
        (fun h hh => runMoved_shift (hIH h hh) z ω) ν (y + z)
      rwa [shiftMotion_lat] at h
  · intro R hR y y' hy ω
    show (∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) y (ω.perm R)) ↔
      ∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) y' ω
    by_cases hω : InRealizationSpace p.Lam ω
    · exact hpl.2 R hR y y' hy ω hω
    · have hω' : ¬ InRealizationSpace p.Lam (ω.perm R) := fun h =>
        hω ((subcov_space_perm_iff hR).mp h)
      refine forall_congr' fun ν => forall_congr' fun _ => ?_
      have h := hoffiff run n hrun hIH hoff (permMotion R hR) ω (ω.perm R) hω hω'
        (fun h hh => runMoved_perm (hIH h hh) R hR ω) ν y'
      rwa [permMotion_lat R hR y y' hy] at h

end IsotropicDrift.Construction

end
