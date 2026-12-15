/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.StageCov
public import IsotropicDrift.Proofs.UpdateCovarianceClose.Plumb
import IsotropicDrift.Proofs.ContrLocality.Covariance
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Covariance of the stage test `𝒯_n` (Section 4, Section 11)

`stageTest_covariant_of_cell_move`: the family `(z, ω) ↦ ω ∈ Ω_Λ ∧ 𝒯_n(z)(ω)` is covariant
(`IsCovariantEvents`), the second clause of the statement `update_d`: the contraction test is covariant by
`isCovariantEvents_contrTest`, the substep tests by `substepAt_move_iff` and `covariantEvents_of_motion`.
The hypotheses are those of `substepAt_move_iff`; `h_cell_move` (the cell solutions of Section 11 move
with the realization) is the only statement not proved.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

private theorem space_shift_iff {Lam : ℝ} {ω : Realization d} (z : Fin d → ℤ) :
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

private theorem space_perm_iff {Lam : ℝ} {ω : Realization d} {R : PDE.Mat d}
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

theorem stageTest_covariant_of_cell_move (hd : 3 ≤ d)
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
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) := by
  refine ForConstructionsK.mono (substepAt_move_iff hd h_update_exists_unique h_linbd h_linreg
    h_cell_move) ?_
  intro p kit Ω _ P X hmove run n hrun hIH hupd
  have hc := isCovariantEvents_contrTest hrun (hIH n le_rfl)
  have hpl := covariantEvents_of_motion (hIH n le_rfl)
    (fun w ω => ∀ ν < nSub d, substepAt p kit run n ν (fun j _ => good p kit run j) w ω)
    (fun g ω ω' hω hω' M w => forall_congr' fun ν => forall_congr' fun hν =>
      hmove run n hrun hIH hupd g ω ω' hω hω' M ν hν w)
  constructor
  · intro z y ω
    show (InRealizationSpace p.Lam (ω.shift z) ∧ stageTest p kit run n y (ω.shift z)) ↔
      (InRealizationSpace p.Lam ω ∧ stageTest p kit run n (y + z) ω)
    rw [space_shift_iff z]
    refine and_congr_right fun hω => ?_
    exact and_congr (hc.1 z y ω) (hpl.1 z y ω hω)
  · intro R hR y y' hy ω
    show (InRealizationSpace p.Lam (ω.perm R) ∧ stageTest p kit run n y (ω.perm R)) ↔
      (InRealizationSpace p.Lam ω ∧ stageTest p kit run n y' ω)
    rw [space_perm_iff hR]
    refine and_congr_right fun hω => ?_
    exact and_congr (hc.2 R hR y y' hy ω) (hpl.2 R hR y y' hy ω hω)

end IsotropicDrift.Construction

end
