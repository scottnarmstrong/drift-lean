/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.SubstepMove
public import IsotropicDrift.Proofs.UpdateCovariance.Mask
public import IsotropicDrift.Proofs.UpdateCovariance.Data
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.RunObligations.Prefix

/-!
# The substep tests of the run under a motion (Section 11)

`substepAt_move`: the substep test `substepAt` of the run at `ω'` is the moved test at `ω`, when the
state, the mask `𝒫_n^-` and the residual `f_ν` move (the last two by `mask_move` and
`update_motion_resid_of_update_unique`), and the cell solutions move (`hsol`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

/-- The mask read by `substepAt` is the mask `𝒫_n^-` of the step relation. -/
theorem substepAt_mask_eq (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (ω : Realization d) :
    (RepairCtx.ofRun p
      (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False) run ω).mask n =
    (RepairCtx.ofRun p (good p kit run) run ω).mask n :=
  RepairCtx.mask_congr_prefix (n := n)
    (c := RepairCtx.ofRun p
      (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False) run ω)
    (c' := RepairCtx.ofRun p (good p kit run) run ω) rfl rfl (fun _ _ => rfl)
    (fun j hj => funext fun w => by simp only [RepairCtx.ofRun, hj, dite_true]) (fun _ _ => rfl)

/-- **The substep test of the run moves with the motion** (Section 11). -/
theorem substepAt_move (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n ν : ℕ)
    (g : UpdCovMotion d) {ω ω' : Realization d}
    (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y → kit.mollifier x = kit.mollifier y)
    (hπ : ∀ x, kit.partition (matVecMul g.O x) = kit.partition x)
    (hmask : (RepairCtx.ofRun p (good p kit run) run ω').mask n =
      g.T '' (RepairCtx.ofRun p (good p kit run) run ω).mask n)
    (hf : run.subResid n ω' ν =ᵐ[volume] actVec g.O g.z (run.subResid n ω ν))
    (hsol : ∀ (xW : Vec d) (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsCellSolution p kit n (run.state n ω) ω xW j u Du →
      ∃ (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
        IsCellSolution p kit n (run.state n ω') ω' (g.T xW) (g.perm j) u' Du' ∧
        ∀ᵐ y ∂(volume : Measure (Vec d)), Du' (g.T y) = g.sgn j • matVecMul g.O (Du y))
    (z : Fin d → ℤ)
    (h : substepAt p kit run n ν (fun j _ => good p kit run j) z ω) :
    substepAt p kit run n ν (fun j _ => good p kit run j) (g.lat z) ω' := by
  unfold substepAt at h ⊢
  rw [substepAt_mask_eq] at h ⊢
  rw [hmask]
  exact g.substepTest_move p kit hΦ hπ n ν hf hsol z h

end IsotropicDrift.Construction

end
