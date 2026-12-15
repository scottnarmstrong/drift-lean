/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Proofs.Unit.Trace
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# Every continuous unit-trace solution is the bundled one

If a bundled adjoint solution with unit trace and a continuous representative has a property
`Good`, every continuous solution of the representative-level problem (Section 13) agrees with it
on the repair ball, hence has the same pointwise bounds (Section 13).
-/

public section

open PDE MeasureTheory Set
open IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Transport of pointwise bounds from the bundled solution to a continuous solution. -/
theorem unitB_unique_rep (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (W : Set (Vec d))
    (hW : W = repairBall γ) (hd : 3 ≤ d) {κ M : ℝ} (hκ : 0 < κ)
    (ha : AEStronglyMeasurable (c.aNew n) (volumeOn W))
    (hM : ∀ᵐ x ∂volumeOn W, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c.aNew n x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hEll : ∀ᵐ x ∂volumeOn W, ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (c.aNew n x) ξ))
    (hF : ∀ i : Fin d, MemLp (fun x => (c.theta n γ x • c.eNew n x) i) (2 * d : ℕ) (volumeOn W))
    (Good : H1Function W → Prop)
    (hex : ∃ u₀ : H1Function W, MemH10 W (fun x => u₀ x - 1) ∧
      IsWeakAdjointSol (c.aNew n) (fun x => c.theta n γ x • c.eNew n x) W u₀ ∧
      ContinuousOn u₀.toFun W ∧ Good u₀)
    (u : Vec d → ℝ) (du : Vec d → Vec d)
    (hu : c.IsUnitSolution n γ u du) (hcont : ContinuousOn u (repairBall γ)) :
    ∃ u₀ : H1Function W, Good u₀ ∧ ∀ x ∈ W, u x = u₀.toFun x := by
  subst hW
  obtain ⟨u₀, htrace, hsol, hc₀, hgood⟩ := hex
  have hu₀ := RepairCtx.isUnitSolution_of_h1 c n γ htrace hsol
  have hae := (c.unitSolution_ae_eq n γ hd hκ ha hM hEll hF hu hu₀).1
  exact ⟨u₀, hgood, fun x hx =>
    Measure.eqOn_open_of_ae_eq hae (isOpen_eBall _ _) hcont hc₀ hx⟩

end IsotropicDrift.Construction

end
