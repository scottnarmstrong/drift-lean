/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.CellMoveDet
public import IsotropicDrift.Proofs.UpdateCovarianceClose.RunMoved
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# The cell solutions move with the realizations of a run (Section 11)

`cell_move_of_run`: the statement `h_cell_move` of `substepAt_move_iff`: for the realizations `ω, ω'`
of the realization space with the stage-`n` data of the run moved by `g` (`RunMoved`), the cell
solution on `2W` for `ω` is carried to the cell solution of the moved cell for `ω'`, with the
gradient `±O ∇u (g⁻¹ ·)`. It is `cell_move_det` under the prefix `ForConstructionsK`, with the
admissibility of the hierarchies from the induction hypothesis.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

/-- A statement about the parameters and the kit holds under `ForConstructionsK`; the constant of
`ForParamsK` is forgotten. -/
theorem forConstructionsK_of_forParamsK {Ψ : ConstructionParams d → Kit d → Prop}
    (h : ForParamsK fun _ _ p kit => Ψ p kit) :
    ForConstructionsK fun p kit _ _ _ _ => Ψ p kit := by
  intro κ
  obtain ⟨C, _, hC⟩ := h κ
  unfold EventuallyDim at hC ⊢
  filter_upwards [hC] with γA b
  filter_upwards [b] with cEff b
  filter_upwards [b] with rSep b
  filter_upwards [b] with cShell b
  filter_upwards [b] with cB b
  filter_upwards [b] with cCap b
  filter_upwards [b] with cDep b
  filter_upwards [b] with c0 b
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize b K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  unfold EventuallyScales at b ⊢
  filter_upwards [b] with m b
  filter_upwards [b] with η b
  intro S hS Lam hL1 hL2 Ω _ P _ a' bs henv hst hell hsd hsym kit hkit
  exact b S hS Lam hL1 hL2 kit hkit

/-- **The cell solutions move with the realizations of a run** (Section 11): the input `h_cell_move`
of `substepAt_move_iff`. -/
theorem cell_move_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ (g : UpdCovMotion d) (ω ω' : Realization d),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        RunMoved p kit run n g ω ω' →
        ∀ (xW : PDE.Vec d) (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsCellSolution p kit n (run.state n ω) ω xW j u Du →
          ∃ (u' : PDE.Vec d → ℝ) (Du' : PDE.Vec d → PDE.Vec d),
            IsCellSolution p kit n (run.state n ω') ω' (g.T xW) (g.perm j) u' Du' ∧
            ∀ᵐ y ∂(volume : Measure (PDE.Vec d)),
              Du' (g.T y) = g.sgn j • matVecMul g.O (Du y) := by
  refine ForConstructionsK.mono (forConstructionsK_of_forParamsK (cell_move_det hd)) ?_
  intro p kit Ω _ P X hdet run n _ hIH g ω ω' hω hω' M xW j u Du hcell
  have hI := hIH n le_rfl
  exact hdet n g (run.state n ω) (run.state n ω') ω ω' (hI.h2 ω hω).1 (hI.h2 ω' hω').1
    ⟨M.a, M.b, M.labels, M.rho, M.h⟩ xW j u Du hcell

end IsotropicDrift.Construction

end
