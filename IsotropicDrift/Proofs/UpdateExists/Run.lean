/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Proofs.UpdateExists.Recursion
import IsotropicDrift.Proofs.UpdateExists.Mask
import IsotropicDrift.Proofs.UpdateLifts.MaskGeometry
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The linear block of `IsUpdateData` exists along a run (Section 11)

`update_linear_exists` at the state `𝒮(n)` and the mask `𝒫_n^-` of a run through stage `n`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **Existence of the linear block along a run** (Section 11): for a run through stage `n`
satisfying `𝒮(n)` and every realization of the realization space, the data of `d.update` up to and
including `f_{n_sub}`, `φ*`, `∇φ*`, `∇·𝐉_ν`, the linear corrections exist. -/
theorem update_linear_exists_run (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∃ dat : UpdateData d, UpdateLinearBlock p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω := by
  have h₀ : ForParameters fun p : ConstructionParams d => ∀ (c : RepairCtx d) (n : ℕ),
      c.p = p → IsAdmissibleHierarchy p.S n (c.st n).labels →
      IsOpen (c.mask n) ∧
      (∀ D ∈ holes c.p (c.st n).labels, ¬ Disjoint D.carrier (c.mask n) →
        D.carrier ⊆ c.mask n) ∧
      LocallyFinite (fun D : ↥(holes c.p (c.st n).labels) => D.1.carrier) ∧
      (∀ D ∈ holes c.p (c.st n).labels, Disjoint D.carrier (c.mask n) →
        ∀ z ∈ closure (c.mask n), z ∉ closure D.carrier) := by
    refine forParameters_imp (ForHierarchyScales.and (mask_isOpen hd) (mask_geometry hd)).toParameters
      ?_
    intro p ⟨hopen, hgeo⟩ c n hc hH
    exact ⟨hopen p.E p.η p.Lam c n hc hH, hgeo p.E p.η p.Lam c n hc hH⟩
  refine ForConstructionsK.mono (UpdateCleanCell.forConstructionsK_of_forParameters_forParamsK h₀
    (update_linear_exists hd)) ?_
  intro p kit Ω _ P X ⟨h0, h1⟩ run n hrun hIH ω hω
  have hH := (hIH.h2 ω hω).1
  obtain ⟨hopen, hG1, hG2, hG3⟩ := h0 (RepairCtx.ofRun p (good p kit run) run ω) n rfl hH
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  exact h1 n (run.sigma n) _ (run.state n ω) ω hH hω hIH.h3_sigma hopen.measurableSet
    (hrun.state_representative n le_rfl ω) hρ hskew hH3 hG1 hG2 hG3

end IsotropicDrift.Construction

end
