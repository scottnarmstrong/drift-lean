/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Final
public import IsotropicDrift.Proofs.UpdateExists.RegPos
import IsotropicDrift.Proofs.UpdateExists.Mask
import IsotropicDrift.Proofs.UpdateLifts.MaskGeometry
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The linear half of `d.update` along a run: existence, uniqueness, regularity (Section 11)

`update_linear_well_posed_run`: for a run through stage `n` satisfying `𝒮(n)` and every
realization of the realization space, there is data satisfying the linear block of `IsUpdateData`;
any two such data have a.e. equal `f_ν`, trials, currents, linear corrections and linear pair; and
the linear pair `(ρ_lin, h_lin)` of any such data has a positive, skew, continuous representative
in `W^{1,2d}_loc` (`FieldPair.IsRepresentative`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The linear half of `d.update` is well posed along a run** (Section 11). -/
theorem update_linear_well_posed_run (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        (∃ dat : UpdateData d, UpdateLinearBlock p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) ∧
        (∀ dat dat' : UpdateData d,
          UpdateLinearBlock p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
          UpdateLinearBlock p kit dat' n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
          LinearAE p kit dat dat' n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) ∧
        ∀ dat : UpdateData d,
          UpdateLinearBlock p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
          ∃ F : FieldPair d, F.IsRepresentative ∧
            F.rho =ᵐ[volume] rhoLin p dat n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
            F.h =ᵐ[volume] hLin p kit dat n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
            (∀ x, IsSkew (F.h x)) ∧ ∀ x, 0 < F.rho x := by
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
    (linb_forParamsK_and_indep (linb_forParamsK_and_indep (update_linear_exists hd)
      (update_linear_unique_pair hd)) (update_linear_regular_pos hd))) ?_
  intro p kit Ω _ P X ⟨h0, ⟨h1, h2⟩, h3⟩ run n hrun hIH ω hω
  have hH := (hIH.h2 ω hω).1
  obtain ⟨hopen, hG1, hG2, hG3⟩ := h0 (RepairCtx.ofRun p (good p kit run) run ω) n rfl hH
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  have hrep := hrun.state_representative n le_rfl ω
  refine ⟨h1 n (run.sigma n) _ (run.state n ω) ω hH hω hIH.h3_sigma hopen.measurableSet hrep hρ
    hskew hH3 hG1 hG2 hG3, fun dat dat' hb hb' => ?_, fun dat hb => ?_⟩
  · exact h2 n (run.sigma n) _ (run.state n ω) ω dat dat' hH hω hIH.h3_sigma hopen.measurableSet
      hrep hρ hskew hH3 hG1 hG2 hG3 hb hb'
  · exact h3 n (run.sigma n) _ (run.state n ω) ω dat hH hω hIH.h3_sigma hopen.measurableSet hrep
      hρ hskew hH3 hb

end IsotropicDrift.Construction

end
