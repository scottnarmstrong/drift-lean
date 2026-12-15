/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareB.CellFactsDet
public import IsotropicDrift.Proofs.UpdateCompareB.Prefix
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Proofs.UpdateCleanCell.Main
import IsotropicDrift.Proofs.UpdateCompareB.MassData
import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Proofs.UpdateRecords.Items
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.UpdateCleanCell.Floor
import IsotropicDrift.Proofs.UpdateCleanCell.Coefficient
import IsotropicDrift.Proofs.UpdateLifts.MaskGeometry
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InductionStep.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.UpdateCells.Theorems
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell facts under the construction prefix (Section 11)

`cmpb_cell_data_exists`: for every choice of slopes `p_k` there are `u k`, `Du k` which on every clean
cell are the cell solution for `p_k` (`IsCellSolutionFor`) and on every cell inside `𝒫_n^-` are
`p_k · y` and `p_k`.

`cmpb_cell_facts`: on `𝒢_{n+1}(z)`, for every such choice of cell data, the four hypotheses of
`s2b_e_upd_local` hold on the cells of `𝒮'`, with an energy constant `C_E` chosen after the kit
constants: the energy bound `e.upd.energy` (`UpdateCells.cell_energy`), the clean-cell estimate
`e.upd.H` (`UpdateCleanCell.clean_cell_estimate`), whose premises (R1), (R6), (R7) and the floor
`ρ_n ≥ r^{-δ₁}` on the holes meeting a clean cell are provided by the library records
(`update_record_pending`, `update_record_good`, `update_record_selected`, `floor_of_selected`,
`mask_geometry`).  The only geometric premise is `U = B_{6S}(z₀) ⊆ z + 56 T □₀`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- **The cell data exist** (Section 11): the solutions `u_{W,p}` on the clean cells and
`p · y` on the cells in `𝒫_n^-`. -/
theorem cmpb_cell_data_exists (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (Pm : Set (Vec d))
      (z z0 : Fin d → ℤ) (pk : (Fin d → ℤ) → Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      ∃ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
        ∀ k ∈ cmpCells p n ν z z0 Pm,
          (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
            UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k) (pk k) (u k) (Du k)) ∧
          (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
            u k = vecDot (pk k) ∧ Du k = fun _ => pk k) := by
  refine cmpb_forParamsK_mono (UpdateCells.cell_solution_for_exists_unique hd) ?_
  rintro κ C p kit - hEU n ν st ω Pm z z0 pk hadm hω hrep hρ hskew
  have hk : ∀ k : Fin d → ℤ, ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k) (pk k) u Du) ∧
      (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
        u = vecDot (pk k) ∧ Du = fun _ => pk k) := by
    intro k
    by_cases hc : Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm
    · obtain ⟨u, Du, h⟩ := (hEU n st ω (cellCenter p n z k) hadm hω hrep hρ hskew (pk k)).1
      refine ⟨u, Du, fun _ => h, fun hm => ?_⟩
      exfalso
      have hH : 0 < p.rShifted (n + 1) := by
        unfold ConstructionParams.rShifted
        positivity
      have hx := cmpb_mem_cube_self (cellCenter p n z k) (by linarith only [hH] : 0 < 2 * p.rShifted (n + 1))
      exact (Set.disjoint_left.mp hc) hx (hm hx)
    · exact ⟨vecDot (pk k), fun _ => pk k, fun h => absurd h hc, fun _ => ⟨rfl, rfl⟩⟩
  choose u Du h using hk
  exact ⟨u, Du, fun k _ => h k⟩

private theorem cmpb_isRunUpTo_of_succ {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (h : IsRunUpTo p kit P X run (n + 1)) : IsRunUpTo p kit P X run n where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun i hi => h.sigma_succ i (hi.trans (Nat.lt_succ_self n))
  step := fun i hi => h.step i (hi.trans (Nat.lt_succ_self n))
  off := fun i hi => h.off i (hi.trans (Nat.lt_succ_self n))
  state_representative := fun i hi => h.state_representative i (hi.trans (Nat.le_succ n))
  upd_representative := fun i hi => h.upd_representative i (hi.trans (Nat.lt_succ_self n))

/-- **The four cell facts** (Section 11).  Under the construction prefix, with an energy constant `CE`
chosen after the kit constants, `(3/2)^{d/2} ≤ CE`: on `𝒢_{n+1}(z)`, for every `z₀` with
`U = B_{6S}(z₀) ⊆ z + 56 T □₀`, every field `F` and every cell data `(u k, Du k)` which are the cell
solution for the slope `p_W = cmpSlope H F x_W` on the clean cells of `𝒮'` and `p_W · y` on the cells
in `𝒫_n^-`, the four hypotheses of `s2b_e_upd_local` on the cells hold, for the state `𝒮(n)`, the
trial coefficient with `σ_n` and the mask `𝒫_n^-` of the run. -/
theorem cmpb_cell_facts (hd : 3 ≤ d) :
    ForConstructionsKC fun CE p kit _ _ P X =>
      Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ CE ∧
      ∀ (run : Run d) (n ν : ℕ), IsRunUpTo p kit P X run (n + 1) →
        InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ z z0 : Fin d → ℤ, good p kit run (n + 1) z ω →
        eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ⊆
          cube (latticePoint z) (56 * p.S.r (n + 1)) →
        ∀ (st : State d) (σ : ℝ) (Pm : Set (Vec d)), st = run.state n ω → σ = run.sigma n →
        Pm = (RepairCtx.ofRun p (good p kit run) run ω).mask n →
        ∀ (F : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
        (∀ k ∈ cmpCells p n ν z z0 Pm,
          (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
            UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k)
              (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) (u k) (Du k)) ∧
          (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
            u k = vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ∧
            Du k = fun _ => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))) →
        (∀ k ∈ cmpCells p n ν z z0 Pm,
          MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) ∧
          VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Du k) ∧
          HasWeakGradientOn (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (u k) (Du k)) ∧
        (∀ k ∈ cmpCells p n ν z z0 Pm,
          ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
            ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
              vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y)) (ψ.toH1Function.grad y) = 0) ∧
        (∀ k ∈ cmpCells p n ν z z0 Pm,
          vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * p.rShifted (n + 1)))
              (vecIndicator (Vext p st.labels) (Du k)) ≤
            ENNReal.ofReal (CE *
              vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) *
              Real.sqrt (p.rShifted (n + 1) ^ d))) ∧
        (∀ k ∈ cmpCells p n ν z z0 Pm,
          avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
              (fun x => |u k x - vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) ≤
            ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
              vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))) := by
  have hA := UpdateCleanCell.clean_cell_estimate hd
  have hB1 := update_record_pending (d := d)
  have hB2 := update_record_good (d := d)
  have hB3 := update_record_selected (d := d)
  have hC := forConstructionsK_of_forParameters (UpdateCleanCell.forParameters_cleanCellParams hd)
  have hM := forConstructionsK_of_forParameters (ForHierarchyScales.toParameters (mask_geometry hd))
  have hE : ForConstructionsKC (d := d) fun CE p kit _ _ _ _ => Real.sqrt ((3 / 2 : ℝ) ^ d) ≤ CE ∧
      UpdateD.CellEnergyAt p kit CE := by
    refine cmpb_forConstructionsKC_of_forParamsK_fun (fun C => max C (Real.sqrt ((3 / 2 : ℝ) ^ d)))
      (cmpb_forParamsK_mono (UpdateCells.cell_energy hd) ?_)
    rintro κ C p kit - hC' 
    refine ⟨le_max_right _ _, ?_⟩
    intro n st ω xW hadm hω hrep hρ hskew hclose pp u Du hu
    refine (hC' n st ω xW hadm hω hrep hρ hskew hclose pp u Du hu).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (vecEuclideanNorm_nonneg _)) (Real.sqrt_nonneg _))
  have hall := ForConstructionsKC.and_K (hA.and (hB1.and (hB2.and (hB3.and (hC.and hM))))) hE
  refine ForConstructionsKC.mono hall ?_
  rintro CE p kit Ω _ P X ⟨⟨hA, hB1, hB2, hB3, hC, hM⟩, hCE0, hEn⟩
  refine ⟨hCE0, ?_⟩
  intro run n ν hrun hind ω hω z z0 hgood hU56 st σ Pm hst hσ hPm F u Du hu
  subst hst hσ hPm
  have hrun' := cmpb_isRunUpTo_of_succ hrun
  obtain ⟨hadm, -⟩ := hind.h2 ω hω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  have hrep := hrun.state_representative n (Nat.le_succ n) ω
  obtain ⟨hΛ1, hΛ, -, -, hgeom⟩ := hC
  obtain ⟨hrem, -⟩ := hgeom n _ hadm
  have hrem60 : removedSet p n (run.state n ω).labels ⊆ ballUnion 1.60 (run.state n ω).labels := by
    refine hrem.trans fun x hx => ?_
    obtain ⟨β, hβ, hxβ⟩ := Set.mem_iUnion₂.mp hx
    have hr := (hadm.1.1 β hβ).1
    refine Set.mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 1.60 * β.radius
    change vecEuclideanNorm (x - β.center) < 1.51 * β.radius at hxβ
    linarith only [hxβ, hr]
  have hd0 : 0 < d := by omega
  have hUo : IsOpen (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hclose := UpdateCleanCell.coeff_close_ae hd0 hω hΛ1 hΛ hρ hskew hH3 hrem60
    hUo.measurableSet
  have hR1 := hB1 run n hrun' hind ω
  have hR6 := hB2 run n hrun' hind ω z hgood
  have hR7 := hB3 run n hrun' hind ω z hgood
  have hdich := (hM p.E p.η p.Lam (RepairCtx.ofRun p (good p kit run) run ω) n rfl hadm).1
  refine cmpb_cell_facts_det hCE0 hEn hadm hω hrep hρ hskew hclose ?_ hu
  intro k hk hdisj pp u' Du' hsol
  have hbox := (UpdateStage2.cube_cmpCells_subset p n ν z z0 _ hk).trans hU56
  have hfloor := UpdateCleanCell.floor_of_selected
    (V := cube (latticePoint z) (56 * p.S.r (n + 1))) hbox hR7 hdich hdisj
  exact (hA run n hrun hind ω hω z hgood hR1 hR6 k hbox hdisj hfloor pp u' Du' hsol).1

end IsotropicDrift.UpdateCompareB

end
