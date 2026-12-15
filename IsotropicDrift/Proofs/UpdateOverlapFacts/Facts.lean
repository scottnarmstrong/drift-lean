/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateCells.CellEnergy
import IsotropicDrift.Proofs.UpdateOverlapFacts.CellMass
import IsotropicDrift.Proofs.UpdateOverlapFacts.CleanCell
import IsotropicDrift.Proofs.UpdateOverlapFacts.Energy
import IsotropicDrift.Proofs.UpdateOverlapRun.Frame
import IsotropicDrift.Proofs.UpdateOverlapRun.Load
import IsotropicDrift.Proofs.UpdateCompareA.Consumer
import IsotropicDrift.Proofs.UpdateCompareB.CellFacts
import IsotropicDrift.Proofs.UpdateCompareB.CellFactsDet
import IsotropicDrift.Proofs.UpdateCompareB.CellTest
import IsotropicDrift.Proofs.UpdateCompareB.EnergyHS
import IsotropicDrift.Proofs.UpdateCompareB.Incoming
import IsotropicDrift.Proofs.UpdateCompareB.IncomingL2
import IsotropicDrift.Proofs.UpdateCompareB.MassData
import IsotropicDrift.Proofs.UpdateCompareB.Prefix
import IsotropicDrift.Proofs.UpdateCompareB.RunForms
import IsotropicDrift.Proofs.UpdateCompareB.Scales
import IsotropicDrift.Proofs.UpdateCleanCell.Floor
import IsotropicDrift.Proofs.UpdateCleanCell.Excess
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.UpdateRecords.Items
import IsotropicDrift.Proofs.UpdateRecords.Prefix
import IsotropicDrift.Proofs.UpdateLifts.MaskGeometry
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The cell facts of `e.upd.compare` and the energy bound, on a run (Section 11)

`ovf_cell_facts`: for a run through stage `n` with the induction hypothesis at `n`, a realization in
`𝒢_{n+1}(z)` and a substep `ν`, from `KitSpec κ` and `e.upd.incoming` at `ν` (`(H-inc)`):

* the energy bound `e.upd.energy` of the clean cells with the constant `C_E = cellEnergyConst d κ.C`;
* the facts (i)–(iii) about the cells of `𝒮'` for every cell-mass vector `Y`, every centre `z_c` within
  `2.1 S` of a point of `Q_{R_ν + 1.2 S}(z)` and every test pair (whatever its constant `Ctp` and
  its `𝐕`): the cell solutions with the slopes `p_W = ⨍_{3W/2} F` (the clause (i) with the flux half of
  `e.upd.H`), the covering bound `N ‖f_ν‖_{L²(B_{6S}(z_c))} ≤ C_inc l d_ν` (ii) and the identification
  of the masses `Y_W` with `∫ π_W ∇u_{W,j} · f_ν` (iii).

The inputs are the library `UpdateCompareB` pieces (`cmpb_cell_data_exists`, `cmpb_incoming_l2`,
`cmpb_cell_test_cmpCells`, `cmpb_energy_hs`, `cmpb_cell_facts_det`'s components), the clean-cell
estimate for a run (`ovf_clean_cell_estimate`) and the mass identification (`ovf_mass_cmpCells`).
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateCompareA
  IsotropicDrift.UpdateCompareB IsotropicDrift.UpdateOverlapRun

namespace IsotropicDrift.UpdateOverlapFacts

variable {d : ℕ}

open Classical in
/-- **The energy bound and the facts (i)–(iii) on a run** (Section 11). -/
theorem ovf_cell_facts (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ Cinc : ℝ, ∀ Ctp : ℝ,
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => KitSpec κ p kit →
      ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
      let Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n
      let st := run.state n ω
      let σ := run.sigma n
      ∀ dat : UpdateData d, IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d,
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      -- (H-inc): `e.upd.incoming` at `ν` (Section 11)
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z)
          (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1
            else workSide p n (ν - 1)) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      -- the energy bound `e.upd.energy` of the clean cells, with its constant `C_E`
      (∀ (z k : Fin d → ℤ), Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
        ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
          IsCellSolution p kit n st ω (cellCenter p n z k) j u Du →
          eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p st.labels) Du x)) 2
            (volume.restrict (cube (cellCenter p n z k) (1.5 * H))) ≤
          ENNReal.ofReal (UpdateCells.cellEnergyConst d κ.C * Real.sqrt (H ^ d))) ∧
      -- the facts (i)–(iii) about the cells
      (∀ Y : (Fin d → ℤ) → Vec d,
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        ∀ zc : Fin d → ℤ,
        (∃ z₀ : Fin d → ℤ, latticePoint z₀ ∈ cube (latticePoint z)
            (workSide p n ν + 1.2 * S) ∧
          vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S) →
        ∀ tp : TestPair p st σ S Ctp zc,
        ∃ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
          -- (i)
          (∀ k ∈ cmpCells p n ν z zc Pm,
            Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
              (MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
                VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
                HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) ∧
              (∀ ψ : H10Function (cube (cellCenter p n z k) (2 * H)),
                ∫ y in cube (cellCenter p n z k) (2 * H),
                  vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y))
                    (ψ.toH1Function.grad y) = 0) ∧
              vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * H))
                  (vecIndicator (Vext p st.labels) (Du k)) ≤
                ENNReal.ofReal (UpdateCells.cellEnergyConst d κ.C *
                  vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
                  Real.sqrt (H ^ d)) ∧
              avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * H))
                  (fun x => |u k x - vecDot (testPW p n (cellCenter p n z k) tp.F) x|) ≤
                ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
                  vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F)) ∧
              (∀ t : Fin d → H10Function (cube (cellCenter p n z k) (7 / 4 * H)),
                |∫ x in cube (cellCenter p n z k) (7 / 4 * H),
                    vecDot (constitutiveQhat kit st.labels
                        (cube (cellCenter p n z k) (2 * H))
                        (fun x => matVecMul (st.coeff ω x) (Du k x)) (fun _ => 0) x -
                      σ • testPW p n (cellCenter p n z k) tp.F)
                      (fun i => (t i).toH1Function.toFun x) /
                    volume.real (cube (cellCenter p n z k) (7 / 4 * H))| ≤
                  p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
                    vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
                    Real.sqrt (⨍ x in cube (cellCenter p n z k) (7 / 4 * H),
                      ∑ i, vecNormSq ((t i).toH1Function.grad x)))) ∧
          -- (ii)
          Real.sqrt (∫ x in eBall (latticePoint zc) (6 * S), vecNormSq (dat.f ν x)) *
              S ^ (1 - (d : ℝ) / 2) ≤
            Cinc * substepRatio p n ν * substepD p n ν ∧
          -- (iii)
          ∃ Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d, ∀ k ∈ cmpCells p n ν z zc Pm,
            Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
              (∀ j, VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Duj k j)) ∧
              (∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * H)),
                Du k x = ∑ j, testPW p n (cellCenter p n z k) tp.F j • Duj k j x) ∧
              ∀ j, Y k j = ∫ x, cmpCellWeight kit.partition H (cellCenter p n z k) x *
                vecDot (Duj k j x) (dat.f ν x)) := by
  obtain ⟨Cinc, hCinc, hl2⟩ := cmpb_incoming_l2 hd
  obtain ⟨-, -, hEnHS⟩ := cmpb_energy_hs hd κ
  refine ⟨Cinc, fun Ctp => ?_⟩
  have h1 := ovrun_fck_of_hierarchy (ovf_cellEnergyAt hd κ)
  have h2 := ovrun_fck_of_hierarchy hEnHS
  have h3 := ovrun_fck_of_hierarchy (Foundations.PatchCore.patch_standing hd κ)
  have h4 := forConstructionsK_of_forParameters (d := d) forParameters_lam_le_c0
  have h5 := ovrun_fck_of_forParamsK (cmpb_cell_data_exists hd)
  have h6 := ovrun_fck_of_forParamsK (ovf_mass_cmpCells hd)
  have h7 := ovf_clean_cell_estimate hd
  have h8 := update_record_pending (d := d)
  have h9 := update_record_good (d := d)
  have h10 := update_record_selected (d := d)
  have h11 := forConstructionsK_of_forParameters (UpdateCleanCell.forParameters_cleanCellParams hd)
  have h12 := forConstructionsK_of_forParameters (ForHierarchyScales.toParameters (mask_geometry hd))
  have h13 := cmpb_coeff_close hd
  have h14 := ovrun_fck_of_hierarchy (cmpA_centre_window (d := d) hd)
  have h15 := ovrun_fck_of_hierarchy (cmpb_ratio_scale hd)
  refine (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and (h10.and
    (h11.and (h12.and (h13.and (h14.and h15)))))))))))))).mono ?_
  intro p kit Ω _ P X ⟨hCEat, hEnHS, hstand, hlam, hdata, hmass, hclean, hR1, hR6, hR7, hC, hM,
    hclose, hcw, hrat⟩ hkit run n hrun hind ω hω z hG Pm st σ dat hdat ν hν H S hinc
  have hadm := (hind.h2 ω hω).1
  have hrep := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  obtain ⟨hΛ1, hΛ⟩ := hlam
  have hmono : p.S.m n ≤ p.S.m (n + 1) := r_mono_succ p n
  have hS0 : 0 < S := by
    change 0 < substepScale p n (ν + 1)
    unfold substepScale ScaleParameters.r
    positivity
  have hr0 : 0 < p.S.r (n + 1) := by
    unfold ScaleParameters.r
    positivity
  have hd0 : 0 < d := by omega
  have hf : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν) :=
    fun K hK i => hdat.2.1 ν hν.le K hK i
  have hf0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm → dat.f ν x = 0 :=
    (hdat.f_ae_zero_on_mask_and_holes hν.le).mono fun x hx hxm => hx (Or.inl hxm)
  have hR' := ovrun_workSideBefore_margin p hmono hν
  have h7 : 7 * substepScale p n ν ≤ substepScale p n (ν + 1) := (hrat p.E p.η p.Lam n ν).2
  have hstand' : κ.Standing p := hstand p.E p.η p.Lam
  have hfill : FillIISpec κ p kit.fillComp := hkit.2.2.2.1
  refine ⟨hEnHS p.E p.η p.Lam kit n Pm st ω hstand' hfill hadm hΛ1 hΛ hω hrep hρ hskew hH3, ?_⟩
  intro Y hY zc ⟨z₀, hz₀, hzz⟩ tp
  have hzcsup : ∀ i, |(zc i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S :=
    cmpb_zc_sup_bound hz₀ hzz
  have hU56 : eBall (latticePoint zc) (6 * S) ⊆ cube (latticePoint z) (56 * p.S.r (n + 1)) := by
    intro y hy
    have h54 := hcw p.E p.η p.Lam n ν hν z z₀ zc hz₀ hzz y hy (cmpb_mem_cube_self y hS0)
    exact UpdateCleanCell.cube_mono_side (by linarith only [hr0]) h54
  obtain ⟨u, Du, hdat'⟩ := hdata n ν st ω Pm z zc (fun k => testPW p n (cellCenter p n z k) tp.F)
    hadm hω hrep hρ hskew
  have hEn := hCEat p.E p.η p.Lam kit hstand' hfill hΛ1
  have hR1' := hR1 run n hrun hind ω
  have hR6' := hR6 run n hrun hind ω z hG
  have hR7' := hR7 run n hrun hind ω z hG
  have hdich := (hM p.E p.η p.Lam (RepairCtx.ofRun p (good p kit run) run ω) n rfl hadm).1
  refine ⟨u, Du, fun k hk hdisj => ?_, hl2 p n ν z zc _ (dat.f ν) hR' hzcsup hf hinc, ?_⟩
  · have hsol := (hdat' k hk).1 hdisj
    have hbox : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
        cube (latticePoint z) (56 * p.S.r (n + 1)) :=
      (UpdateStage2.cube_cmpCells_subset p n ν z zc Pm hk).trans hU56
    have hfloor := UpdateCleanCell.floor_of_selected
      (V := cube (latticePoint z) (56 * p.S.r (n + 1))) hbox hR7' hdich hdisj
    have hav := hclean run n hrun hind ω hω z hG hR1' hR6' k hbox hdisj hfloor _ _ _ hsol
    have hcl := hclose run n hrun hind ω hω (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    have hen := hEn n st ω (cellCenter p n z k) hadm hω hrep hρ hskew hcl _ _ _ hsol
    obtain ⟨DG, h⟩ := hsol
    refine ⟨⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, fun ψ => ?_, hen, hav.1, hav.2⟩
    exact cmpb_solenoidal_clean hdisj ⟨DG, h⟩ ψ
  · obtain ⟨Duj, hDuj⟩ := hmass n ν st ω Pm (dat.f ν) z zc
      (fun k => testPW p n (cellCenter p n z k) tp.F) u Du Y hadm hω hrep hρ hskew
      (fun k _ => hY k) (fun k _ => cmpb_vecMemLp_two_cube hd0 hf _ _) hf0
      (fun k hk => hdat' k hk)
      (fun k hk _ => cmpb_cell_test_cmpCells hd0 p n ν z zc Pm _ hk hR' hzcsup h7 hf hinc)
    exact ⟨Duj, fun k hk _ => hDuj k hk⟩

end IsotropicDrift.UpdateOverlapFacts

end
