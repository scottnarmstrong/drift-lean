/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Consumer
public import IsotropicDrift.Proofs.UpdateOverlapFinal.Main
import IsotropicDrift.Proofs.UpdateOverlapRun.Frame
import IsotropicDrift.Proofs.UpdateOverlapRun.Load
import IsotropicDrift.Proofs.UpdateTrialClose.PassCapCubes
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales
import IsotropicDrift.Proofs.UpdateLinReg.Mask
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.UpdateCompetitor.Cells

/-!
# `e.upd.overlap` for a run of the construction (Section 11)

`overlap_of_run`: for a run with the induction hypothesis at `n`, a realization in `𝒢_{n+1}(z)`, a
substep `ν` and two trial centres `z₀, z''` with `z₀ ∈ Q_{R_ν + 1.2 S}(z)` and
`|z'' - z₀| ≤ 2.1 S`, the supremum bound and the gradient bound of `φ_{z''} - φ_{z₀}` by
`Cov · e_ov`, `e_ov = r^{0.99 δ₁} l^{-1/2} d_ν`: hypothesis `(H-ov)` of the new residual estimate.

Inputs: `e.upd.incoming` at `ν` (the cube bounds of `f_ν` on the cubes of side `s_ν` in
`z + R_{ν-1} □₀`), from which the cap tests at both centres (`trials_pass_cap_cubes_forParamsK`) and
the load bounds `S ‖f_ν‖_{L̲^{2d}(B_{6S}(z_c))} ≤ C₁ l d_ν` (`ovrun_load_bound`) are derived; the
substep test `e.substep.tests` at `z`; and the facts about the cells (the
energy constant `CE`, and the facts (i)–(iii) of `e_upd_compare_for_overlap`), written out.
The constants are in the order of the print: `κ₀` (the kit constants below which the library
`κ` lies), `κ`, `CE`, then `Ctp` and `Cov`, then the construction prefix.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateCompareA

namespace IsotropicDrift.UpdateOverlapRun

variable {d : ℕ}

open Classical in
/-- **`e.upd.overlap` on a run** (Section 11): `(H-ov)`. `Cinc` is the constant of the covering
fact (ii), `CE` of the cell energy; `Ctp` is the constant of the test pairs of the comparison. -/
theorem overlap_of_run (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ → ∀ CE : ℝ, 0 ≤ CE →
    ∃ Ctp Cov : ℝ, 0 ≤ Cov ∧ ∀ Cinc : ℝ,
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
      -- the energy bound `e.upd.energy` of the clean cells, with its constant `CE`
      (∀ (z k : Fin d → ℤ), Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
        ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
          IsCellSolution p kit n st ω (cellCenter p n z k) j u Du →
          eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p st.labels) Du x)) 2
            (volume.restrict (cube (cellCenter p n z k) (1.5 * H))) ≤
          ENNReal.ofReal (CE * Real.sqrt (H ^ d))) →
      -- the facts (i)–(iii) about the cells
      (∀ Y : (Fin d → ℤ) → Vec d,
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        ∀ zc : Fin d → ℤ,
        (∃ z₀ : Fin d → ℤ, latticePoint z₀ ∈ cube (latticePoint z)
            (workSide p n ν + 1.2 * S) ∧
          vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S) →
        ∀ tp : TestPair p st σ S Ctp zc, tp.V = (fun _ => 0) →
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
                ENNReal.ofReal (CE *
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
                vecDot (Duj k j x) (dat.f ν x)) →
      -- the substep test `e.substep.tests` at `z`
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      -- (H-inc): `e.upd.incoming` at `ν` (Section 11)
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z)
          (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1
            else workSide p n (ν - 1)) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      -- (H-ov): `e.upd.overlap` (Section 11)
      ∀ z₀ z'' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
        eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
            (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
          ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
            (vecIndicator (Vext p st.labels) fun x =>
              trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
        ENNReal.ofReal (Cov * (p.S.r n ^ (0.99 * p.K.delta1 p.α) *
          substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν)) := by
  obtain ⟨κ₀, hov⟩ := UpdateOverlap.overlap_final hd
  obtain ⟨C₁, hC₁, hload⟩ := ovrun_load_bound d (by omega)
  refine ⟨κ₀, fun κ hκ CE hCE => ?_⟩
  obtain ⟨Ctp, Cov, hCov, hF⟩ := hov κ hκ C₁ CE hC₁ hCE
  refine ⟨Ctp, Cov, hCov, fun Cinc => ?_⟩
  have hP1 := ovrun_fck_of_hierarchy hF
  have hP2 := e_upd_compare_for_overlap hd κ Ctp CE Cinc
  have hP3 := ovrun_fck_of_forParamsK (trials_pass_cap_cubes_forParamsK hd)
  have hP4 := ovrun_fck_of_hierarchy (Foundations.PatchCore.patch_standing hd κ)
  have hP5 := forConstructionsK_of_forParameters (d := d) forParameters_lam_le_c0
  refine ((((hP1.and hP2).and hP3).and hP4).and hP5).mono ?_
  intro p kit Ω _ P X ⟨⟨⟨⟨hF, hcmpall⟩, hcapall⟩, hstand⟩, hlam⟩ hkit run n hrun hind ω hω z hG
    Pm st σ dat hdat ν hν H S henergy hfacts hsub hinc z₀ z'' hz0 hzz
  have hadm := (hind.h2 ω hω).1
  have hrep := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  have hσ := hind.h3_sigma
  have hPm : MeasurableSet Pm := measurableSet_mask _ _
  obtain ⟨hΛ1, hΛ⟩ := hlam
  have hmono : p.S.m n ≤ p.S.m (n + 1) := r_mono_succ p n
  have hcmp := hcmpall hkit run n hrun hind ω hω z hG dat hdat ν hν hfacts
  have hf : ∀ (c : Vec d) (r : ℝ), VecMemLp (2 * d : ℕ) (Metric.closedBall c r) (dat.f ν) :=
    fun c r i => hdat.2.1 ν hν.le _ (isCompact_closedBall c r) i
  have hD := (trialCap_substepD_pos p n ν).le
  have hR' := ovrun_workSideBefore_margin p hmono hν
  have hz0i : ∀ i, |(z₀ i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 0.6 * S := by
    intro i
    have := (cmp_mem_cube.mp hz0) i
    change |(z₀ i : ℝ) - (z i : ℝ)| < (workSide p n ν + 1.2 * S) / 2 at this
    linarith only [this]
  have hz''i : ∀ i, |(z'' i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S := by
    intro i
    have h1 := abs_apply_le_vecEuclideanNorm (latticePoint z'' - latticePoint z₀) i
    change |(z'' i : ℝ) - (z₀ i : ℝ)| ≤ _ at h1
    have e : (z'' i : ℝ) - z i = ((z'' i : ℝ) - z₀ i) + ((z₀ i : ℝ) - z i) := by ring
    rw [e]
    have := abs_add_le ((z'' i : ℝ) - z₀ i) ((z₀ i : ℝ) - z i)
    linarith only [this, h1, hzz, hz0i i]
  have hz₀i : ∀ i, |(z₀ i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S := by
    intro i
    have h := hz0i i
    have : (0 : ℝ) ≤ S := by
      change 0 ≤ substepScale p n (ν + 1)
      unfold substepScale ScaleParameters.r
      positivity
    linarith only [h, this]
  have hcap₀ := hcapall dat n σ Pm st ω hadm hω hσ hPm hrep hρ hskew hH3 hdat ν hν z _ hR'
    hinc z₀ hz₀i
  have hcap'' := hcapall dat n σ Pm st ω hadm hω hσ hPm hrep hρ hskew hH3 hdat ν hν z _ hR'
    hinc z'' hz''i
  have hl₀ := hload p n ν hν hmono z z₀ (dat.f ν) _ hD hf hz₀i hinc
  have hl'' := hload p n ν hν hmono z z'' (dat.f ν) _ hD hf hz''i hinc
  exact hF p.E p.η p.Lam kit dat n σ Pm st ω hkit.2.2.2.2.2.2.2.2 hkit.1
    (hstand p.E p.η p.Lam) hadm hΛ1 hΛ hω hσ hPm hrep hρ hskew hH3 hdat henergy ν hν z hcmp hsub
    z₀ z'' hz0 hzz hl₀ hl'' hcap₀ hcap''

end IsotropicDrift.UpdateOverlapRun

end
