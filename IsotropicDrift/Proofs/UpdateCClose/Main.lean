/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.UpdateC
public import IsotropicDrift.Proofs.UpdateNewResidual.OutgoingMain
public import IsotropicDrift.Proofs.UpdateCClose.Combine
import IsotropicDrift.Proofs.UpdateCClose.Bridge
import IsotropicDrift.Proofs.UpdateLinReg.Mask
import IsotropicDrift.Proofs.UpdateWeights.CurrentBound
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# One substep of the induction (H6) from the new residual estimate

`updc_h6_of_cellfacts`: the statement `h6` of `update_c_of_substep` (Section 11), from the library
`newres_outgoing` (the outgoing bound from `(H-inc)`, `(H-ov)`, `(H-cmp)`, `(H-sub)`) and the two
run-form statements `hov` = `e.upd.overlap` and `hcmp` = `e.upd.compare` for the test pairs of the
smooth currents (`overlap_of_run_final`, `compare_current_of_run_final`).

The constants are chosen in the order of the print: `κ₀` (of each ingredient), the kit constants
`κ' = merge κ κ₀` above the prefix constant `κ` (with the bumps of `κ`), `Cov`, then the thresholds.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **(H6), one substep of the induction** (Section 11), from `newres_outgoing` and the run-form
statements `hov` (`e.upd.overlap`, Section 11) and `hcmp` (`e.upd.compare`, Section 11). -/
theorem updc_h6_of_cellfacts (hd : 3 ≤ d)
    (hov : ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ → ∃ Cov : ℝ, 0 ≤ Cov ∧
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
      let S := substepScale p n (ν + 1)
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z)
          (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1
            else workSide p n (ν - 1)) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      ∀ z₀ z'' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
        eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
            (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
          ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
            (vecIndicator (Vext p st.labels) fun x =>
              trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
        ENNReal.ofReal (Cov * ovBound p n ν))
    (hcmp : ∀ κ : KitConstants d, ∃ CF : ℝ, 0 ≤ CF ∧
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
      let S := substepScale p n (ν + 1)
      (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z)
          (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1
            else workSide p n (ν - 1)) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      ∀ (z₀' : Fin d → ℤ), latticePoint z₀' ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        ∀ (x : PDE.Vec d) (i' : Fin d), vecEuclideanNorm (x - latticePoint z₀') ≤ S / 2 →
        ∀ (w : PDE.Vec d → ℝ) (Dw : PDE.Vec d → PDE.Vec d) (Ψ : PDE.Vec d → ℝ)
          (DΨ : PDE.Vec d → PDE.Vec d) (Y a : (Fin d → ℤ) → PDE.Vec d),
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (fun _ => 1)
          (currentTest kit.mollifier S i' x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (trialCoeff σ Pm st ω)
          (fun y => matVecMul (trialCoeff σ Pm st ω y)
            (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y))
          (fun _ => 0) (fun _ => 0) (fun _ => 0) Ψ DΨ →
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        (∀ k, (inSelector p n ν (latticePoint z₀') (cellCenter p n z k) →
            a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
              (currentTest kit.mollifier S i' x y + Dw y)) ∧
          (¬ inSelector p n ν (latticePoint z₀') (cellCenter p n z k) → a k = 0)) →
        |(∫ y in eBall (latticePoint z₀') (6 * S), vecDot (dat.f ν y)
              (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y + DΨ y)) -
            ∑ᶠ k, vecDot (a k) (Y k)| ≤
          p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω → ∀ ν < nSub d,
        (∀ y : PDE.Vec d, cube y (substepScale p n ν) ⊆
            cube (latticePoint z) (step7IncomingSide p n ν) →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (run.subResid n ω ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ y : PDE.Vec d, cube y (substepScale p n (ν + 1)) ⊆
            cube (latticePoint z) (workSide p n ν) →
          ENNReal.ofReal (substepScale p n (ν + 1)) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n (ν + 1)))
                (run.subResid n ω (ν + 1)) ≤
            ENNReal.ofReal (substepD p n (ν + 1)) := by
  refine (forConstructionsK_iff _).2 fun κu => ?_
  obtain ⟨κN, hN⟩ := newres_outgoing hd
  obtain ⟨κO, hO⟩ := hov
  have hκ0 : κu ≤ KitConstants.merge κu (KitConstants.merge κN κO) :=
    KitConstants.le_merge_left _ _
  set κ' := KitConstants.merge κu (KitConstants.merge κN κO) with hκ'
  have hbase : ∀ κ₀ : KitConstants d, κ₀.NumLE (KitConstants.merge κN κO) →
      κ₀.NumLE κ' := fun κ₀ h => h.trans (KitConstants.numLE_merge_right _ _)
  have hNκ : κN.NumLE κ' := hbase _ (KitConstants.numLE_of_le (KitConstants.le_merge_left _ _))
  have hOκ : κO.NumLE κ' := hbase _ (KitConstants.numLE_merge_right _ _)
  obtain ⟨Cov, hCov, hOv⟩ := hO κ' hOκ
  obtain ⟨CF, -, hCmp⟩ := hcmp κ'
  have hNew := ForConstructionsAt.of_params (κ := κu) hκ0 (hN κ' hNκ Cov hCov)
  refine ForConstructionsAt.mono ((hOv.at κu).and ((hCmp.at κu).and hNew)) ?_
  intro p kit Ω _ P X hk ⟨hovP, hcmpP, hnewP⟩ run n hrun hind _ hupd z ω hω hG ν hν hinc6 y hy
  have hkit' : KitSpec κ' p kit := hk.mono hκ0
  obtain ⟨_, dat, hdat, hf, -⟩ := hupd ω hω
  have hfν : run.subResid n ω ν =ᵐ[volume] dat.f ν := hf ν hν.le
  have hfν1 : run.subResid n ω (ν + 1) =ᵐ[volume] dat.f (ν + 1) := hf (ν + 1) hν
  have hinc : ∀ y : Vec d, cube y (substepScale p n ν) ⊆
      cube (latticePoint z) (workSideBefore p n ν) →
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
        ENNReal.ofReal (substepD p n ν) := fun y hy' =>
    (updc_scaled_norm_congr _ _ _ hfν _).1 (hinc6 y hy')
  have hH : 0 < p.rShifted (n + 1) := zero_lt_one.trans_le (one_le_rShifted p (n + 1))
  have hsub := updc_substepTest_congr p kit κu.partition_spec hk.2.2.2.2.2.2.2.2 n ν _ _ ω hfν z hH
    (updc_substepTest_of_good p kit run n ν hν z ω hG)
  have hadm := (hind.h2 ω hω).1
  have hrep := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  have hσ := hind.h3_sigma
  have hPm : MeasurableSet ((RepairCtx.ofRun p (good p kit run) run ω).mask n) :=
    measurableSet_mask _ _
  have hov' := hovP hkit' run n hrun hind ω hω z hG dat hdat ν hν hsub hinc
  have hcmp' := hcmpP hkit' run n hrun hind ω hω z hG dat hdat ν hν hinc
  have hnew := hnewP dat n (run.sigma n) _ (run.state n ω) ω ν z hadm hω hσ hPm hrep hρ hskew hH3
    hdat hν hinc hov' hcmp' hsub y hy
  exact (updc_scaled_norm_congr _ _ _ hfν1 _).2 hnew

end IsotropicDrift.Construction

end
