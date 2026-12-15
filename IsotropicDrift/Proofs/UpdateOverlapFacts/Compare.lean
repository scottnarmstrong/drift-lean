/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapRun.Compare
public import IsotropicDrift.Proofs.UpdateCells.CellEnergy
import IsotropicDrift.Proofs.UpdateOverlapFacts.Facts
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `e.upd.compare` for the smooth-current test pairs of a run, from the incoming bound alone (Section 11)

`compare_current_of_run_final`: the conclusion `(H-cmp)` of `compare_current_of_run`, for a run with
the induction hypothesis at `n`, a realization in `𝒢_{n+1}(z)` and a substep `ν`, from `KitSpec κ`,
the update data and the incoming bound `e.upd.incoming` at `ν` (`(H-inc)`).  The facts (i)–(iii) about
the cells, the hypothesis of `compare_current_of_run`, are proved (`ovf_cell_facts`), with the energy
constant `C_E = cellEnergyConst d κ.C`.  The constants are `κ`, then `C_E` (not displayed) and the
constant `CF` of the test pairs, then the threshold of the construction prefix.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateCompareA
  IsotropicDrift.UpdateOverlapRun

namespace IsotropicDrift.UpdateOverlapFacts

variable {d : ℕ}

/-- **`e.upd.compare` for the smooth currents on a run** (Section 11): `(H-cmp)` from `(H-inc)`. -/
theorem compare_current_of_run_final (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ CF : ℝ, 0 ≤ CF ∧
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
      -- (H-inc): `e.upd.incoming` at `ν` (Section 11)
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z)
          (if ν = 0 then workSide p n 0 + 20 * substepScale p n 1
            else workSide p n (ν - 1)) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      -- (H-cmp): `e.upd.compare` (Section 11) for the test pairs `(0, S Φ_S(x - ·) e_i)`
      ∀ (z₀' : Fin d → ℤ), latticePoint z₀' ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        ∀ (x : Vec d) (i' : Fin d), vecEuclideanNorm (x - latticePoint z₀') ≤ S / 2 →
        ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d) (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d)
          (Y a : (Fin d → ℤ) → Vec d),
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
          p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν := by
  obtain ⟨Cinc, hfk⟩ := ovf_cell_facts hd κ
  obtain ⟨CF, hCF, hF⟩ := compare_current_of_run hd κ (UpdateCells.cellEnergyConst d κ.C) Cinc
  refine ⟨CF, hCF, ?_⟩
  refine (ForConstructionsK.and hF (hfk CF)).mono ?_
  intro p kit Ω _ P X ⟨hmain, hfacts⟩ hkit run n hrun hind ω hω z hG Pm st σ dat hdat ν hν S hinc
    z₀' hz₀' x i' hx w Dw Ψ DΨ Y a hw hΨ hY ha
  have h := hfacts hkit run n hrun hind ω hω z hG dat hdat ν hν hinc
  exact hmain hkit run n hrun hind ω hω z hG dat hdat ν hν
    (fun Y hY zc hzc tp => h.2 Y hY zc hzc tp) z₀' hz₀' x i' hx w Dw Ψ DΨ Y a hw hΨ hY ha

end IsotropicDrift.UpdateOverlapFacts

end
