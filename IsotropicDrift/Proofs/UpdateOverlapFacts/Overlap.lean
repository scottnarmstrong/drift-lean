/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapRun.Overlap
public import IsotropicDrift.Proofs.UpdateCells.CellEnergy
import IsotropicDrift.Proofs.UpdateOverlapFacts.Facts
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `e.upd.overlap` for a run of the construction, from the incoming bound alone (Section 11)

`overlap_of_run_final`: the conclusion `(H-ov)` of `overlap_of_run`, for a run with the induction
hypothesis at `n`, a realization in `𝒢_{n+1}(z)` and a substep `ν`, from `KitSpec κ`, the update data,
the incoming bound `e.upd.incoming` at `ν` (`(H-inc)`) and the substep test `e.substep.tests` at `z`.
The energy bound `e.upd.energy` with `C_E = cellEnergyConst d κ.C` and the facts (i)–(iii) about the
cells, the hypotheses of `overlap_of_run`, are proved (`ovf_cell_facts`).

The constants are in the order of the print: `κ₀` (the kit constants below which the library `κ`
lies), then, for `κ₀ ≤ κ`, `C_E = cellEnergyConst d κ.C` and `Ctp` (not displayed) and `Cov`, then
the threshold of the construction prefix.  The constant `C_inc` of the covering bound does not
enter the conclusion.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateCompareA
  IsotropicDrift.UpdateOverlapRun

namespace IsotropicDrift.UpdateOverlapFacts

variable {d : ℕ}

/-- **`e.upd.overlap` on a run** (Section 11): `(H-ov)` from `(H-inc)` and `(H-sub)`. -/
theorem overlap_of_run_final (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ →
    ∃ Cov : ℝ, 0 ≤ Cov ∧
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
  obtain ⟨κ₀, hov⟩ := overlap_of_run hd
  refine ⟨κ₀, fun κ hκ => ?_⟩
  obtain ⟨Ctp, Cov, hCov, hF⟩ := hov κ hκ (UpdateCells.cellEnergyConst d κ.C)
    (Real.sqrt_nonneg _)
  obtain ⟨Cinc, hfk⟩ := ovf_cell_facts hd κ
  refine ⟨Cov, hCov, ?_⟩
  refine (ForConstructionsK.and (hF Cinc) (hfk Ctp)).mono ?_
  intro p kit Ω _ P X ⟨hmain, hfacts⟩ hkit run n hrun hind ω hω z hG Pm st σ dat hdat ν hν S hsub hinc
    z₀ z'' hz0 hzz
  have h := hfacts hkit run n hrun hind ω hω z hG dat hdat ν hν hinc
  exact hmain hkit run n hrun hind ω hω z hG dat hdat ν hν h.1
    (fun Y hY zc hzc tp _ => h.2 Y hY zc hzc tp) hsub hinc z₀ z'' hz0 hzz

end IsotropicDrift.UpdateOverlapFacts

end
