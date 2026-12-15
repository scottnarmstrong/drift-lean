/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompareA.Consumer
public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Proofs.UpdateCompareA.Run
import IsotropicDrift.Proofs.UpdateOverlapRun.CurrentPair
import IsotropicDrift.Proofs.UpdateOverlapRun.Frame
import IsotropicDrift.Proofs.UpdateWeights.CurrentBound
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `e.upd.compare` for the smooth-current test pairs of a run (Section 11)

`compare_current_of_run`: for a run with the induction hypothesis at `n`, a realization in
`𝒢_{n+1}(z)`, a substep `ν` and a centre `z₀'` in the admissible region `Q_{R_ν + 1.2 S}(z)`,
the comparison between the residual `f_ν` and the cell masses `Y_W` holds for the test pairs
`(0, S Φ_S(x - ·) e_i)` of the smooth currents, `|x - z₀'| ≤ S/2`, in the form used by the new
residual estimate (hypothesis `(H-cmp)` of `newres_g_bound_caps`).

It is the library `e_upd_compare_of_run` for the `TestPair` built by `ovrun_current_testPair` from
the Dirichlet solution `w` of `-Δ w = ∇·𝐕`, and `cmpA_compare_smooth` for the cell sum
`∑ a_W · Y_W`, `a_W = ⨍_{3W/2}(𝐕 + ∇w)` on the selector.  The facts (i)–(iii) about the cells are hypotheses in the literal form of `e_upd_compare_of_run`.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateCompareA

namespace IsotropicDrift.UpdateOverlapRun

variable {d : ℕ}

/-- **`e.upd.compare` for the smooth currents on a run** (Section 11): `(H-cmp)` of the new
residual estimate.  `κ` are the kit constants, `CE` the constant of `e.upd.energy` and `Cinc` of
the covering bound (both enter only through the hypotheses `hfacts`); `CF` is the constant of the
test pairs, depending on `d` and the mollifier of `κ`. -/
theorem compare_current_of_run (hd : 3 ≤ d) (κ : KitConstants d) (CE Cinc : ℝ) :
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
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      -- the facts (i)–(iii) about the cells
      (∀ Y : (Fin d → ℤ) → Vec d,
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        ∀ zc : Fin d → ℤ,
        (∃ z₀ : Fin d → ℤ, latticePoint z₀ ∈ cube (latticePoint z)
            (workSide p n ν + 1.2 * S) ∧
          vecEuclideanNorm (latticePoint zc - latticePoint z₀) ≤ 2.1 * S) →
        ∀ tp : TestPair p st σ S CF zc,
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
  obtain ⟨CF, hCF, hpair⟩ := ovrun_current_testPair hd (κ.mollifier_spec)
  refine ⟨CF, hCF, ?_⟩
  have h1 := e_upd_compare_of_run hd κ CF CE Cinc
  have h2 := ovrun_fck_of_hierarchy (cmpA_centre_window (d := d) hd)
  refine (h1.and h2).mono ?_
  intro p kit Ω _ P X ⟨h1, h2⟩ hkit run n hrun hind ω hω z hG Pm st σ dat hdat ν hν H S hfacts
    z₀' hz₀' x i' hx w Dw Ψ DΨ Y a hw hΨ hY ha
  classical
  have hmoll : kit.mollifier = κ.mollifier := hkit.2.2.2.2.2.2.2.1
  have hS0 : 0 < S := by
    change 0 < substepScale p n (ν + 1)
    unfold substepScale ScaleParameters.r
    positivity
  rw [hmoll] at hw hΨ ha ⊢
  obtain ⟨tp, hV, ha0, hF⟩ := hpair p st σ hS0 z₀' i' x hx w Dw hw
  have hzz : vecEuclideanNorm (latticePoint z₀' - latticePoint z₀') ≤ 2.1 * S := by
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity
  have hpos := h2 p.E p.η p.Lam n ν hν z z₀' z₀' hz₀' hzz
  obtain ⟨u, Du, hcells, hcov, hmass⟩ := hfacts Y hY z₀' ⟨z₀', hz₀', hzz⟩ tp
  have hΨ' : IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (trialCoeff σ Pm st ω)
      (fun y => matVecMul (trialCoeff σ Pm st ω y) (testVtilde p st S z₀' dat.dlam tp.V y))
      tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ := by
    rw [hV, ha0]; exact hΨ
  have h := h1 hkit run n hrun hind ω hω z hG dat hdat ν hν z₀' hpos tp Ψ DΨ hΨ' Y hY u Du
    hcells hcov hmass
  rw [hV] at h
  have hH : 0 < p.rShifted (n + 1) := zero_lt_one.trans_le (one_le_rShifted p (n + 1))
  rw [cmpA_compare_smooth hH hF ha]
  exact h

end IsotropicDrift.UpdateOverlapRun

end
