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
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
import IsotropicDrift.Proofs.UpdateCompareA.Main
import IsotropicDrift.Proofs.UpdateCompetitor.StripClaims
import IsotropicDrift.Proofs.UpdateRecords.Items
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.UpdateCleanCell.Coefficient
import IsotropicDrift.Proofs.UpdateLinReg.Mask

/-!
# `e.upd.compare` for a run of the construction (Section 11)

`e_upd_compare_of_run`: the setting of the print, "assume `𝒢_{n+1}(z)`": a run of the
construction up to step `n` with the induction hypothesis, a realization in `𝒢_{n+1}(z)`, the
mask `𝒫_n^-`, the state `𝒮(n)`, and a centre `z_c` whose ball `U = B_{6S}(z_c)` lies in
`z + 54 r_{n+1} □₀` at sup-distance at least `S/2` from its boundary.  The stage facts and the
volume of the strip are discharged (from the induction hypothesis, (R5) and
`cmp_strip_volume`); the remaining hypotheses are (i) the facts about the clean cells,
(ii) the covering bound of the residual and (iii) the identification of the cell masses.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- **`e.upd.compare` on `𝒢_{n+1}(z)`.** `κ` are the kit constants, `C_F` the constant of the
test pair, `C_E` of `e.upd.energy`, `C_inc` of the covering bound. -/
theorem e_upd_compare_of_run (hd : 3 ≤ d) (κ : KitConstants d) (CF CE Cinc : ℝ) :
    ForConstructionsK fun p kit _ _ P (X : _ → Realization d) => KitSpec κ p kit →
      ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
      let Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n
      let st := run.state n ω
      let σ := run.sigma n
      ∀ dat : UpdateData d, IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ zc : Fin d → ℤ,
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      let U := eBall (latticePoint zc) (6 * S)
      (∀ y ∈ U, cube y S ⊆ cube (latticePoint z) (54 * p.S.r (n + 1))) →
      ∀ tp : TestPair p st σ S CF zc,
      ∀ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
      IsDirichletSolution U (trialCoeff σ Pm st ω)
        (fun x => matVecMul (trialCoeff σ Pm st ω x)
          (testVtilde p st S zc dat.dlam tp.V x)) tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ →
      ∀ Y : (Fin d → ℤ) → Vec d,
      (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
      -- (i) the clean cells
      ∀ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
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
                vecDot (constitutiveQhat kit st.labels (cube (cellCenter p n z k) (2 * H))
                    (fun x => matVecMul (st.coeff ω x) (Du k x)) (fun _ => 0) x -
                  σ • testPW p n (cellCenter p n z k) tp.F)
                  (fun i => (t i).toH1Function.toFun x) /
                volume.real (cube (cellCenter p n z k) (7 / 4 * H))| ≤
              p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
                vecEuclideanNorm (testPW p n (cellCenter p n z k) tp.F) *
                Real.sqrt (⨍ x in cube (cellCenter p n z k) (7 / 4 * H),
                  ∑ i, vecNormSq ((t i).toH1Function.grad x)))) →
      -- (ii) the covering bound of the residual
      Real.sqrt (∫ x in U, vecNormSq (dat.f ν x)) * S ^ (1 - (d : ℝ) / 2) ≤
        Cinc * substepRatio p n ν * substepD p n ν →
      -- (iii) the cell masses of the clean cells
      (∃ Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d, ∀ k ∈ cmpCells p n ν z zc Pm,
        Disjoint (cube (cellCenter p n z k) (2 * H)) Pm →
          (∀ j, VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Duj k j)) ∧
          (∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * H)),
            Du k x = ∑ j, testPW p n (cellCenter p n z k) tp.F j • Duj k j x) ∧
          ∀ j, Y k j = ∫ x, cmpCellWeight kit.partition H (cellCenter p n z k) x *
            vecDot (Duj k j x) (dat.f ν x)) →
      ∀ [∀ k : Fin d → ℤ,
        Decidable (inSelector p n ν (latticePoint zc) (cellCenter p n z k))],
      |(∫ x in U, vecDot (dat.f ν x) (testVtilde p st S zc dat.dlam tp.V x + DΨ x)) -
        ∑ᶠ k, (if inSelector p n ν (latticePoint zc) (cellCenter p n z k) then
          vecDot (testPW p n (cellCenter p n z k) tp.F) (Y k) else 0)| ≤
        p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν := by
  intro κ'
  obtain ⟨Cv, -, hstrip⟩ := cmp_strip_volume hd
  obtain ⟨_, _, h1⟩ := e_upd_compare_of_inputs hd (fun _ => CF) (fun _ => CE) (fun _ => Cv)
    (fun _ => Cinc) κ
  have h2 := UpdateCleanCell.forParameters_cleanCellParams (d := d) hd
  have h3 := update_record_bases (d := d) κ'
  unfold ForHierarchyScales at hstrip
  unfold ForParameters at h2
  unfold EventuallyDim EventuallyScales at h1 h2 h3 hstrip ⊢
  filter_upwards [h1, h2, h3, hstrip] with γA h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with cEff h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with rSep h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with cShell h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with cB h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with cCap h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with cDep h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with c0 h1 h2 h3 h4
  intro K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h1 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h2 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h3 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  specialize h4 K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  filter_upwards [h1, h2, h3, h4] with m h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with η h1 h2 h3 h4
  intro S0 hS0 Lam hL1 hL2 Ω _ P _ a bs henv hst hell hsd hsym kit hkit' hkit run n hrun hind
    ω hω z hG Pm st σ dat hdat ν hν zc H S U hpos tp Ψ DΨ hΨ Y hY u Du hcells hcov hmass hdec
  have hbases := h3 S0 hS0 Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit hkit' run n hrun
    hind ω z hG
  obtain ⟨hcard, -, hform, hAS⟩ := hbases
  obtain ⟨hΛ1, hΛ, -, -, hgeom⟩ := h2 S0 hS0 Lam hL1 hL2
  have hadm := (hind.h2 ω hω).1
  have hrep := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  have hrem := (hgeom n _ hadm).1
  have hd0 : 0 < d := by omega
  have hrem60 : removedSet (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d) n st.labels ⊆
      ballUnion 1.60 st.labels := by
    refine hrem.trans fun x hx => ?_
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have hr := (hadm.1.1 β hβ).1
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 1.60 * β.radius
    change vecEuclideanNorm (x - β.center) < 1.51 * β.radius at hxβ
    linarith only [hxβ, hr]
  have hUm : MeasurableSet U :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hclose := UpdateCleanCell.coeff_close_ae
    (p := (⟨K, E, α, S0, η, Lam⟩ : ConstructionParams d)) (n := n) (st := st) (ω := ω) hd0 hω
    hΛ1 hΛ hρ hskew hH3 hrem60 (U := U) hUm
  have hvol := (h4 S0 hS0 E η Lam ω (fun h w => good ⟨K, E, α, S0, η, Lam⟩ kit run h w ω)
    (fun k => run.state k ω) (fun k => run.upd k ω) n ν z zc).2 hpos hcard
    (fun q hq B hB => ⟨(hform q hq B hB).1, (hform q hq B hB).2.2⟩) (hAS ν)
  exact h1 S0 hS0 Lam hL1 hL2 kit hkit dat n σ Pm st ω hadm hω hrep hρ hskew hind.h3_sigma
    (measurableSet_mask _ _) hdat ν hν z zc hclose hvol tp Ψ DΨ hΨ Y hY u Du
    hcells hcov hmass

end IsotropicDrift.UpdateCompareA
