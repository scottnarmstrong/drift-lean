/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDec.Stage
public import IsotropicDrift.Proofs.UpdateDec.Identity
public import IsotropicDrift.Proofs.UpdateDec.CorePoint
public import IsotropicDrift.Proofs.UpdateDec.SAvg
public import IsotropicDrift.Proofs.UpdateLinReg.LinBd
public import IsotropicDrift.Proofs.UpdateLinReg.Main
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Events
import IsotropicDrift.Proofs.UpdateRecords.Prefix
import IsotropicDrift.Proofs.UpdateStep7.Pass
import IsotropicDrift.Proofs.UpdateStep7.Exterior
import IsotropicDrift.Proofs.UpdateLinReg.Mask

/-!
# `hdec` of Step 7

`update_hdec`: the decomposition of `e'_{n+1}` on `E'` and the `L^{2d}` bound of the exterior sum
(Section 11), with the constant `9`: on `E'`
`‖e'‖ ≤ 2‖f_{n_sub}‖ + (Λ_n M/2)‖f_0‖ + 8‖Δb_n‖ + S` and `T‖S‖_{L̲^{2d}(W)} ≤ 9 Λ_n² r^{3δ₁} T‖Δb_n‖_{L̲^{2d}(W^+)}`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}


/-- **`hdec` of Step 7** (Section 11), with the constant `9`. -/
theorem update_hdec (hd : 3 ≤ d) :
    ForConstructionsKC fun C p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω →
        ∃ S : PDE.Vec d → ℝ,
          (∀ᵐ y ∂(volume : Measure (PDE.Vec d)), 0 ≤ S y ∧
            (y ∉ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω) →
              PDE.vecEuclideanNorm (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho
                  (run.upd n ω).drho (run.upd n ω).dh y) ≤
                2 * PDE.vecEuclideanNorm (run.subResid n ω (nSub d) y) +
                  (p.E.cDepth ^ (n + 1) * Mraw p.S n / 2) *
                    PDE.vecEuclideanNorm (run.subResid n ω 0 y) +
                  8 * PDE.vecEuclideanNorm (deltaB p n ω y) + S y)) ∧
          ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
            ENNReal.ofReal (p.S.r (n + 1)) *
                avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1))) S ≤
              ENNReal.ofReal (C * (p.E.cDepth ^ (n + 1)) ^ 2 * p.S.r n ^ (3 * p.K.delta1 p.α)) *
                (ENNReal.ofReal (p.S.r (n + 1)) *
                  avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1) + 4 * p.S.r n))
                    (fun y => PDE.vecEuclideanNorm (deltaB p n ω y))) := by
  intro κ
  refine ⟨9, ?_⟩
  have hst := dec_stage hd κ
  have hid := dec_identity hd κ
  have hlinbd := linbd_of_run hd κ
  have hlinreg := linreg_of_run hd κ
  have hf : BAt d _ := (UpdateRecords.forConstructionsK_of_facts
    (Ψ := fun p kit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d) =>
      ∀ (n : ℕ) (st : State d), IsAdmissibleHierarchy p.S n st.labels →
        ∀ D ∈ holes p st.labels, D.rootRadius ≤ p.S.r n / 4)
    (fun p hF kit Ω _ P X n st hH D hD => ((hF.holeFacts n st hH).hole D hD).2.2.2.2.1)) κ
  refine BAt.mono ((((hf.and hst).and hid).and hlinbd).and hlinreg) ?_
  rintro K E α S η ⟨⟨⟨⟨hf, hst⟩, hid⟩, hlinbd⟩, hlinreg⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell
    hscale hsym kit hkit run n hrun hIH _ hupd z ω hω _
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  obtain ⟨hrep0, dat, hdat, hfr, hrho, hh, hcont⟩ := hupd ω hω
  have hH := (hIH.h2 ω hω).1
  have hstate := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  have hm := measurableSet_mask (RepairCtx.ofRun p (good p kit run) run ω) n
  have hl1 := hlinbd Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
    dat hdat
  have hl2 := hlinreg Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
    dat hdat
  have F := hst Lam hLam hLamη kit hkit n (run.sigma n)
    ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω dat hH hω hstate hρ hskew
    hH3 (hf Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit n _ hH) hdat hcont hl1 hl2
  have hid' := hid Lam hLam hLamη kit hkit n (run.sigma n)
    ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω dat (run.upd n ω) hH hω
    hIH.h3_sigma hm hstate hρ hskew hH3 hdat F.nlCl F.linReg hrep0 hrho hh
  have hd0 : 0 < d := by omega
  have hcore := dec_pointwise_core hdat F.S F.F F.W0 F.geom F.Esupp hid'
  have hres : ∀ᵐ y ∂(volume : Measure (PDE.Vec d)),
      y ∉ (RepairCtx.ofRun p (good p kit run) run ω).mask n ∪ holeUnion p (run.state n ω) →
        dat.f 0 y = (run.state n ω).residual ω (S.m n) y := by
    filter_upwards [hdat.1] with y hy hyE
    rw [hy]
    have hm' : y ∈ ((RepairCtx.ofRun p (good p kit run) run ω).mask n ∪
        holeUnion p (run.state n ω))ᶜ := hyE
    unfold vecIndicator
    split_ifs with h
    · rfl
    · exact absurd hm' h
  have hf0 := hfr 0 (Nat.zero_le _)
  have hfn := hfr (nSub d) le_rfl
  refine ⟨decS p dat n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω,
    ?_, ?_⟩
  · filter_upwards [hcore, hres, hf0, hfn] with y h1 h2 h3 h4
    refine ⟨decS_nonneg y, fun hyE => ?_⟩
    rw [h3, h4, h2 hyE]
    exact h1 hyE
  · intro x _
    obtain ⟨N, hN, hT, -⟩ := UpdateStep7.bigL_eq_nat p n
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hrpos := F.r_pos
    have hrT : p.S.r n ≤ p.S.r (n + 1) := by rw [hT]; nlinarith only [hNr, hrpos]
    exact dec_S_avg hd0 F.geom F.rad F.cD hrpos hrT F.Esupp F.Enorm F.fin F.rho
      (UpdateStep7.deltaB_norm_aestronglyMeasurable hω) x

end IsotropicDrift.Construction

end
