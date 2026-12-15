/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.UpdateD.SubstepFail
public import IsotropicDrift.Proofs.UpdateD.CellFacts
public import IsotropicDrift.Proofs.UpdateD.StageTail
public import IsotropicDrift.Proofs.UpdateD.Frame
public import IsotropicDrift.Proofs.UpdateD.MassTransfer
import IsotropicDrift.Proofs.UpdateCells.Theorems
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.UpdateWeights.Main
import IsotropicDrift.Proofs.UpdateWeights.FamilyBound
import IsotropicDrift.Proofs.UpdateWeights.Counting
import IsotropicDrift.Proofs.UpdateWeights.Scales
import IsotropicDrift.Proofs.Excess.GeometryFacts
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.Realizations

/-!
# `p.update`(d): the failure probability of the stage test (Section 11)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

theorem update_d_tail_of_inputs (hd : 3 ≤ d)
    (hcontr : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      ∀ z : Fin d → ℤ, P {ω | ¬ contrTest p run n (good p kit run n) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))))
    (hborel : ForConstructionsKC fun C₁ p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, ∀ (z k : Fin d → ℤ), ∃ Yh : RealSpace d p.Lam → PDE.Vec d,
        (∀ ω : RealSpace d p.Lam, IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run ω.1).mask n) (run.state n ω.1) ω.1 (run.subResid n ω.1 ν)
          (cellCenter p n z k) (Yh ω)) ∧
        Measurable[realSigmaOn p.Lam (p.S.m n)
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] Yh)
    (hodd : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, ∀ (z k : Fin d → ℤ) (ω : RealSpace d p.Lam) (Y₁ Y₂ : PDE.Vec d),
        IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run ω.1).mask n) (run.state n ω.1) ω.1 (run.subResid n ω.1 ν)
          (cellCenter p n z k) Y₁ →
        IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1)).mask n)
          (run.state n (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1))
          (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1)
          (run.subResid n (reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1) ν)
          (cellCenter p n z k) Y₂ → Y₂ = -Y₁) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α)))) := by
  intro κ
  obtain ⟨C₀, hC₀⟩ := hborel κ
  have hoddκ := hodd κ
  have hcon := hcontr κ
  obtain ⟨CE, hCE1, hE⟩ := UpdateCells.cell_energy hd κ
  have hCP := UpdateCleanCell.forParameters_cleanCellParams hd
  let kit0 : Kit d := zeroKit κ.mollifier κ.partition
  have hΦ0 : MollifierSpec kit0.mollifier := κ.mollifier_spec
  obtain ⟨Cw, hCw, hW⟩ := update_weights_bound kit0 hΦ0 hd
  obtain ⟨Csup, -, hsup⟩ := weight_support_card kit0 hΦ0 hd
  have hH := (forHierarchyScales_geometryFacts (d := d) hd).and
    ((obstacle_nesting (d := d) hd).and (weights_scale_margin.and
      ((weightFamilies_card_le_pow kit0 hΦ0 hd).and hW)))
  have hall := hC₀.and (hoddκ.and (hcon.and (hE.and (hCP.and hH))))
  refine eventuallyDim_mono hall ?_
  rintro K E ⟨h1, h1', h2, h3, h4, h5⟩ α hα hαd
  have hC₁ : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  have hCa : 0 < Cw + 1 := by linarith
  obtain ⟨c₁, hc₁, mbar, Htail⟩ := substep_fail_tail hd K hα κ.partition_spec
    (CE := CE) (C₁ := max C₀ 0) (Ca := Cw + 1) (by linarith) hC₁ hCa
  obtain ⟨M₂, hM₂⟩ := stage_tail_arith K hd hα hc₁ (nSub d)
  have hS := (h1 α hα hαd).and ((h1' α hα hαd).and ((h2 α hα hαd).and ((h3 α hα hαd).and
    ((h4 α hα hαd).and (h5 α hα hαd)))))
  unfold EventuallyScales at hS ⊢
  filter_upwards [hS, eventually_ge_atTop (max mbar M₂)] with m hS hm
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  filter_upwards [hS, hPos] with η hS hη
  intro S hSm Lam hL1 hL2 Ω _ P _ a bs henv hst hell hsc hsy kit hk
  obtain ⟨H1, H1', H2, H3, H4, H5⟩ := hS S hSm
  intro run n hrun hind hsref hupd z
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hborelP := H1 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun hind hsref hupd
  have hoddP := H1' Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun hind hsref hupd
  have hconP := H2 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun (hind n le_rfl)
    hsref
  have hEn : CellEnergyAt p kit CE := H3 Lam hL1 hL2 kit hk
  have hcc := H4 Lam hL1 hL2
  obtain ⟨hgeo, hnest, hmar, hcard, hweight⟩ := H5
  have hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω) :=
    ae_realize_mem hd hα hη henv hell hsc
  have hmollkit : kit.mollifier = kit0.mollifier := hk.2.2.2.2.2.2.2.1
  have hkitpart : kit.partition = κ.partition := hk.2.2.2.2.2.2.2.2
  have hΦ : MollifierSpec kit.mollifier := by rw [hmollkit]; exact hΦ0
  have hsub : ∀ ν < nSub d, P {ω | ¬ substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j)
      z (realize a bs ω)} ≤
      ENNReal.ofReal (Real.exp (-(c₁ * p.S.r n ^ (1.9 * p.K.delta1 p.α)))) := by
    intro ν hν
    have hbo := hborelP ν hν z
    choose Yh hYh1 hYh2 using hbo
    have hodd_k : ∀ k (ω : RealSpace d p.Lam),
        Yh k ⟨reflectR (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) ω.1,
          inRealizationSpace_reflectR ω.2 _⟩ = -Yh k ω := fun k ω =>
      hoddP ν hν z k ω _ _ (hYh1 k ω) (hYh1 k ⟨_, inRealizationSpace_reflectR ω.2 _⟩)
    have hT := fun k => mass_transfer henv hst hsy hX (p.S.m n)
      (cube (cellCenter p n z k) (0.4 * updateRange p C₀ n ν))
      (fun i => z i + (3 : ℤ) ^ p.S.mShifted (n + 1) * k i) (Yh k) (hYh2 k) (hodd_k k)
    choose Yk hYk1 hYk2 hYk3 using hT
    let Y : Ω → (Fin d → ℤ) → PDE.Vec d := fun ω k => Yk k ω
    have hY1 : ∀ᵐ ω ∂P, ∀ k, IsCellMass p kit n ν
        ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
          run (realize a bs ω)).mask n) (run.state n (realize a bs ω)) (realize a bs ω)
        (run.subResid n (realize a bs ω) ν) (cellCenter p n z k) (Y ω k) := by
      refine ae_all_iff.mpr fun k => ?_
      filter_upwards [hYk1 k, hX] with ω hω hXω
      change IsCellMass _ _ _ _ _ _ _ _ _ (Yk k ω)
      rw [hω hXω]
      exact hYh1 k ⟨realize a bs ω, hXω⟩
    have hSH := hmar E η Lam n ν
    have hset : {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a} =
        {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit0 n ν z a} := by
      ext a
      simp only [Set.mem_ofPred_eq]
      rw [isCurrentWeight_congr p hmollkit]
    obtain ⟨hfin0, hcard0⟩ := hcard E η Lam n ν z (Nat.succ_le_of_lt hν)
    have hfam : ∀ a, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
        {k | a k ≠ 0}.Finite ∧ ∀ k, PDE.vecEuclideanNorm (a k) ≤
          (Cw + 1) * substepScale p n (ν + 1) / substepScale p n (ν + 1) ^ d := by
      intro a ha
      have ha0 : IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit0 n ν z a := by
        rcases ha with h | h
        · exact Or.inl h
        · exact Or.inr ((isCurrentWeight_congr p hmollkit n ν z a).mp h)
      refine ⟨(hsup p n ν z a hSH ha0).1, fun k => ?_⟩
      have h1 := hweight E η Lam n ν z a ha0 k
      have hS0 : 0 < substepScale p n (ν + 1) := weights_substepScale_pos p n (ν + 1)
      have h2 : substepScale p n (ν + 1) ^ (1 - (d : ℝ)) =
          substepScale p n (ν + 1) / substepScale p n (ν + 1) ^ d := by
        rw [Real.rpow_sub hS0, Real.rpow_one, Real.rpow_natCast]
      rw [h2] at h1
      refine h1.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS0.le)
        (pow_nonneg hS0.le d)
    have hf : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        x ∉ Vext p (run.state n (realize a bs ω)).labels →
          run.subResid n (realize a bs ω) ν x = 0 := by
      filter_upwards [hX] with ω hω
      have hadm := ((hind n le_rfl).h2 _ hω).1
      exact resid_zero_off_vext ((hnest n _ hadm).2.1.trans (hnest n _ hadm).2.2)
        (hgeo.vext n _ hadm) (hupd _ hω) hν
    have henergy : ∀ᵐ ω ∂P, ∀ k : Fin d → ℤ,
        Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run (realize a bs ω)).mask n) →
        ∀ (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsCellSolution p kit n (run.state n (realize a bs ω)) (realize a bs ω)
            (cellCenter p n z k) j u Du →
          eLpNorm (fun x => PDE.vecEuclideanNorm
              (vecIndicator (Vext p (run.state n (realize a bs ω)).labels) Du x)) 2
            (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
          ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d)) := by
      filter_upwards [hX] with ω hω k _ j u Du hsol
      have hind' := hind n le_rfl
      obtain ⟨hadm, -⟩ := hind'.h2 _ hω
      obtain ⟨-, -, hρ, hskew, hH3⟩ := hind'.h3 _ hω
      have hrep := hrun.state_representative n le_rfl (realize a bs ω)
      exact cell_energy_at hd hEn hadm hω hcc.1 hcc.2.1 hrep hρ hskew hH3
        ((hcc.2.2.2.2 n _ hadm).1) _ j u Du hsol
    have hrange : ∀ k, Measurable[fieldSigma a bs (p.S.m n)
        (cube (cellCenter p n z k) (0.4 * updateRange p (max C₀ 0) n ν))]
        (fun ω => Y ω k) := by
      intro k
      rw [updateRange_max]
      exact hYk2 k
    exact Htail p kit hkitpart hΦ rfl rfl ((le_max_left _ _).trans (hSm ▸ hm)) n ν hSH z
      (by rw [hset]; exact hfin0) (by rw [hset]; exact hcard0) hfam P a bs 1 η α hsc _ _ _ _ hf
      henergy Y hY1 hrange (fun k => hYk3 k)
  have hb : 0 ≤ Real.exp (-(c₁ * p.S.r n ^ (1.9 * p.K.delta1 p.α))) := (Real.exp_pos _).le
  have hkey := stage_fail_le P (nSub d)
    (fun ω => contrTest p run n (good p kit run n) z (realize a bs ω))
    (fun ν ω => substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) z (realize a bs ω))
    (Real.exp_pos _).le hb (hconP z) hsub
  refine hkey.trans (ENNReal.ofReal_le_ofReal ?_)
  exact hM₂ S (hSm ▸ (le_max_right _ _).trans hm) n

end IsotropicDrift.UpdateD

end
