/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.UpdateD.MassTransfer
public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.UpdateD.SubstepLocal
import IsotropicDrift.Proofs.UpdateConcentration.SubstepTail
import IsotropicDrift.Proofs.UpdateD.CellMassUnique
import IsotropicDrift.Proofs.UpdateD.WeightWindow
import IsotropicDrift.Proofs.UpdateD.Frame
import IsotropicDrift.Proofs.ContrLocality.Main
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Proofs.UpdateCells.Theorems
import IsotropicDrift.Proofs.UpdateWeights.FamilyBound
import IsotropicDrift.Proofs.UpdateWeights.Counting
import IsotropicDrift.Proofs.UpdateWeights.Scales
import IsotropicDrift.Proofs.UpdateCleanCell.Excess
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Foundations.Params.BaseRows

/-!
# `p.update`(d), locality of the stage test (Section 11)

`𝒯_n(z)` is a Borel function of `ω_{m_n}` on `z + 58 T □₀` (reach `29 T`): the contraction test is
local on `z + 5 T □₀` (`contrTest_measurable_covariant`), and each substep test is a finite
intersection of events `|Σ_W a_W · Y_W| ≤ …` of cell masses measurable in windows contained in
`z + 58 T □₀`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

theorem update_d_local_of_inputs (hd : 3 ≤ d)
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
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] Yh) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) := by
  intro κ
  obtain ⟨C₀, hC₀⟩ := hborel κ
  have hCL := contrTest_measurable_covariant hd κ
  obtain ⟨Csol, -, hsol⟩ := UpdateCells.cell_solution_exists_unique hd κ
  have hmar := (weights_scale_margin (d := d))
  have hall := hC₀.and (hCL.and (EventuallyDim.and hsol (by
    unfold ForHierarchyScales at hmar; exact hmar)))
  refine eventuallyDim_mono hall ?_
  rintro K E ⟨h1, h2, h3, h4⟩ α hα hαd
  have hC₁ : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  obtain ⟨Q, hQ⟩ := ScaleParameters.eventually_substep_scales K hd hα
  obtain ⟨M₃, hM₃⟩ := eventually_updateRange_le K hd hα hC₁
  have hS := (h1 α hα hαd).and ((h2 α hα hαd).and ((h3 α hα hαd).and (h4 α hα hαd)))
  unfold EventuallyScales at hS ⊢
  filter_upwards [hS, eventually_ge_atTop (max Q M₃)] with m hS hm
  filter_upwards [hS] with η hS
  intro S hSm Lam hL1 hL2 Ω _ P _ a bs henv hst hell hsc hsy kit hk
  obtain ⟨H1, H2, H3, H4⟩ := hS S hSm
  intro run n hrun hind hsref hupd
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hborelP := H1 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun hind hsref hupd
  have hCLP := H2 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun (hind n le_rfl)
    hsref
  have hsolP := H3 Lam hL1 hL2 kit hk
  have hΦ : MollifierSpec kit.mollifier := by rw [hk.2.2.2.2.2.2.2.1]; exact κ.mollifier_spec
  have hkitpart : kit.partition = κ.partition := hk.2.2.2.2.2.2.2.2
  obtain ⟨Csup, -, hsup⟩ := weight_support_card kit hΦ hd
  intro y
  let _ : MeasurableSpace (RealSpace d p.Lam) :=
    realSigmaOn p.Lam (p.S.m n) (cube (latticePoint y) (2 * (29 * p.S.r (n + 1))))
  have hset : {ω : RealSpace d p.Lam | stageTest p kit run n y ω.1} =
      {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) y ω.1} ∩
        ⋂ ν ∈ Finset.range (nSub d), {ω : RealSpace d p.Lam |
          substepAt p kit run n ν (fun j (_ : j ≤ n) => good p kit run j) y ω.1} := by
    ext ω
    simp [stageTest, Finset.mem_range]
  rw [hset]
  refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ fun ν hν => ?_)
  · have hr : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
    have hsub : cube (latticePoint y) (5 * p.S.r (n + 1)) ⊆
        cube (latticePoint y) (2 * (29 * p.S.r (n + 1))) :=
      UpdateCleanCell.cube_mono_side (by linarith)
    exact realSigmaOn_mono_region hsub _ (hCLP.1 y)
  · have hν' : ν < nSub d := Finset.mem_range.mp hν
    have hbo := hborelP ν hν' y
    choose Yh hYh1 hYh2 using hbo
    have hSH := H4 E η Lam n ν
    have hν1 : ν + 1 ≤ nSub d := Nat.succ_le_of_lt hν'
    obtain ⟨hfin, -⟩ := weightFamilies_card_le kit hΦ hd p n ν y hν1 hSH
    have hratio : ∀ j, j + 1 ≤ nSub d →
        1000 * substepScale p n j ≤ substepScale p n (j + 1) := by
      intro j _
      have h : 1000 ≤ substepScale p n (j + 1) / substepScale p n j :=
        ((hQ p.S ((le_max_left _ _).trans (hSm ▸ hm)) n).2 j).1
      exact (le_div_iff₀ (substepScale_pos p n j)).mp h
    have hD := hM₃ p rfl rfl ((le_max_right _ _).trans (hSm ▸ hm)) n ν
    refine substep_event_local p kit n ν y (Lam := p.Lam) (p.S.m n)
      (cube (latticePoint y) (2 * (29 * p.S.r (n + 1)))) (updateRange p C₀ n ν)
      (fun ω => (RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
        run ω).mask n) (fun ω => run.state n ω) (fun ω => run.subResid n ω ν) Yh hYh1 hYh2 ?_ hfin
      (fun a ha => (hsup p n ν y a hSH ha).1) ?_
    · intro k ω Y₁ Y₂ h₁ h₂
      have hind' := hind n le_rfl
      obtain ⟨hadm, -⟩ := hind'.h2 _ ω.2
      obtain ⟨-, -, hρ, hskew, -⟩ := hind'.h3 _ ω.2
      have hrep := hrun.state_representative n le_rfl ω.1
      refine isCellMass_unique p kit κ.partition_spec hkitpart n ν _ _ ω.1 _
        (cellCenter p n y k) (UpdateConcentration.rShifted_pos p (n + 1)) ?_ h₁ h₂
      intro j u Du u' Du' hs hs'
      exact ((hsolP n (run.state n ω.1) ω.1 (cellCenter p n y k) hadm ω.2 hrep hρ hskew j).2
        u Du u' Du' hs hs').2
    · intro a ha k hk
      have := weight_window kit hΦ hd p n ν y (max C₀ 0) hν1 hSH hratio hD ha k hk
      rwa [updateRange_max] at this

end IsotropicDrift.UpdateD

end
