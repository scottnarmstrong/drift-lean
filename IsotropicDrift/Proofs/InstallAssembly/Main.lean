/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Proofs.InstallAssembly.KCEnv
import IsotropicDrift.Proofs.InstallAssembly.Facts
import IsotropicDrift.Proofs.InstallAssembly.AbsorbScales
import IsotropicDrift.Proofs.InstallAssembly.ArithMain
import IsotropicDrift.Proofs.InstallAssembly.ClaimII
import IsotropicDrift.Proofs.InstallAssembly.ClaimIII
import IsotropicDrift.Proofs.InstallAssembly.ClaimIVavg
import IsotropicDrift.Proofs.InstallAssembly.QHalf
import IsotropicDrift.Proofs.InstallAssembly.GroupCount
import IsotropicDrift.Proofs.InstallAssembly.Countable
import IsotropicDrift.Proofs.InstallAssembly.Removed
import IsotropicDrift.Proofs.InstallAssembly.ZetaGrad
import IsotropicDrift.Proofs.InstallAssembly.Measurable
import IsotropicDrift.Proofs.InstallAssembly.ArithIV
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.InstallProfile.Local
import IsotropicDrift.Proofs.InstallProfile.Geometry
import IsotropicDrift.Proofs.InstallProfile.Profile
import IsotropicDrift.Proofs.InstallProfile.RepProfile
import IsotropicDrift.Proofs.InstallI.Main
import IsotropicDrift.Proofs.SweepInstall.Input
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.UnitClose.Unit
import IsotropicDrift.Proofs.Excess.RadialCube
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# Proposition `p.install` (Section 4), proof Section 13, from `update_a`

`installed_fields_of_update_a` is the statement `installed_fields`
with its quantifier order and prefix, from the single explicit hypothesis `update_a` (the statement
`update_a`, as `ForConstructionsK`), the library `unit_trace_solution_of_update_a`,
`installation_sweep_input`, `repair_cutoffs_sweep`, `installed_fields_i_of_inputs` and
`rep_profile_of_inputs`, and the lemmas of `InstallAssembly`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.install`** (Section 4, proof Section 13) from `update_a`. -/
theorem installed_fields_of_update_a (hd : 3 ≤ d)
    (update_a :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ForConstructionsKC fun C p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          -- (i)
          (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
              (run.state (n + 1) ω).fields.drho ∧
            ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
              ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
              (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                c.rGroup kit n γ (w γ) x) ∧
          (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
          (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) ∧
          -- (ii)
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
              (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x) ∧
          (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤
              C * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
          -- (iii)
          (ENNReal.ofReal (p.S.r (n + 1)) *
              eLpNorm (fun x => PDE.vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
            ENNReal.ofReal (C * p.S.r n ^ (-(2.19 * p.K.tau p.α)))) ∧
          -- (iv)
          ∀ x : PDE.Vec d,
            volume (cube x (p.S.r (n + 1))) / 2 ≤
              volume (cube x (p.S.r (n + 1)) \
                ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                  eBall β.center (4 * (cRad d * β.radius))) ∧
            avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
                (cube x (p.S.r (n + 1)) \
                  ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                    eBall β.center (4 * (cRad d * β.radius)))
                ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
                  |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
              ENNReal.ofReal (C * p.S.r n ^ (-(2.55 * p.K.tau p.α))) := by
  have h_unit := unit_trace_solution_of_update_a hd update_a
  have h_sweep := installation_sweep_input hd
  have h_cutoffs := repair_cutoffs_sweep (d := d)
  have hIKC := installed_fields_i_of_inputs hd h_unit h_sweep h_cutoffs
  have hPKC := rep_profile_of_inputs hd h_unit h_sweep h_cutoffs update_a
  obtain ⟨cS, hcS2, Cu, hunit⟩ := h_unit
  obtain ⟨Ccount, hCc0, hFP⟩ := instAsm_group_facts (d := d)
  obtain ⟨Crad, hCrad, hradc⟩ := exists_avgLpNorm_radial_two_sub_d_cube (d := d) hd
  have hK₁ := ((((hunit.and h_sweep).and update_a).and
      (forConstructionsK_of_forParameters hFP)).and
      (forConstructionsK_of_forParameters h_cutoffs)).and
      (forConstructionsK_of_forParameters (installProfile_all_facts (d := d)))
  refine instAsm_KC_of_env₂ hK₁ hIKC hPKC (fun κ C₂ C₃ => ?_)
  have hC₁ : 1 ≤ max C₃ 1 := le_max_right _ _
  refine ⟨2 * max C₃ 1, _, ((((harnack_kit_standing hd κ).and (enlargement_chain hd)).and
    (enlargement_inclusions hd)).and (installProfile_dim_facts (d := d) cS)).and
    (instAsm_absorb_scales (max C₃ 1) Cu Ccount Crad (by linarith only [hC₁])), ?_⟩
  intro p kit Ω _ P X hL1 hkit hΦ hΨ₁ hΨ₂ hΨ₃ run n hn hrun hIH ω hω c hc w hw
  obtain ⟨⟨⟨⟨⟨hunitC, hsw⟩, hup⟩, hfp⟩, hcut⟩, hallf⟩ := hΨ₁
  obtain ⟨⟨⟨⟨hstd, hchain⟩, hincl⟩, hdim⟩, habs⟩ := hΦ
  obtain ⟨hcEff, -, hcShell⟩ := hdim
  subst hc
  have hRunn : IsRunUpTo p kit P X run n := hrun.restrict (Nat.le_succ n)
  have hupd : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  have hlab : (run.state (n + 1) ω).labels =
      (RepairCtx.ofRun p (good p kit run) run ω).nextLabels n :=
    (hrun.step n (Nat.lt_succ_self n) ω hω).2.1
  set c : RepairCtx d := RepairCtx.ofRun p (good p kit run) run ω with hcdef
  have hcp : c.p = p := rfl
  have hIn := hIH n le_rfl
  have hst : IsAdmissibleHierarchy p.S n (c.st n).labels ∧ LabelCountFive p.S (c.st n).labels :=
    hIn.h2 ω hω
  obtain ⟨⟨hd3, hsc⟩, hfpc⟩ := hfp
  obtain ⟨⟨hWc, hcaps⟩, hnextAdm, hGgrp, hsep⟩ := hfpc c hcp n hn hst.1 hst.2
  have hcutP := hcut c hcp n hn hst.1 hst.2
  have hallP := hallf c hcp n hn hst.1 hst.2
  obtain ⟨hr1, hτ, h4, hTlo, hThi⟩ := hsc n
  obtain ⟨hS1, hS2, hS3, hS4⟩ := habs n
  have hR : ∀ γ ∈ c.admitted n, 0 < γ.radius := fun γ hγ => (hGgrp γ hγ).radius_pos
  have hcS2 : 2 ≤ p.K.cShell := hcS2.trans hcShell
  -- the constants
  set C₁ : ℝ := max C₃ 1 with hC₁def
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  set Λ : ℝ := C₁ * 2 ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) with hΛdef
  have hlog0 : 0 ≤ Real.log (p.S.r n) := Real.log_nonneg hr1
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) := Real.rpow_nonneg (by norm_num) _
    positivity
  have hprof0 : ∀ γ ∈ c.admitted n, ∀ x, 0 ≤ c.profile n γ x := by
    intro γ hγ x
    have hG := hGgrp γ hγ
    exact installProfile_profile_nonneg c n hG.cores_fin hG.anc_fin
      (show 0 ≤ c.p.K.cShell by
        change 0 ≤ p.K.cShell
        linarith only [hcS2])
      (fun co hco => (hG.core_fact co hco).1) (fun α hα => (hG.cand_fact α hα).1.le) x
  -- the cited statements at this step
  have hI := hΨ₂ run n hn hrun hIH ω hω c rfl w hw
  have hPr := hΨ₃ run n hn hRunn hIH hupd ω hω c rfl
  have hu' := hunitC hcShell run n hn hRunn hIH hupd ω hω c rfl
  have hsw' := hsw run n hn hRunn hIH hupd ω hω
  have hupd' := (hup run n hRunn hIH hupd).2.2.2 ω hω
  obtain ⟨-, -, -, -, -, -, hcoeff⟩ := hupd'
  -- the removed set
  set H := c.nextLabels n with hHdef
  set U := removedSet p (n + 1) H with hUdef
  have hUw : U = wSet n H 7 := (wSet_seven n H).symm
  have hch := hchain n H hnextAdm
  have hin := hincl n H hnextAdm
  have hUopen : IsOpen U := by
    rw [hUw]
    exact hch.1 7
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hW47 : wSet n H 4 ⊆ wSet n H 7 := by
    intro x hx
    have h1 := hch.2.1
    exact h1 6 (h1 5 (h1 4 hx))
  -- the coefficient
  have ha : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ U → OpNormLe (c.aNew n x - 1) (1 / 4) := by
    filter_upwards [hcoeff] with x hx hxU
    have h4 : x ∉ dilatedSet p n (run.state n ω).labels 4 := by
      show x ∉ dilatedSet p n (c.st n).labels 4
      rw [← hallP.2.1.2.1, dilatedSet_eq_wSet]
      exact fun h => hxU (by rw [hUw]; exact hW47 h)
    exact OpNormLe.mono (hx h4) (by linarith only [hcEff])
  -- the sweep and the cutoff
  have hD : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      PDE.vecEuclideanNorm ((w γ).dzeta x) ≤ (0.21 * γ.radius)⁻¹ :=
    fun γ hγ => ((hsw'.1 γ hγ).2 (w γ) (hw γ hγ)).2.1
  have hold : ∀ γ ∈ c.admitted n, ∀ β ∈ (c.st n).labels,
      ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))), (w γ).dzeta x = 0 :=
    fun γ hγ => ((hsw'.1 γ hγ).2 (w γ) (hw γ hγ)).2.2
  have hsupp : ∀ γ ∈ c.admitted n,
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius) :=
    fun γ hγ => (hcutP.2 γ hγ).2.1
  have hoffγ : ∀ γ ∈ c.admitted n, ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
      c.gGroup n γ (w γ) x = 1 ∧ c.haddGroup kit n γ (w γ) x = 0 :=
    fun γ hγ x hx => (hcutP.2 γ hγ).2.2.2.1 kit (w γ) x hx
  have hβpos : ∀ β ∈ (c.st n).labels, 0 < β.radius := fun β hβ => (hst.1.1.1 β hβ).1
  have hcount : (c.st n).labels.Countable :=
    instAsm_labels_countable _ (fun k => p.S.r k) (fun k => hierarchy_radius_pos p.S k)
      (fun k y => Set.finite_of_encard_le_coe (hst.2 k y))
  have hinc151 : U ⊆ ballUnion 1.51 (upTo H (n + 1)) := by
    rw [hUw]
    exact hin.2.2.2
  have hinc150 : ballUnion 1.50 (upTo H (n + 1)) ⊆ U := by
    rw [hUw]
    exact hin.2.2.1
  -- measurability
  have hrepr := hrun.upd_representative n (Nat.lt_succ_self n) ω
  have haA : AEStronglyMeasurable (c.aNew n) (volume : Measure (PDE.Vec d)) :=
    instAsm_aesm_mat fun i j => by
      show AEStronglyMeasurable
        (fun x => (run.upd n ω).rho x * ω.a x i j - (run.upd n ω).h x i j) volume
      exact (hrepr.1.aestronglyMeasurable.mul (instAsm_aesm_entry hω.1 i j)).sub
        (hrepr.2.1.matrix_elem i j).aestronglyMeasurable
  have hdz : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (w γ).dzeta (volume : Measure (PDE.Vec d)) :=
    fun γ hγ => instAsm_aesm_vec fun i => by
      have := ((hw γ hγ).2.2.2.1 i).aestronglyMeasurable
      rwa [Measure.restrict_univ] at this
  have hΘ : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (c.pGroup kit n γ (w γ))
      (volume.restrict (eBall γ.center (1.50 * γ.radius))) := by
    intro γ hγ
    have hinput := ((hsw'.1 γ hγ).2 (w γ) (hw γ hγ)).1
    have hspec : SweepSpec κ p kit.sweepQ kit.sweepTheta := hkit.2.2.2.2.2.1
    have hconcl := (((hspec (hstd p.E p.η p.Lam) n).1 _ _ hcutP.1 γ.center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius)) _).1) _ hinput
    obtain ⟨DQ, DΘ, hQ, -, hΘ', -⟩ := hconcl
    exact instAsm_aesm_mat fun i j => (hΘ'.1 i j).aestronglyMeasurable
  have hgA : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (c.gGroup n γ (w γ))
      (volume : Measure (PDE.Vec d)) :=
    fun γ hγ => instAsm_gGroup_aesm c n γ (w γ) (hw γ hγ).2.1
  have hhA : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (c.haddGroup kit n γ (w γ))
      (volume : Measure (PDE.Vec d)) :=
    fun γ hγ => instAsm_haddGroup_aesm c kit n γ (w γ) (hΘ γ hγ)
  have hrg : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (c.rGroup kit n γ (w γ))
      (volume : Measure (PDE.Vec d)) :=
    fun γ hγ => instAsm_rGroup_aesm c kit n γ (w γ) (hR γ hγ).le (hw γ hγ).2.1 haA (hdz γ hγ)
      (hΘ γ hγ)
  have hrAll := instAsm_rAll_aesm c kit n w hR hrg
  have hAm : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (instAsmA c kit n γ (w γ))
      (volume : Measure (PDE.Vec d)) :=
    fun γ hγ => instAsmA_aesm c kit n γ (w γ) (hgA γ hγ) (hhA γ hγ)
  -- the profile bound with the constant `Λ`
  have hm2 : (1 : ℝ) ≤ ((n : ℝ) + 10) ^ 2 := by nlinarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hprofΛ : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.49 * γ.radius), x ∉ U →
      |(w γ).u x - 1| + matNorm (c.pGroup kit n γ (w γ) x) ≤ Λ * c.profile n γ x := by
    intro γ hγ x hx hxU
    refine (hPr γ hγ (w γ) (hw γ hγ) x hx hxU).trans ?_
    have hC31 : C₃ ≤ C₁ := le_max_left _ _
    have hP0 := hprof0 γ hγ x
    have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (C₃ * ((n : ℝ) + 10) ^ 2) := Real.rpow_nonneg (by norm_num) _
    have hpow : (2 : ℝ) ^ (C₃ * ((n : ℝ) + 10) ^ 2) ≤ (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hC31 (sq_nonneg _))
    have h1 : C₃ * (2 : ℝ) ^ (C₃ * ((n : ℝ) + 10) ^ 2) ≤
        C₁ * (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) :=
      calc C₃ * (2 : ℝ) ^ (C₃ * ((n : ℝ) + 10) ^ 2)
          ≤ C₁ * (2 : ℝ) ^ (C₃ * ((n : ℝ) + 10) ^ 2) := mul_le_mul_of_nonneg_right hC31 hX
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith only [hC₁1])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlog0) hP0
  -- (ii)
  have hrpow : (0 : ℝ) ≤ p.S.r n ^ (-(0.19 * p.K.tau p.α)) :=
    Real.rpow_nonneg (zero_le_one.trans hr1) _
  have hK0' : 0 ≤ Λ * |Cu| * p.S.r n ^ (-(0.19 * p.K.tau p.α)) :=
    mul_nonneg (mul_nonneg hΛ0 (abs_nonneg _)) hrpow
  have hKprof : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.49 * γ.radius), x ∉ U →
      Λ * c.profile n γ x ≤ Λ * |Cu| * p.S.r n ^ (-(0.19 * p.K.tau p.α)) := by
    intro γ hγ x hx hxU
    have hxW : x ∈ repairBall γ := by
      refine lt_of_lt_of_le (show PDE.vecEuclideanNorm (x - γ.center) < 1.49 * γ.radius from hx) ?_
      linarith only [hR γ hγ]
    have hxo : x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius) := by
      refine ⟨hxW, fun h => ?_⟩
      obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp h
      have h1 := instAsm_off_candidates c n hinc150 hγ hxU hα
      have h2 : PDE.vecEuclideanNorm (x - α.center) < 1.01 * α.radius := hxα
      have h3 := (hGgrp γ hγ).cand_fact α hα
      linarith only [h1, h2, h3.1]
    have h := (((hu' γ hγ).2.2 (w γ).u (w γ).du (hw γ hγ).1 (hw γ hγ).2.1).2.2.2 x hxo).2
    calc Λ * c.profile n γ x ≤ Λ * (|Cu| * p.S.r n ^ (-(0.19 * p.K.tau p.α))) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hrpow)) hΛ0
      _ = _ := by ring
  have hii := instAsm_claim_ii c kit n w U hΛ0 hK0' hR hprof0 hprofΛ hoffγ hKprof
  have hKfin : Λ * |Cu| * p.S.r n ^ (-(0.19 * p.K.tau p.α)) ≤
      2 * C₁ * p.S.r n ^ (-(0.17 * p.K.tau p.α)) :=
    (instAsm_ii_absorb hr1 hS1).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (zero_le_one.trans hr1) _) (by linarith only [hC₁1]))
  have hΛle : Λ ≤ (2 : ℝ) ^ (2 * C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) := by
    have h1 := instAsm_C_le_pow hC₁1 hm2
    have h2 : (2 : ℝ) ^ (2 * C₁ * ((n : ℝ) + 10) ^ 2) =
        (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h2]
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) := Real.rpow_nonneg (by norm_num) _
    calc Λ = C₁ * (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) := rfl
      _ ≤ (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (C₁ * ((n : ℝ) + 10) ^ 2) *
          Real.log (p.S.r n) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog0
          rw [mul_comm C₁]
          exact mul_le_mul_of_nonneg_left h1 h3
  -- (iii)
  have hΛW : 143 * (Λ * (p.capW0 n : ℝ)) ≤ p.S.r n ^ (0.0195 * p.K.tau p.α) := by
    refine le_trans ?_ hS2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWc hΛ0) (by norm_num)
  have hiii := instAsm_claim_iii hd c kit n w hGgrp hcS2 hr1 hτ h4 hThi hcaps hβpos hcount
    hinc151 hsupp hw hD hold hΛ0 hprofΛ ha hrAll hΛW
  refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    rw [hlab]
    refine (hii.1 γ hγ).mono fun x hx hxU => (hx hxU).trans ?_
    exact mul_le_mul_of_nonneg_right hΛle (hprof0 γ hγ x)
  · rw [hlab]
    exact hii.2.mono fun x hx hxU => (hx hxU).trans hKfin
  · refine hiii.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hr1) _)
      (by linarith only [hC₁1])
  · intro x
    rw [hlab]
    have hT0 : 0 < p.S.r (n + 1) := hierarchy_radius_pos p.S (n + 1)
    have hcapW : p.capW0 n = 5 * (20 + p.S.capN (n + 1 + 3)) := rfl
    set M : ℕ := 10 ^ d * (20 + p.S.capN (n + 1 + 3)) with hMdef
    have hcntH : ∀ y, {β ∈ H | β.generation = n + 1 ∧
        β.center ∈ cube y (p.S.r (n + 1))}.encard ≤ (M : ℕ∞) := fun y => hnextAdm.2.2.2 (n + 1) y
    have hMW : (M : ℝ) ≤ 10 ^ d * (p.capW0 n : ℝ) := by
      have : M ≤ 10 ^ d * p.capW0 n := by
        rw [hcapW, hMdef]
        exact Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast this
    set ρ : ℝ := (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) with hρdef
    have hρ0 : 0 ≤ ρ := by
      have := Real.rpow_nonneg (zero_le_one.trans hr1) (-(2.25 * p.K.tau p.α))
      positivity
    have hρT : ρ ≤ p.S.r (n + 1) := by
      have h1 : p.S.r n ^ (-(2.25 * p.K.tau p.α)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hτ])
      have hx0 := Real.rpow_nonneg (zero_le_one.trans hr1) (-(2.25 * p.K.tau p.α))
      calc ρ = ((1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α))) * p.S.r (n + 1) := rfl
        _ ≤ 1 * p.S.r (n + 1) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1, hx0]) hT0.le
        _ = _ := one_mul _
    have hρβ : ∀ β ∈ H, β.generation = n + 1 → 4 * (cRad d * β.radius) ≤ ρ := by
      intro β hβ hgen
      rcases hβ with hβ | ⟨γ, hγ, α, hα, rfl⟩
      · have := (hst.1.1.1 β hβ).2.2
        omega
      · exact ((hGgrp γ hγ).cand_fact α hα).2.1
    have hsmall := instAsm_hsmall hd hr1 hτ hT0 hWc (Nat.cast_nonneg _) hMW hρ0 le_rfl hS3
    have hhalf := instAsm_Q_half H (n + 1) M hT0 hρ0 hρT hcntH hρβ hsmall x
    have hN := instAsm_group_count c n hT0 M hcntH (fun γ hγ => (hGgrp γ hγ).anc_ne)
      (fun γ hγ α hα => ((hGgrp γ hγ).cand_fact α hα).2.2.1)
      (fun γ hγ => ⟨(hGgrp γ hγ).radius_pos, (hGgrp γ hγ).radius_le⟩) hsep x
    refine ⟨hhalf, ?_⟩
    have hBopen : IsOpen (⋃ β ∈ {β ∈ H | β.generation = n + 1},
        eBall β.center (4 * (cRad d * β.radius))) := by
      refine isOpen_biUnion fun β _ => ?_
      have : eBall β.center (4 * (cRad d * β.radius)) =
          (fun y => PDE.vecEuclideanNorm (y - β.center)) ⁻¹' Iio (4 * (cRad d * β.radius)) := rfl
      rw [this]
      exact isOpen_Iio.preimage
        (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    have hNr : (((4 * 3 + 1) ^ d * M : ℕ) : ℝ) ≤ 130 ^ d * (p.capW0 n : ℝ) := by
      push_cast
      calc (13 : ℝ) ^ d * (M : ℝ) ≤ 13 ^ d * (10 ^ d * (p.capW0 n : ℝ)) :=
            mul_le_mul_of_nonneg_left hMW (by positivity)
        _ = 130 ^ d * (p.capW0 n : ℝ) := by
            rw [← mul_assoc, ← mul_pow]
            norm_num
    have hbound := (instAsm_iv_bound hr1 hNr (Nat.cast_nonneg _) hWc hCrad.le hΛ0 hS4).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (zero_le_one.trans hr1) _) (show (1 : ℝ) ≤ 2 * C₁ by linarith only [hC₁1]))
    exact instAsm_claim_iv_avg hd c kit n w hGgrp hcS2 hr1 hτ h4 hThi hT0 hcaps hΛ0 U hUmeas
      hoffγ (fun γ hγ => hii.1 γ hγ) hAm hCrad.le hradc x _ hBopen hhalf _ hN hbound

end IsotropicDrift.Construction

end
