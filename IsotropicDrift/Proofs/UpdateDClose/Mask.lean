/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.ShiftField
import IsotropicDrift.Proofs.UpdateDClose.Level
import IsotropicDrift.Proofs.UpdateDClose.Extend
import IsotropicDrift.Proofs.RecordsBorelGroups.Export
import IsotropicDrift.Proofs.UpdateMeasMass.RunLocal
import IsotropicDrift.Proofs.UpdateSubstepLocal.Scales
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Foundations.RunObligations.Prefix

/-!
# The mask `𝒫_n^-` of a run through stage `n` is `F_{m_n}(ℝ^d)`-measurable (Section 13, Section 11)

`updfin_mask_measurableSet`: given `p.update`(a), for a run through stage `n` with `𝒮(i)`,
`i ≤ n`, the events `{x ∈ 𝒫_n^-}` are `F_{m_n}(ℝ^d)`-measurable.  The run is extended by one
stage, which does not change `𝒫_n^-`; the mask of the extended run is `F_{m_{n+1}}(ℝ^d)`-measurable
(`rbg_mask_measurable`); and the mask is local, so it does not read the drifts `b_k`, `k > m_n`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The mask of a run does not read the drifts above level `m_n`** (Section 11): two
realizations with the same `a` and the same `b_k`, `k ≤ m_n`, have the same mask `𝒫_n^-`. -/
theorem updfin_mask_determined (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : RealSpace d p.Lam, ω.1.a = ω'.1.a → (∀ k ≤ p.S.m n, ω.1.b k = ω'.1.b k) →
      ∀ x : PDE.Vec d, (x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n ↔
        x ∈ (RepairCtx.ofRun p (good p kit run) run ω'.1).mask n) := by
  refine (forConstructionsK_subLocScales hd).mono ?_
  rintro p kit Ω _ P X ⟨-, -, κ, F⟩ run n hRun hI ω ω' ha hb x
  obtain ⟨hm, hr, hr0⟩ := subLoc_scale_mono_upTo p
  have hW : IsOpen (Metric.ball x 1) := Metric.isOpen_ball
  have hV := subLoc_isOpen_thicken (subLocMaskReach p n) hW
  have hVb := subLoc_isBounded_thicken (subLocMaskReach p n)
    (Metric.isBounded_ball (x := x) (r := 1))
  have hag : SubLocRealAgree (p.S.m n)
      (thicken (30 * p.S.r n) (thicken (subLocMaskReach p n) (Metric.ball x 1))) ω.1 ω'.1 :=
    ⟨by rw [ha], fun k hk => by rw [hb k hk]⟩
  have hAB := subLoc_agreeBelow_of_realAgree_upTo hRun hI (ω := ω) (ω' := ω')
    hV hVb (hm n) (hr n) hr0 hag
  exact (SubLocScales.data_of_agreeBelow_upTo F hRun hI ω.2 ω'.2 hW
    hAB).1.mask x (Metric.mem_ball_self one_pos)

/-- **The points of the mask `𝒫_n^-` are `F_{m_n}(ℝ^d)`-measurable** (Section 13), from
`p.update`(a). -/
theorem updfin_mask_measurableSet (hd : 3 ≤ d)
    (h_update_a :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ x : PDE.Vec d, @MeasurableSet (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ)
        {ω | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n} := by
  have hloc := IsotropicDrift.Proofs.RecordsBorelGroups.rbg_mask_measurable hd (ForConstructionsK.mono h_update_a
    fun _ _ _ _ _ _ h run n h1 h2 h3 => (h run n h1 h2 h3).1)
  refine (ForConstructionsK.and (ForConstructionsK.and (updfin_exists_run_succ hd h_update_a)
    hloc) (updfin_mask_determined hd)).mono ?_
  intro p kit Ω _ P X ⟨⟨hext, hmask⟩, hdet⟩ run n hRun hI x
  obtain ⟨run', hag, hRun'⟩ := hext run n hRun hI
  have hI' : ∀ i ≤ n, InductionHypothesis p kit P X run' i :=
    fun i hi => hag.inductionHypothesis hi (hI i hi)
  have heq (ω : Realization d) : (RepairCtx.ofRun p (good p kit run) run ω).mask n =
      (RepairCtx.ofRun p (good p kit run') run' ω).mask n :=
    RepairCtx.mask_congr_prefix (c := RepairCtx.ofRun p (good p kit run) run ω)
      (c' := RepairCtx.ofRun p (good p kit run') run' ω) (n := n) rfl rfl
      (fun j hj => congrFun (hag.state j hj) ω)
      (fun j hj => funext fun z => congrFun (congrFun (hag.good_eq p kit j hj) z) ω)
      (fun j hj => congrFun (hag.upd j hj) ω)
  have h1 := (hmask run' n hRun' hI' n le_rfl).2 x
  simp only [← heq] at h1
  have h2 : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω : RealSpace d p.Lam =>
      x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n := by
    let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
    exact measurableSet_setOfPred.1 h1
  have h3 : Measurable[realSigmaOn p.Lam (p.S.m n) univ] fun ω : RealSpace d p.Lam =>
      x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n :=
    measurable_realSigmaOn_univ_of_level h2 fun ω ω' ha hb =>
      propext (hdet run n hRun hI ω ω' ha hb x)
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
  exact measurableSet_setOfPred.2 h3

end IsotropicDrift.Construction

end
