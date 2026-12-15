/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.Wrapper
public import IsotropicDrift.Proofs.RecordsMeasurable.Main
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `records_measurable`: the Borel clause with the installation inputs (Section 4, Section 13)

The library `records_measurable_of_inputs` takes the two global measurability inputs `h_meas_state`
and `h_meas_contact`.  `recInst_records_measurable_of_inputs` replaces `h_meas_state` by the
explicit measurability inputs of the installation (`recInst_h_meas_state_of_inputs`) and the first
conjunct of `p.update`(a) (a consequence of the full `h_update_a`).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields

namespace IsotropicDrift.Proofs.RecordsBorelInstall

variable {d : ℕ}

/-- **`p.records`(v), Borel clause**, with `h_meas_state` replaced by the installation inputs. -/
theorem recInst_records_measurable_of_inputs (hd : 3 ≤ d)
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
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    (h_inputs : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∃ (I : Type) (_ : Countable I) (ℓ : I → RealSpace d p.Lam → GroupBall d)
        (S : RealSpace d p.Lam → Set I),
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center) ∧
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius) ∧
      (∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω}) ∧
      (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) ∧
      (∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω =
        (recInstCtx p kit run ω).admitted n) ∧
      (∀ (ω : RealSpace d p.Lam) k,
        (windowIdx S (fun i ω => repairBall (ℓ i ω)) (recInstWindow d k) ω).Finite) ∧
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] (fun q :
        RealSpace d p.Lam × Vec d × Vec d => distN p (run.state n q.1.1).labels q.2.1 q.2.2) ∧
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] (fun ω =>
        dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩) ∧
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] (fun ω =>
        dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩) ∧
      (∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) ∧
      (∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x) ∧
      (∃ (J : Type) (_ : Countable J) (cand : I → J → RealSpace d p.Lam → CandBall d)
        (T : I → RealSpace d p.Lam → Set J),
        (∀ i j, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (cand i j ω).center) ∧
        (∀ i j, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (cand i j ω).radius) ∧
        (∀ i j, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | j ∈ T i ω}) ∧
        (∀ i ω, (T i ω).Finite) ∧
        (∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → InjOn (fun j => cand i j ω) (T i ω)) ∧
        (∀ (ω : RealSpace d p.Lam) i, i ∈ S ω →
          (fun j => cand i j ω) '' T i ω = (ℓ i ω).ancestry) ∧
        (∀ ω : RealSpace d p.Lam, InjOn (fun k : I × J =>
          (⟨(cand k.1 k.2 ω).center, (cand k.1 k.2 ω).radius, n + 1⟩ : Label d))
          {k | k.1 ∈ S ω ∧ k.2 ∈ T k.1 ω})) ∧
      Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (PendingEntry d)]
        (fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).pendingNext n))
    (h_meas_contact :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ z : Fin d → ℤ,
          MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
            {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
          Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
            (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
          MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
            {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z}) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} := by
  refine records_measurable_of_inputs hd h_update_a
    (recInst_h_meas_state_of_inputs hd ?_ h_inputs) h_meas_contact
  exact ForConstructionsK.mono h_update_a fun p kit Ω _ P X h run n hrun hI hstep =>
    (h run n hrun hI hstep).1

end IsotropicDrift.Proofs.RecordsBorelInstall

end
