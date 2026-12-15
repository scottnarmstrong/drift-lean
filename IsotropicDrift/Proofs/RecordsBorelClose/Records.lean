/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.Fields
public import IsotropicDrift.Proofs.RecordsMeasurable.Main
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsBorelClose.State
import IsotropicDrift.Proofs.RecordsBorelGroups.Main

/-!
# `records_measurable` from `update_a` and the unit-solution clause (Section 4, Section 13)

The Borel clause of `p.records`(v): `rbc_h_meas_state_of_update_a_and_unit` gives the measurability
of the state, `rbg_records_measurable_of_state` the rest.  The only input beyond the text of
`update_a` is the measurability of the unit solutions `u_γ`, `∇u_γ` (Section 13) along the listing of
the admitted groups.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift IsotropicDrift.Construction
open IsotropicDrift.Proofs.RecordsBorelInstall IsotropicDrift.Proofs.RecordsBorelGroups

namespace IsotropicDrift.Proofs.RecordsBorelClose

variable {d : ℕ}

/-- **`records_measurable` from `update_a` and the unit-solution clause.** -/
theorem records_measurable_of_update_a_and_unit (hd : 3 ≤ d)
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
    (h_unit : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ (I : Type) (_ : Countable I) (ℓ : I → RealSpace d p.Lam → GroupBall d)
        (S : RealSpace d p.Lam → Set I),
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center) →
      (∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius) →
      (∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω}) →
      (∀ ω, InjOn (fun i => ℓ i ω) (S ω)) →
      (∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω =
        (recInstCtx p kit run ω).admitted n) →
      (∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) ∧
      (∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
        Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
        ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
          ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x)) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} :=
  rbg_records_measurable_of_state hd h_update_a
    (rbc_h_meas_state_of_update_a_and_unit hd h_update_a h_unit)

end IsotropicDrift.Proofs.RecordsBorelClose

end
