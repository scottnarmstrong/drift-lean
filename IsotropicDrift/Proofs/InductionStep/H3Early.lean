/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InductionStep.Prefix
import IsotropicDrift.Proofs.UpdateSteps.Sobolev
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# (H3), the scalar, the regularity and stages up to `8`, of the induction step (Section 5)

* `|σ_{n+1} - 1| ≤ 2 c_eff` is `p.contraction.step`(a).
* The regularity of `(ρ_{n+1}, h_{n+1})` is the representative property of the state.
* Through stage `8` the installation is the identity, so positivity and skew symmetry are those of
  the update (`p.update`(a)).

Positivity and skew symmetry at every stage are `h3_pos_skew_succ_of_inputs` (`H3Positive`),
which uses the statements `unit_trace_solution` and `installation_sweep_input` from stage `9` on.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H3), the scalar, at stage `n + 1` (Section 5). The input is the statement
`contraction_step_sigma`. -/
theorem h3_sigma_succ_of_inputs
    (h_contraction_step_sigma : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n ∧
        ((∀ i ≤ n, InductionHypothesis p kit P X run i) →
          |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff))

    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff := by
  refine h_contraction_step_sigma.mono ?_
  intro p kit Ω _ P X h run n hrun hI
  exact (h run n (hrun.restrict (Nat.le_succ n)) (hI n le_rfl)
    (hrun.sigma_succ n (Nat.lt_succ_self n))).2 hI

/-- (H3), the regularity, at stage `n + 1` (Section 5): the state is a representative. -/
theorem h3_regular_succ {p : ConstructionParams d} {kit : Kit d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run (n + 1)) (ω : Realization d) :
    IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
        (run.state (n + 1) ω).fields.drho ∧
      ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
        ((run.state (n + 1) ω).fields.dh i j) :=
  (hrun.state_representative (n + 1) le_rfl ω).isW1pLocWithGrad

private theorem admitted_empty' (c : RepairCtx d) {n : ℕ} (hn : n < 8) : c.admitted n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  change 9 ≤ n + 1 ∧ _ at hγ
  omega

/-- Through stage `8` the state equals the update (Section 5): positivity and skew
symmetry of the state at stage `n + 1 ≤ 8`. The input is the statement `update_a`
. -/
theorem h3_pos_skew_early_succ_of_inputs
    (h_update_a : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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

    : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, n < 8 → IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω →
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        (∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) := by
  refine h_update_a.mono ?_
  intro p kit Ω _ P X h run n hn hrun hI ω hω
  have hIn := hI n le_rfl
  obtain ⟨-, -, -, hrep, w, hw, hrho, hh⟩ := hrun.step n (Nat.lt_succ_self n) ω hω
  have hua := (h run n (hrun.restrict (Nat.le_succ n)) hI
    (fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1)).2.2.2 ω hω
  obtain ⟨-, -, hskew, hχ, -, -, -⟩ := hua
  have hupr := hrun.upd_representative n (Nat.lt_succ_self n) ω
  have hadm := admitted_empty' (RepairCtx.ofRun p (good p kit run) run ω) hn
  have hrho' : (run.state (n + 1) ω).fields.rho = (run.upd n ω).rho := by
    refine hrep.1.ae_eq_iff_eq (μ := volume) hupr.1 |>.mp ?_
    filter_upwards [hrho] with x hx
    rw [hx, RepairCtx.gAll, hadm, finprod_mem_empty, one_mul]
    rfl
  have hh' : (run.state (n + 1) ω).fields.h = (run.upd n ω).h := by
    refine hrep.2.1.ae_eq_iff_eq (μ := volume) hupr.2.1 |>.mp ?_
    filter_upwards [hh] with x hx
    rw [hx, RepairCtx.gAll, RepairCtx.hAddAll, hadm, finprod_mem_empty, finsum_mem_empty, one_smul,
      add_zero]
    rfl
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hrho']
    have := hχ x
    exact (div_pos_iff_of_pos_right ((hI n le_rfl).h3 ω hω |>.2.2.1 x)).mp this
  · rw [hh']
    exact hskew x

end IsotropicDrift.Construction

end
