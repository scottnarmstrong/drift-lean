/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelInstall.Fields
public import IsotropicDrift.Proofs.RecordsBorelInstall.StateParts
public import IsotropicDrift.Proofs.RecordsBorelInstall.Listing
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
public import IsotropicDrift.Proofs.InductionStep.Scales
import IsotropicDrift.Proofs.RecordsMeasurable.StateSigma

/-!
# `h_meas_state`: the installed state is measurable (Section 13 (v))

For a run through stage `n + 1`, the state `run.state (n + 1)` is a measurable map from
`(RealSpace d Λ, F_{m_{n+1}}(ℝ^d))` into `(State d, stateSigma univ)`, from

* the Borel clause of the installed fields (`Fields.lean`),
* the labels: `ℋ_{n+1} = ℋ_n ∪ 𝒩` with `ℋ_n` a measurable configuration (in this library) and the new
  labels (generation `n + 1`, disjoint from `ℋ_n`) a measurable configuration,
* the pending family `𝒫_{n+1}` a measurable configuration.

The remaining inputs are listed as explicit hypotheses; see the module docstring of `Fields.lean`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open IsotropicDrift.Proofs.UpdateMeasurable

namespace IsotropicDrift.Proofs.RecordsBorelInstall

variable {d : ℕ}

/-- **`h_meas_state`** (Section 13 (v)): the state at stage `n + 1` is measurable for the
whole-space σ-algebra, from the listing and geometry inputs. -/
theorem recInst_measurable_state_succ {κ : KitConstants d} {p : ConstructionParams d}
    {kit : Kit d} (hp : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run (n + 1)) (hd : 0 < d) (hΛ : 1 ≤ p.Lam)
    (hupd : IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n))
    {I : Type} [Countable I] (ℓ : I → RealSpace d p.Lam → GroupBall d)
    (S : RealSpace d p.Lam → Set I)
    (hℓc : ∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).center)
    (hℓr : ∀ i, Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ] fun ω => (ℓ i ω).radius)
    (hS : ∀ i, MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1)) univ] {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => ℓ i ω) (S ω))
    (himg : ∀ ω : RealSpace d p.Lam, (fun i => ℓ i ω) '' S ω = (recInstCtx p kit run ω).admitted n)
    (hfin : ∀ (ω : RealSpace d p.Lam) k,
      (windowIdx S (fun i ω => repairBall (ℓ i ω)) (recInstWindow d k) ω).Finite)
    (hdist : Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] fun q :
      RealSpace d p.Lam × Vec d × Vec d => distN p (run.state n q.1.1).labels q.2.1 q.2.2)
    (hUs : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] fun ω =>
      dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
    (hVs : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, ballsSigma] fun ω =>
      dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩)
    (hpair : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → IsIncreasingPairBalls p n
      (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩))
    (hθ : ∀ i, ∃ Θ : RealSpace d p.Lam × Vec d → ℝ,
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] Θ ∧ ∀ ω, i ∈ S ω →
        ∀ᵐ x ∂(volume : Measure (Vec d)), Θ (ω, x) = (recInstCtx p kit run ω).theta n (ℓ i ω) x)
    (hin : ∀ (ω : RealSpace d p.Lam) i, i ∈ S ω → ∀ w : InstallWitness d,
      (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
      SweepInput (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
        (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩) (ℓ i ω).center
        (1.50 * (ℓ i ω).radius) (.inward (1.8 * (ℓ i ω).radius))
        (activeUnion (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨6, by decide⟩)
          (dilatedBalls p n ((recInstCtx p kit run ω).nextLabels n) ⟨7, by decide⟩)
          (ℓ i ω).center (1.50 * (ℓ i ω).radius) (.inward (1.8 * (ℓ i ω).radius))
          ((recInstCtx p kit run ω).current n (ℓ i ω) w))
        ((recInstCtx p kit run ω).current n (ℓ i ω) w))
    (hU : ∀ i, ∃ U : RealSpace d p.Lam × Vec d → ℝ,
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] U ∧
      ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x)
    (hDU : ∀ i, ∃ DU : RealSpace d p.Lam × Vec d → Vec d,
      Measurable[(realSigmaOn p.Lam (p.S.m (n + 1)) univ).prod inferInstance] DU ∧
      ∀ ω, i ∈ S ω → ∀ w : InstallWitness d, (recInstCtx p kit run ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), DU (ω, x) = w.du x)
    (hsc : StepScales p) (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    (hnewlab : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (Label d)]
      fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).newLabels n)
    (hpend : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (PendingEntry d)]
      fun ω : RealSpace d p.Lam => (recInstCtx p kit run ω).pendingNext n) :
    Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, stateSigma univ]
      fun ω : RealSpace d p.Lam => run.state (n + 1) ω.1 := by
  let _ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
  have hstep : ∀ ω : RealSpace d p.Lam, stepRel p kit (good p kit run) run n ω.1 := fun ω =>
    hrun.step n (Nat.lt_succ_self n) ω.1 ω.2
  have hl0 := measurable_labels_configSigma (Lam := p.Lam) (R := 12 * p.S.r n)
    (m := p.S.m n) (M := p.S.m (n + 1)) (st := run.state n) (hI n le_rfl).h1_state.1
    (hsc.m_mono n (n + 1) (Nat.le_succ n))
    (fun ω β hβ => (((hI n le_rfl).h2 ω.1 ω.2).1.1.1 β hβ).1)
  have hlab : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (Label d)]
      fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).labels := by
    have heq : (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).labels) =
        fun ω => (run.state n ω.1).labels ∪ (recInstCtx p kit run ω).newLabels n :=
      funext fun ω => (hstep ω).2.1
    rw [heq]
    refine measurable_config_union_of_disjoint hl0 hnewlab fun ω => ?_
    refine Set.disjoint_left.2 fun β hβ hβ' => ?_
    obtain ⟨γ, -, α, -, rfl⟩ := hβ'
    have := (((hI n le_rfl).h2 ω.1 ω.2).1.1.1 _ hβ).2.2
    change n + 1 ≤ n at this
    omega
  have hpe : Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ, configSigma (PendingEntry d)]
      fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).pending := by
    have heq : (fun ω : RealSpace d p.Lam => (run.state (n + 1) ω.1).pending) =
        fun ω => (recInstCtx p kit run ω).pendingNext n :=
      funext fun ω => (hstep ω).2.2.1
    rw [heq]
    exact hpend
  exact measurable_state_univ_of_parts
    (fun E _ _ o => recInst_measurable_integral_installed hp hkit hrun hd hΛ hupd ℓ S hℓc hℓr hS
      hinj himg hfin hdist hUs hVs hpair hθ hin hU hDU E o) hlab hpe

end IsotropicDrift.Proofs.RecordsBorelInstall

end
