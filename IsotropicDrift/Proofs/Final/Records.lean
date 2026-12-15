/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.UpdateAMeas.Main
import IsotropicDrift.Proofs.UpdateCClose.Final
import IsotropicDrift.Proofs.ClosingFinal.RecordsSealing
import IsotropicDrift.Proofs.RecordsEquivInstall.Records
import IsotropicDrift.Proofs.RecordsLocalFields.Main
import IsotropicDrift.Proofs.ClosingFinal.RecordsMeasurable

/-!
# The statements of Proposition `p.records` (Section 4)

The statements on this part of the construction, from `update_a` and `update_c`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.records`** (Section 4, proof Section 13). Assume `𝒮(i)` for `i ≤ n` and the construction through `t = n+1`.
(i) `⋃𝒫_t ⊆ 𝒫_t^-` (the mask of the step `t → t + 1`) and each pending region lies within `r_t` of
its owner's raw cluster; (ii) on `𝒢_t(z)`, every raw cluster of a date `h ∈ [max(0, t-9), t-1]`
meeting `z + 58 T □₀` has diameter at most `A_h`; (iii) on `𝒢_t(z)`, stage `t` satisfies (H4)(s),(b)
at `z` and `𝒫_n^- ∩ (z + 32 T □₀) ⊆ ⋃𝒫_t ∪ 𝒩_t`; (iv) `ℋ_t` is admissible with the count `e.ind.count`,
and every admitted group has `R_rep ≤ T` and encloses the raw clusters of its ancestry in
`B̄_{R_rep}(x_γ)`. Part (v) is `records_equivariant`, `records_perm_equivariant`, `records_local` and
`records_measurable`. -/
theorem records_and_sealing (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          -- (i)
          (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
            ∀ e ∈ (run.state (n + 1) ω).pending,
              ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                  PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
          -- (ii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
              ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
          -- (iii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
            SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
              pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
          -- (iv)
          (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels ∧
            ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
              ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius) :=
  records_and_sealing_of_update_ac hd
    (h_update_a := update_a hd)
    (h_update_c := update_c hd)

/-- **`p.records`(v), translations** (Section 4, Section 13). On a run with the induction prefix,
the state is shift covariant, the new labels and pending family translate, and any two
installations in translated realizations have translated values a.e. -/
theorem records_equivariant (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsShiftCovariantState (run.state (n + 1)) ∧
      ∀ (ω : Realization d) (z : Fin d → ℤ),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.shift z) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cz.newLabels n = (output.shift z).labels ∧ cz.pendingNext n = (output.shift z).pending ∧
        ∀ next next' : FieldPair d, c.InstallRel kit n next → cz.InstallRel kit n next' →
          (next'.rho =ᵐ[volume] (next.shift z).rho) ∧
          (next'.h =ᵐ[volume] (next.shift z).h) :=
  records_equivariant_of_update_a hd
    (h_update_a := update_a hd)

/-- **`p.records`(v), signed permutations** (Section 4, Section 13). The installed state transforms as
in (Eqv) of `d.local` (Section 6). For arbitrary installations the field comparison is a.e. -/
theorem records_perm_equivariant (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsPermCovariantState (run.state (n + 1)) ∧
      ∀ (R : PDE.Mat d), Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.perm R) →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
          let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
          cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending ∧
          ∀ next next' : FieldPair d, c.InstallRel kit n next → cR.InstallRel kit n next' →
            (next'.rho =ᵐ[volume] (next.perm R).rho) ∧
            (next'.h =ᵐ[volume] (next.perm R).h) :=
  records_perm_equivariant_of_update_a hd
    (h_update_a := update_a hd)

/-- **`p.records`(v), locality** (Section 4, Section 13): the output of step `n` on a bounded open set
`U` depends on the inputs on `U^{(3T)}`, `T = r_{n+1}`. The run prefix supplies (H2), including
admissibility and the label count, at both realizations and all dates through `n`. -/
theorem records_local (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let c' := RepairCtx.ofRun p (good p kit run) run ω'
        ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
          c.AgreeOn c' (thicken (3 * p.S.r (n + 1)) U) n →
          labelsMeeting U (c.newLabels n) = labelsMeeting U (c'.newLabels n) ∧
          pendingMeeting U (c.pendingNext n) = pendingMeeting U (c'.pendingNext n) ∧
          {q ∈ c.recordsOfDate n | (c.cluster q ∩ U).Nonempty} =
            {q ∈ c'.recordsOfDate n | (c'.cluster q ∩ U).Nonempty} ∧
          ∀ next next' : FieldPair d, c.InstallRel kit n next → c'.InstallRel kit n next' →
            ∀ᵐ x ∂volume.restrict U, next.rho x = next'.rho x ∧ next.h x = next'.h x :=
  records_local_of_update_a hd
    (h_update_a := update_a hd)

/-- **`p.records`(v), Borel clause** (Section 4, Section 13). The local integrals and mark
counts of the installed state are measurable for the σ-algebra of all inputs on `U^{(3T)}`.
The contact and core-hit observables of a closed unit cube contained in `U` are also measurable
(Section 14). The input rules compose with these maps as in Section 5 and Section 6. -/
theorem records_measurable (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        @Measurable (RealSpace d p.Lam) (State d) m (stateSigma U)
            (fun ω => run.state (n + 1) ω.1) ∧
          ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
            Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
            MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z} :=
  records_measurable_of_update_a hd
    (h_update_a := update_a hd)

end IsotropicDrift.Construction
