/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.InstallUnique.Conditional
import IsotropicDrift.Proofs.RunExists.Extend
import IsotropicDrift.Proofs.RunExists.InitialReference
import IsotropicDrift.Proofs.RunExists.Recursion
import IsotropicDrift.Proofs.RunExists.StageReference
import IsotropicDrift.Proofs.StageZero.Environment
import IsotropicDrift.Proofs.StageZero.StageZero

/-!
# The construction is well defined: `exists_run` from the statements it uses (Section 6)

`exists_run_of_inputs` is the statement `exists_run` with, as
explicit hypotheses, the statements `update_exists_unique`,
`induction_succ`, `unit_trace_solution`,
`installation_sweep_input` and `repair_cutoffs_sweep`.

The recursion: `ρ₀ = 1`, `h₀ = 0`, `𝔅₀ = (∅, ∅)` and `σ₀` (`existsrun_initialReference`);
`𝒮(0)` (`stage_zero`); at step `n` the update (`update_exists_unique`), the reference scalar
`σ_{n+1}` (`existsrun_stepReference`), the labels, pending family and installation
(`exists_install_of_inputs`); then `𝒮(n+1)` (`induction_succ`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `exists_run` (Section 6, `d.state`(ii)): the construction is well defined, from the
statements `update_exists_unique`, `induction_succ`, `unit_trace_solution`,
`installation_sweep_input` and `repair_cutoffs_sweep`. -/
theorem exists_run_of_inputs (hd : 3 ≤ d)
    (h_update_exists_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
            ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
              UpdateRel p kit n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd' f' →
              upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
              upd'.drho =ᵐ[volume] upd.drho ∧
              (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
              ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν)
    (h_induction_succ :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        InductionHypothesis p kit P X run (n + 1))
    (h_unit_trace_solution :
      ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
      ForConstructionsK (d := d) fun p kit _ _ P X =>
        cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ γ ∈ c.admitted n,
            (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
                IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
            (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
                (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                  ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
            ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
              (∀ x ∈ repairBall γ, 0 < u x) ∧
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
    (h_installation_sweep_input :
      ForConstructionsK (d := d) fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        (∀ γ ∈ c.admitted n,
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ) ∧
          ∀ w, c.IsWitness n γ w →
            let J := c.current n γ w
            let dom := SweepDomain.inward (1.8 * γ.radius)
            SweepInput Us Vs γ.center (1.50 * γ.radius) dom
              (activeUnion Us Vs γ.center (1.50 * γ.radius) dom J) J ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (w.dzeta x) ≤ (0.21 * γ.radius)⁻¹) ∧
            ∀ β ∈ (c.st n).labels,
              ∀ᵐ x ∂volume.restrict (eBall β.center (4 * (cRad d * β.radius))), w.dzeta x = 0) ∧
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ x, (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0)
    (h_repair_cutoffs_sweep :
      ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
        ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
          LabelCountFive p.S (c.st n).labels →
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        IsIncreasingPairBalls p n Us Vs ∧
        ∀ γ ∈ c.admitted n,
          let R := γ.radius
          let support := closedEBall γ.center (1.49 * R)
          (∀ x ∈ eBall γ.center (1.26 * R), c.zeta n γ x = 1) ∧
          tsupport (c.zeta n γ) ⊆ support ∧
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (Dζ x) ≤ 1 / (0.21 * R)) ∧
            ∀ β ∈ (c.st n).labels,
              Dζ =ᵐ[volume.restrict (eBall β.center (4 * (cRad d * β.radius)))] 0) ∧
          (∀ (kit : Kit d) (w : InstallWitness d), ∀ x ∉ support,
            c.gGroup n γ w x = 1 ∧ c.haddGroup kit n γ w x = 0) ∧
          ∀ x ∈ ballsSet Vs ∩ closure (eBall γ.center (1.50 * R)),
            connectedComponentIn (ballsSet Vs) x ⊆ eBall γ.center (1.51 * R)) :
    ForConstructionsK (d := d) fun p kit _ _ P X =>
      ∃ run : Run d, IsRun p kit P X run := by
  have hinst := exists_install_of_inputs hd h_unit_trace_solution h_installation_sweep_input
    h_repair_cutoffs_sweep
  have hall := ForConstructionsK.and
    (ForConstructionsK.and
      (ForConstructionsK.and (ForConstructionsK.and h_update_exists_unique h_induction_succ)
        hinst)
      (stage_zero hd))
    (existsrun_stepReference hd)
  have hscales : ForHierarchyScales d fun _ _ _ => True := by
    unfold ForHierarchyScales EventuallyDim EventuallyScales
    simp
  refine ForConstructionsK.of_env hall _ hscales ?_
  intro κ p kit Ω _ P _ a bs _ _ _ hη hL1 hL2 henv _ hell _ hsym _ _
    ⟨⟨⟨⟨hupd, hsucc⟩, hinst⟩, hzero⟩, hsigma⟩
  have hEll : Ellipticity P 1 (1 + p.K.c0) a :=
    stage_zero_ellipticity_mono (zero_lt_one.trans_le hL1)
      (hL2.trans (add_le_add_right hη.le _)) hell
  have hsolve (run : Run d) (n : ℕ) (hrun : IsRunUpTo p kit P (realize a bs) run n)
      (hI : InductionHypothesis p kit P (realize a bs) run n) (ω : Realization d)
      (hω : InRealizationSpace p.Lam ω) :
      ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
        UpdateRel p kit n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f := by
    obtain ⟨upd, f, h, -⟩ := hupd run n hrun hI ω hω
    exact ⟨upd, f, h⟩
  exact existsrun_of_extend (existsrun_initialReference hd p.K henv hsym hEll (p.S.m 0))
    hzero hsucc (existsrun_extend hsolve hsigma
      fun run n hrun hS hstep ω hω => hinst run n hrun hS hstep ω hω _ rfl)

end IsotropicDrift.Construction

end
