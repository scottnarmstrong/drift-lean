/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Proofs.Excess.StageScales
public import IsotropicDrift.Proofs.Excess.SeedOwners

/-! # The data of one step used in the proof of Proposition `p.energy` (Section 12)

`StageData` records, at one realization and one stage, what the printed proof takes from the
earlier propositions: each field is an instance of a cited statement. It is internal to the
assembly; the final theorem derives it from the cited statements. -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `r̄ = 3 r^{1 - 1.75 τ}` (Section 12). -/
@[expose] noncomputable def rBar (p : ConstructionParams d) (n : ℕ) : ℝ :=
  3 * p.S.r n ^ (1 - 1.75 * p.K.tau p.α)

/-- `w = r^{1 - 1.74 τ}` (Section 12). -/
@[expose] noncomputable def stripW (p : ConstructionParams d) (n : ℕ) : ℝ :=
  p.S.r n ^ (1 - 1.74 * p.K.tau p.α)

/-- The instances of the cited statements at the realization `ω`, the step `n` and the site `z`.
`Cu` is the constant of `l.unit`, `CI` that of `p.install`. -/
structure StageData (p : ConstructionParams d) (kit : Kit d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Realization d) (run : Run d) (ω : Realization d) (n : ℕ)
    (z : Fin d → ℤ) (Cu CI : ℝ) : Prop where
  realize : InRealizationSpace p.Lam ω
  good_next : good p kit run (n + 1) z ω
  isRun : IsRunUpTo p kit P X run (n + 1)
  ind : ∀ i ≤ n, InductionHypothesis p kit P X run i
  /-- `p.contraction.step`(a). -/
  sigma_next : |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff
  sigma_log : |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n
  /-- `p.records`(iv). -/
  admissible : IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels
  count : LabelCountFive p.S (run.state (n + 1) ω).labels
  /-- `p.records`(ii). -/
  diam : ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
    ∀ S : Set (Vec d), (RepairCtx.ofRun p (good p kit run) run ω).IsRawSites h S →
      ((RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S ∩
        cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
      ∀ y ∈ (RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S,
        ∀ y' ∈ (RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S,
          vecEuclideanNorm (y - y') ≤ (RepairCtx.ofRun p (good p kit run) run ω).aRad h
  /-- `p.records`(iii), (H4)(b) at stage `n + 1`. -/
  residual_next : ResidualBoundAt p ((RepairCtx.ofRun p (good p kit run) run ω).holes (n + 1))
    (n + 1) (run.state (n + 1) ω) ω z
  /-- `e.rep.sizes` and consequence (c) for the candidates. -/
  candidates : ∀ m : ℕ, (m = n ∨ m + 1 = n) → ∃ ρ : ℝ, 0 < ρ ∧
    CandidateFacts (RepairCtx.ofRun p (good p kit run) run ω) m (rBar p n) ρ
  /-- `p.update`(a). -/
  upd_pos : ∀ x, 0 < (run.upd n ω).rho x / (run.state n ω).fields.rho x
  upd_skew : ∀ x, IsSkew ((run.upd n ω).h x)
  upd_near : ∃ A B : ℝ,
    (∀ x, |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤ A) ∧
    (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels →
      OpNormLe ((run.upd n ω).h x -
        ((run.upd n ω).rho x / (run.state n ω).fields.rho x) • (run.state n ω).fields.h x) B) ∧
    A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n
  upd_off : ∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
    |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
        p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
      OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
        (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)
  upd_coeff : ∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
    OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)
  /-- Consequence (f): the supports of the group factors. -/
  cut : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
    tsupport ((RepairCtx.ofRun p (good p kit run) run ω).zeta n γ) ⊆
        closedEBall γ.center (1.49 * γ.radius) ∧
      ∀ (w : InstallWitness d), ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
        (RepairCtx.ofRun p (good p kit run) run ω).gGroup n γ w x = 1 ∧
          (RepairCtx.ofRun p (good p kit run) run ω).haddGroup kit n γ w x = 0
  /-- `l.unit`. -/
  unit : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
    ∀ w : InstallWitness d, (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ w →
      (∀ x ∈ repairBall γ, 0 < w.u x) ∧
        ∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
          |w.u x - 1| ≤ Cu * (RepairCtx.ofRun p (good p kit run) run ω).profile n γ x ∧
            (RepairCtx.ofRun p (good p kit run) run ω).profile n γ x ≤
              Cu * p.S.r n ^ (-(0.19 * p.K.tau p.α))
  /-- `p.sweep` through consequence (f): the sweep primitives are skew. -/
  sweep_skew : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
    ∀ w : InstallWitness d, (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ w →
      ∀ x ∈ eBall γ.center (1.50 * γ.radius),
        IsSkew ((RepairCtx.ofRun p (good p kit run) run ω).pGroup kit n γ w x)
  /-- `e.rep.sizes` and consequence (c) for the admitted groups. -/
  groups : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
    2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ≤ γ.radius ∧
      (∀ co ∈ groupCores γ, 0 ≤ co.radius ∧
        co.radius ≤ p.S.r n ^ (1 - 1.97 * p.K.tau p.α)) ∧
      (groupCores γ).encard ≤ p.capW0 n ∧ γ.ancestry.encard ≤ p.capW0 n ∧
      ∀ γ' ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n, γ ≠ γ' →
        4 * (γ.radius + γ'.radius) < vecEuclideanNorm (γ.center - γ'.center)
  /-- `e.rep.caps`. -/
  caps : 8 ≤ n → (2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α)
  /-- `p.install`(ii), all groups together. -/
  installed_all : 8 ≤ n → ∀ w : GroupBall d → InstallWitness d,
    (∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
      (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ (w γ)) →
    (∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
      ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
        |(RepairCtx.ofRun p (good p kit run) run ω).gGroup n γ (w γ) x - 1| +
            matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).haddGroup kit n γ (w γ) x) ≤
          (2 : ℝ) ^ (CI * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) *
            (RepairCtx.ofRun p (good p kit run) run ω).profile n γ x) ∧
    (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
      |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w x - 1| +
          matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x) ≤
        CI * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
    ∀ x : Vec d,
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
          (cube x (p.S.r (n + 1)) \
            ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
              eBall β.center (4 * (cRad d * β.radius)))
          ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
            |(RepairCtx.ofRun p (good p kit run) run ω).gAll n w y - 1| +
              matOpNorm ((RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w y)) ≤
        ENNReal.ofReal (CI * p.S.r n ^ (-(2.55 * p.K.tau p.α)))

end IsotropicDrift.Construction

end
