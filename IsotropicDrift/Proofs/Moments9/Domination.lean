/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Geometry
public import IsotropicDrift.Proofs.Moments9.Choice
public import IsotropicDrift.Proofs.Moments9.Cost
public import IsotropicDrift.Proofs.Moments9.Env
public import IsotropicDrift.Proofs.Moments9.RootStep
import IsotropicDrift.Proofs.Moments9.Charging
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Probability.GoodEvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The realized record on `E_b` and e.mom.chain (Section 14)

`mom9_hit_record`: for `b = k + 5`, `I = k + 1`, on `E_b` the tree of Step 5, with the points chosen
by the volume argument and rooted at the data of Step 2, gives a comparison record with the visit
count e.mom.count, the charging of the paper and the cost e.mom.cost: this is the hypothesis on the
realized record of `mom7_hit_chain` (and the premises of the domination clause of `mom7_chain`).

`mom9_hit_chain`: the conclusion of `mom7_hit_chain` (e.mom.chain, Section 14) with that hypothesis
discharged.

Hypotheses written out:
* Step 2: the statements `p.install`(i), `p.update`(a) (closeness), `l.unit`(i);
* e.mom.sparse and e.mom.leaf (Section 14) on the cubes of the tree, for the cube `Q_top` of
  Step 2 (`Mom9StepCube`), with `e_b = 0` on `5Q_top`; both are derived in `FromRun`;
* E, F, G: the overlap bound (Section 14), the triangle inequality (Section 14) and the monotonicity of
  `μ_i` (Section 14) for the norms `mom9G`, `mom9Dbeta`;
* in `mom9_hit_chain`, the `Γ₁` bounds of the drift summands (e.mom.sizes).

`C_T = C_T(d)` is the constant of the transfer estimate.
-/

public section

open MeasureTheory Filter Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7
open scoped ENNReal Topology

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- **The realized record on `E_b`** (Section 14). -/
theorem mom9_hit_record (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0)
    (h_update : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ᵐ x ∂(volume : Measure (Vec d)),
          x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
              p.K.cEff * 2 ^ (-((n : ℝ) + 4)))
    (h_unit : ∃ cS : ℝ, ForConstructionsK fun p kit _ _ P X =>
      cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
          c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
          ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
              closedEBall co.center (3.5 * co.radius),
            ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) :
    ∃ CT : ℝ, 1 ≤ CT ∧ ∀ CS : ℝ, 1 ≤ CS →
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity and positivity clauses used here
      (∀ ω, InRealizationSpace p.Lam ω →
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      (∀ ω, InRealizationSpace p.Lam ω → ∀ x, 0 < (run.state (n + 1) ω).fields.rho x) →
      ∀ k : ℕ, 4 ≤ k → k + 4 ≤ n → ∀ z : Fin d → ℤ,
      -- e.mom.sparse (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω → ω ∈ coreHitEvent p kit run (k + 5) z →
        ∀ top ∈ mom7Top p k z, Mom9StepCube p kit run ω k z top →
        (∀ᵐ x ∂(volume.restrict (cube (p.S.r k • latticePoint top.1)
            (5 * ((2 * (top.2 : ℝ) + 1) * p.S.r k)))),
          (run.state (k + 5) ω).residual ω (p.S.m (k + 5)) x = 0) →
        let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
        let Q : LCube d := ⟨k + 1, top.1, 2 * top.2 + 1⟩
        ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ U : LCube d,
          (i < k + 1 → ∃ j, U = E.fr.cellCube i j) → (i = k + 1 → U = Q) →
          E.fr.scaled 4 U ⊆ E.fr.scaled 4 Q → ¬E.Dense U →
          ∀ x ∈ E.goodSet U, ∀ y ∈ E.goodSet U,
            |E.f x - E.f y| ≤ CS * (1 + (E.m U : ℝ)) +
              CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ p.K.delta1 p.α) ^ 3 *
                E.fr.side U * mom9Dbeta p.S E.fr ω (k + 5) U) →
      -- e.mom.leaf (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω → ω ∈ coreHitEvent p kit run (k + 5) z →
        ∀ top ∈ mom7Top p k z, Mom9StepCube p kit run ω k z top →
        (∀ᵐ x ∂(volume.restrict (cube (p.S.r k • latticePoint top.1)
            (5 * ((2 * (top.2 : ℝ) + 1) * p.S.r k)))),
          (run.state (k + 5) ω).residual ω (p.S.m (k + 5)) x = 0) →
        let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
        let Q : LCube d := ⟨k + 1, top.1, 2 * top.2 + 1⟩
        ∀ u : Fin d → ℤ, E.fr.scaled 4 (E.fr.cellCube 0 u) ⊆ E.fr.scaled 4 Q →
          ∀ x ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
          ∀ y ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
            |E.f x - E.f y| ≤ CS * (1 + E.fr.r 0 * mom9Beta0 p.S E.fr ω (E.fr.cellCube 0 u) +
              ∑ j ∈ Finset.range (k + 5),
                E.fr.r 0 * mom9G p.S E.fr ω j (E.fr.cellCube 0 u))) →
      -- E: the overlap bound (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ i < k + 1, ∀ U : LCube d, U.lev = i + 1 → 20 ≤ U.n → ∀ j ∈ Finset.Ico i (k + 5),
          (∑ u ∈ cellsIn (5 / 2) U,
              mom9G p.S (mom9Frame p.S hL) ω j ((mom9Frame p.S hL).cellCube i u) ^
                (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
            2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * mom9G p.S (mom9Frame p.S hL) ω j U) →
      -- F: the triangle inequality (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ U : LCube d, 1 ≤ U.lev → U.lev ≤ k + 1 → 20 ≤ U.n →
        mom9Dbeta p.S (mom9Frame p.S hL) ω (k + 5) U ≤
          ∑ j ∈ Finset.Ico (U.lev - 1) (k + 5), mom9G p.S (mom9Frame p.S hL) ω j U) →
      -- G: `μ_i` is nondecreasing (Section 14)
      Monotone (mom7Mu p.S CS) →
      -- the realized record on `E_b`
      ∀ ω, InRealizationSpace p.Lam (X ω) → X ω ∈ coreHitEvent p kit run (k + 5) z →
        ∃ M : ℝ, 0 < M ∧
          Moments1.sup_osc (closure (cube (latticePoint z) 1))
            (fun x => (run.state (k + 5) (X ω)).fields.rho x) = ENNReal.ofReal M ∧
          ∃ (rec : Mom7Rec p k z) (dense : ℕ → (Fin d → ℤ) → Prop)
            (start : ℕ → (Fin d → ℤ) → Fin 2 → Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2)),
            (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ a, mom7Leg rec i U a ≠ none →
              ¬ dense i U → ∀ i' V e, start i U a = Sum.inr (i', V, e) →
                i < i' ∧ i' ≤ k ∧ V ∈ mom7Cubes rec i' ∧ dense i' V) ∧
            (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ U' ∈ mom7Cubes rec i, ∀ a a',
              mom7Leg rec i U a ≠ none → mom7Leg rec i U' a' ≠ none → ¬ dense i U →
                ¬ dense i U' → start i U a = start i U' a' → U = U' ∧ a = a') ∧
            (∀ i, 1 ≤ i → i ≤ k → ∀ V ∈ mom7Cubes rec i, dense i V →
              (mom7L p.S (i - 1) : ℝ) / (100 * Real.sqrt d) <
                mom7CubeMarks rec (fun h q => momMarked p kit run h q (X ω)) i V) ∧
            (mom7LegTotal rec : ℝ) ≤
              2 * ((k + 1 : ℕ) : ℝ) + mom7C1 d * mom7B p kit run X rec ω ∧
            Real.log (M / (2 * (2 * p.K.cShell) ^ contactCores p kit run (k + 5) z (X ω))) ≤
              CS * mom7Count rec + 5 ^ d * CS * mom7B p kit run X rec ω +
                mom7F p CS CT X rec ω := by
  obtain ⟨CT, hCT, hcost⟩ := mom9_cost (d := d) (by omega)
  refine ⟨CT, hCT, fun CS hCS => ?_⟩
  intro κ
  have h1 := mom9_step_two hd h_install h_update h_unit κ
  unfold ForConstructionsK at *
  refine eventuallyDim_mono (fun K E h1 α hα hαd => ?_) h1
  obtain ⟨N1, hN1⟩ := mom9_scale_frame K hα
  obtain ⟨N2, hN2⟩ := mom9_env_volume (K := K) hd hα
  have e1 := h1 α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop (max N1 N2)] with mb a1 hmb
  filter_upwards [a1] with η b1
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 h3
    hpos k hk4 hkn z hsp hleaf hEn hF hG ω hω hE
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  set X : Ω → Realization d := realize a bs with hX
  have hN : max N1 N2 ≤ S.mBase := hS ▸ hmb
  have hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ) :=
    hN1 p.S ((le_max_left _ _).trans hN)
  have hstep := b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    h3 hpos k hk4 hkn z (X ω) hω hE
  obtain ⟨hH, hcont, hposb, top, htop, xA, pobs, M, hcube, hres, hxA, hpobs, hM0, hsup, hlogM,
    hlogA⟩ := hstep
  set R : Root d := mom9Root k top xA pobs with hRdef
  have hR : RootOK (mom9Env p kit run (mom9Frame p.S hL) (X ω) (k + 5)) R :=
    mom9_rootOK (by omega) hL kit run (X ω) (k + 5) k htop hxA hpobs
  have hΩ := mom9_env_antitone p kit run (mom9Frame p.S hL) (X ω) (k + 5)
  have hvol : ∀ h < R.I, Mom9Volume (mom9Env p kit run (mom9Frame p.S hL) (X ω) (k + 5)) h :=
    fun h _ => hN2 p rfl rfl ((le_max_right _ _).trans hN) kit run (mom9Frame p.S hL) rfl (X ω)
      (k + 5) hH h
  have hA := mom9_admissible hR hvol hΩ
  have hk : R.I = k + 1 := rfl
  have hM : R.top.n = 2 * top.2 + 1 := rfl
  have hT : (R.top.c, top.2) ∈ mom7Top p k z := htop
  have hcont' := mom9_env_continuous p kit run (mom9Frame p.S hL) (X ω) (k + 5) hcont hposb
  have hHpos : 0 < 2 * (2 * p.K.cShell) ^ contactCores p kit run (k + 5) z (X ω) := by
    have h := p.K.two_le_cShell
    have h' : 0 < 2 * p.K.cShell := by linarith only [h]
    exact mul_pos two_pos (pow_pos h' _)
  have hc := hcost p kit run hL (X ω) k _ R hR hA hk top.2 (mom7Top p k z) hM hT CS M
    (2 * (2 * p.K.cShell) ^ contactCores p kit run (k + 5) z (X ω)) hcont' hCS
    (hsp hL (X ω) hω hE top htop hcube hres) (hleaf hL (X ω) hω hE top htop hcube hres)
    (hEn hL (X ω) hω) (hF hL (X ω) hω) hG hM0 hHpos hlogM hlogA
  have hch := mom9_charging hR hA hk hM hT
  exact ⟨M, hM0, hsup, mom9Record hR hA hk hM hT,
    fun i j => (mom9Env p kit run (mom9Frame p.S hL) (X ω) (k + 5)).Dense
      (mom9Cube (mom9Env p kit run (mom9Frame p.S hL) (X ω) (k + 5)) R i j),
    mom9Start (mom9Env p kit run (mom9Frame p.S hL) (X ω) (k + 5)) _ R,
    hch.1, hch.2, mom9_record_dense hR hA hk hM hT, mom9_record_visits hR hA hΩ hk hM hT, hc⟩

/-- **e.mom.chain** (Section 14) for the run: the conclusion of `mom7_hit_chain` with the
realized record of Steps 5–6 constructed. -/
theorem mom9_hit_chain (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0)
    (h_update : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ᵐ x ∂(volume : Measure (Vec d)),
          x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
              p.K.cEff * 2 ^ (-((n : ℝ) + 4)))
    (h_unit : ∃ cS : ℝ, ForConstructionsK fun p kit _ _ P X =>
      cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
          c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
          ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
              closedEBall co.center (3.5 * co.radius),
            ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) :
    ∃ CT : ℝ, 1 ≤ CT ∧ ∀ CS Cσ : ℝ, 1 ≤ CS → 0 < Cσ →
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity and positivity clauses used here
      (∀ ω, InRealizationSpace p.Lam ω →
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      (∀ ω, InRealizationSpace p.Lam ω → ∀ x, 0 < (run.state (n + 1) ω).fields.rho x) →
      ∀ k : ℕ, 4 ≤ k → k + 4 ≤ n → ∀ z : Fin d → ℤ,
      -- the Γ₁ bounds of the drift summands
      (∀ rec : Mom7Rec p k z,
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftCell p.S CS CT i U (X ω)))
            (mom7Sigma p.S Cσ p.η i)) ∧
        (∀ u ∈ mom7Cubes rec 0,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftBase p.S CS u (X ω)))
            (mom7Sigma p.S Cσ p.η 0)) ∧
        (∀ j ∈ Finset.Icc k (k + 4),
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftRoot p.S CS CT rec j (X ω)))
            (mom7Sigma p.S Cσ p.η (k + 1)))) →
      -- e.mom.sparse (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω → ω ∈ coreHitEvent p kit run (k + 5) z →
        ∀ top ∈ mom7Top p k z, Mom9StepCube p kit run ω k z top →
        (∀ᵐ x ∂(volume.restrict (cube (p.S.r k • latticePoint top.1)
            (5 * ((2 * (top.2 : ℝ) + 1) * p.S.r k)))),
          (run.state (k + 5) ω).residual ω (p.S.m (k + 5)) x = 0) →
        let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
        let Q : LCube d := ⟨k + 1, top.1, 2 * top.2 + 1⟩
        ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ U : LCube d,
          (i < k + 1 → ∃ j, U = E.fr.cellCube i j) → (i = k + 1 → U = Q) →
          E.fr.scaled 4 U ⊆ E.fr.scaled 4 Q → ¬E.Dense U →
          ∀ x ∈ E.goodSet U, ∀ y ∈ E.goodSet U,
            |E.f x - E.f y| ≤ CS * (1 + (E.m U : ℝ)) +
              CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ p.K.delta1 p.α) ^ 3 *
                E.fr.side U * mom9Dbeta p.S E.fr ω (k + 5) U) →
      -- e.mom.leaf (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω → ω ∈ coreHitEvent p kit run (k + 5) z →
        ∀ top ∈ mom7Top p k z, Mom9StepCube p kit run ω k z top →
        (∀ᵐ x ∂(volume.restrict (cube (p.S.r k • latticePoint top.1)
            (5 * ((2 * (top.2 : ℝ) + 1) * p.S.r k)))),
          (run.state (k + 5) ω).residual ω (p.S.m (k + 5)) x = 0) →
        let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
        let Q : LCube d := ⟨k + 1, top.1, 2 * top.2 + 1⟩
        ∀ u : Fin d → ℤ, E.fr.scaled 4 (E.fr.cellCube 0 u) ⊆ E.fr.scaled 4 Q →
          ∀ x ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
          ∀ y ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
            |E.f x - E.f y| ≤ CS * (1 + E.fr.r 0 * mom9Beta0 p.S E.fr ω (E.fr.cellCube 0 u) +
              ∑ j ∈ Finset.range (k + 5),
                E.fr.r 0 * mom9G p.S E.fr ω j (E.fr.cellCube 0 u))) →
      -- E: the overlap bound (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ i < k + 1, ∀ U : LCube d, U.lev = i + 1 → 20 ≤ U.n → ∀ j ∈ Finset.Ico i (k + 5),
          (∑ u ∈ cellsIn (5 / 2) U,
              mom9G p.S (mom9Frame p.S hL) ω j ((mom9Frame p.S hL).cellCube i u) ^
                (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
            2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * mom9G p.S (mom9Frame p.S hL) ω j U) →
      -- F: the triangle inequality (Section 14)
      (∀ (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d),
        InRealizationSpace p.Lam ω →
        ∀ U : LCube d, 1 ≤ U.lev → U.lev ≤ k + 1 → 20 ≤ U.n →
        mom9Dbeta p.S (mom9Frame p.S hL) ω (k + 5) U ≤
          ∑ j ∈ Finset.Ico (U.lev - 1) (k + 5), mom9G p.S (mom9Frame p.S hL) ω j U) →
      -- G: `μ_i` is nondecreasing (Section 14)
      Monotone (mom7Mu p.S CS) →
      ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
        (∀ ω, (X ⁻¹' coreHitEvent p kit run (k + 5) z).indicator
            (fun ω => Moments1.sup_osc (closure (cube (latticePoint z) 1))
              (fun x => (run.state (k + 5) (X ω)).fields.rho x) ^
                (p.K.upsilon p.α : ℝ)) ω ≤
          (2 : ℝ≥0∞) ^ (p.K.upsilon p.α : ℝ) * ENNReal.ofReal ((2 * p.K.cShell) ^
            ((p.K.upsilon p.α : ℝ) *
              (contactCores p kit run (k + 5) z (X ω) : ℝ))) * Y ω) ∧
        (∫⁻ ω, Y ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (p.S.r (k + 5 - 9) ^
            ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) := by
  obtain ⟨CT, hCT, hrec⟩ := mom9_hit_record hd h_install h_update h_unit
  refine ⟨CT, hCT, fun CS Cσ hCS hCσ => ?_⟩
  intro κ
  have h1 := hrec CS hCS κ
  have h2 := mom7_hit_chain (CT := CT) hd hCS hCσ κ
  unfold ForConstructionsK at *
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (eventuallyDim_and h1 h2)
  obtain ⟨h1, h2⟩ := h
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  unfold EventuallyScales at e1 e2 ⊢
  filter_upwards [e1, e2] with mb a1 a2
  filter_upwards [a1, a2] with η b1 b2
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 h3
    hpos k hk4 hkn z hΓ hsp hleaf hEn hF hG
  exact b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run k hk4
    (hrun.restrict (by omega)) (fun i hi => hIH i (by omega)) z hΓ
    (b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 h3 hpos k
      hk4 hkn z hsp hleaf hEn hF hG)

end IsotropicDrift.Proofs.Moments9

end
