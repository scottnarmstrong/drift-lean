/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments9.Domination
public import IsotropicDrift.Proofs.Moments9.CubeGlue
import IsotropicDrift.Proofs.Moments9.Comparisons
import IsotropicDrift.Proofs.Moments3.RunRatio
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Probability.GoodEvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The realized record for the run, from e.mom.sparse and e.mom.leaf (Section 14)

`mom9_hit_record_of_run`, `mom9_hit_chain_of_run`: `mom9_hit_record` and `mom9_hit_chain` with the
two comparison inputs discharged on the cubes of the tree:

* e.mom.leaf from the library `mom_leaf_estimate`;
* e.mom.sparse from the statement of `mom_sparse_estimate`, written out as the
  hypothesis `h_sparse`.
Both are applied to the cube `Q_top` of Step 2 (`Comparisons`).

The remaining inputs are the statements of Step 2 and the properties E, F, G of the norms (and, in
`mom9_hit_chain_of_run`, the `Γ₁` bounds of the drift summands).
-/

public section

open MeasureTheory Filter Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7
open scoped ENNReal Topology

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- **The realized record on `E_b`** with e.mom.sparse and e.mom.leaf discharged. -/
theorem mom9_hit_record_of_run (hd : 3 ≤ d)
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
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard)
    (h_sparse :
      ∃ CS : ℝ, 1 ≤ CS ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        -- (H2) at `t = n + 1`
        (∀ ω, InRealizationSpace p.Lam ω →
          IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels) →
        -- (H3) at `t = n + 1`, the regularity clauses
        (∀ ω, InRealizationSpace p.Lam ω →
          IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
            (run.state (n + 1) ω).fields.drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
            (fun x => (run.state (n + 1) ω).fields.h x i j)
            ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
          ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
            -(run.state (n + 1) ω).fields.h x) →
        ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
          (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
          let R := momTopSide (p.S.r (m - 4)) (momU p m co.radius)
          let xQ := momTopCenter (p.S.r (m - 4)) co.center
          ∀ h : ℕ, h + 4 ≤ m → ∀ (xU : Vec d) (LU : ℝ), 10 ^ 4 * Real.sqrt d ≤ LU →
            LU ≤ p.S.bigL h → cube xU (4 * (LU * p.S.r h)) ⊆ cube xQ (4 * R) →
            ∀ M : Finset (Fin d → ℤ), (M.card : ℝ) ≤ LU / (100 * Real.sqrt d) →
            (∀ q, q ∈ M ↔ momMarked p kit run h q ω ∧
              (momCell (p.S.r h) q ∩ cube xU (4 * (LU * p.S.r h))).Nonempty) →
            ∀ HU : Set (Vec d),
              (∀ x ∈ cubeUnion (fun q : Fin d → ℤ => p.S.r h • latticePoint q)
                  (3 * p.S.r h / 4) M,
                compFill (fun q : Fin d → ℤ => p.S.r h • latticePoint q) (3 * p.S.r h / 4) M x ⊆
                  HU) →
            ∀ x ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ momOmega (run.state n ω).labels h,
            ∀ y ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ momOmega (run.state n ω).labels h,
              |Real.log ((run.state (m + 1) ω).fields.rho x) -
                  Real.log ((run.state (m + 1) ω).fields.rho y)| ≤
                CS * (1 + (M.card : ℝ)) +
                  CS * (Real.sqrt (p.S.bigL h) * (p.S.r h ^ p.K.delta1 p.α) ^ 3 *
                    (LU * p.S.r h) *
                    (avgLpNorm (2 * d : ℕ) (cube xU (4 * (LU * p.S.r h)))
                      (fun w => vecEuclideanNorm
                        (ω.b (p.S.m (m + 1)) w - ω.b (p.S.m h) w))).toReal)) :
    ∃ CS CT : ℝ, 1 ≤ CS ∧ 1 ≤ CT ∧ ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity clauses
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      ∀ k : ℕ, 4 ≤ k → k + 4 ≤ n → ∀ z : Fin d → ℤ,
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
  obtain ⟨CSg, hCSg, h_sparse⟩ := h_sparse
  obtain ⟨CL, h_leaf⟩ := mom_leaf_estimate hd h_install
  obtain ⟨CT, hCT, hrec⟩ := mom9_hit_record hd h_install h_update h_unit
  set CS : ℝ := max CSg CL with hCSdef
  have hCS : 1 ≤ CS := hCSg.trans (le_max_left _ _)
  refine ⟨CS, CT, hCS, hCT, fun κ => ?_⟩
  have h1 := hrec CS hCS κ
  have h2 := h_sparse κ
  have h3 := h_leaf κ
  unfold ForConstructionsK at *
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_)
    (eventuallyDim_and h1 (eventuallyDim_and h2 h3))
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨N, hN⟩ := mom9_scale_frame K hα
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  have e3 := h3 α hα hαd
  unfold EventuallyScales at e1 e2 e3 ⊢
  filter_upwards [e1, e2, e3, eventually_ge_atTop N] with mb a1 a2 a3 hmb
  filter_upwards [a1, a2, a3] with η b1 b2 b3
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hH3
    k hk4 hkn z hEn hF hG ω hω hE
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  refine b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    (fun ω hω => ⟨(hH3 ω hω).2.1, (hH3 ω hω).2.2.2⟩) (fun ω hω => (hH3 ω hω).2.2.1) k hk4 hkn z
    ?_ ?_ hEn hF hG ω hω hE
  · -- e.mom.sparse
    intro hL ω hω _ top htop hcube _
    obtain ⟨γ, hγ, ξ, hξ, co, hco, hit, hc, hside⟩ := hcube
    have hest := b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH
      hH2 hH3 (k + 4) (by omega) hkn ω hω _ rfl γ hγ ξ hξ co hco z hit
    -- the sets `Ω_h` of the labels at the dates `n` and `b` agree
    have hΩ : ∀ h ≤ k, momOmega (run.state n ω).labels h =
        momOmega (run.state (k + 5) ω).labels h := by
      intro h hh
      have h1 := mom_labels_upTo hrun hω (n := n) (by omega) (k := h) (by omega)
      have h2 := mom_labels_upTo hrun hω (n := k + 5) (by omega) (k := h) (by omega)
      unfold momOmega
      rw [← h1, ← h2]
    have hHb : IsAdmissibleHierarchy p.S (k + 5) (run.state (k + 5) ω).labels := by
      rcases Nat.lt_or_ge (k + 4) n with h | h
      · exact ((hIH (k + 5) (by omega)).h2 ω hω).1
      · obtain rfl : n = k + 4 := by omega
        exact (hH2 ω hω).1
    have hpos : ∀ x, 0 < (run.state (k + 5) ω).fields.rho x := by
      rcases Nat.lt_or_ge (k + 4) n with h | h
      · exact ((hIH (k + 5) (by omega)).h3 ω hω).2.2.1
      · obtain rfl : n = k + 4 := by omega
        exact (hH3 ω hω).2.2.1
    exact mom9_sparse_of_estimate (by omega : 0 < d) p kit run hL ω htop hc hside
      (le_max_left CSg CL) (fun h => momOmega (run.state n ω).labels h)
      hΩ (mom9_env_continuous p kit run _ ω (k + 5)
        (hrun.state_representative (k + 5) (by omega) ω).1 hpos)
      (fun h _ => momOmega_isOpen hα hHb h) (fun h hh => hest h (Nat.add_le_add_right hh 4))
  · -- e.mom.leaf
    intro hL ω hω _ top _ hcube _
    obtain ⟨γ, hγ, ξ, hξ, co, hco, hit, hc, hside⟩ := hcube
    have hest := b3 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH
      hH2 hH3 (k + 4) (by omega) hkn ω hω _ rfl γ hγ ξ hξ co hco z hit
    have hpos : ∀ x, 0 < (run.state (k + 5) ω).fields.rho x := by
      rcases Nat.lt_or_ge (k + 4) n with h | h
      · exact ((hIH (k + 5) (by omega)).h3 ω hω).2.2.1
      · obtain rfl : n = k + 4 := by omega
        exact (hH3 ω hω).2.2.1
    exact mom9_leaf_of_estimate p kit run hL ω hc hside (le_max_right CSg CL)
      (mom9_env_continuous p kit run _ ω (k + 5)
        (hrun.state_representative (k + 5) (by omega) ω).1 hpos) hest

/-- **e.mom.chain** for the run with e.mom.sparse and e.mom.leaf discharged. -/
theorem mom9_hit_chain_of_run (hd : 3 ≤ d)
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
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard)
    (h_sparse :
      ∃ CS : ℝ, 1 ≤ CS ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        -- (H2) at `t = n + 1`
        (∀ ω, InRealizationSpace p.Lam ω →
          IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels) →
        -- (H3) at `t = n + 1`, the regularity clauses
        (∀ ω, InRealizationSpace p.Lam ω →
          IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
            (run.state (n + 1) ω).fields.drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
            (fun x => (run.state (n + 1) ω).fields.h x i j)
            ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
          ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
            -(run.state (n + 1) ω).fields.h x) →
        ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
          (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
          let R := momTopSide (p.S.r (m - 4)) (momU p m co.radius)
          let xQ := momTopCenter (p.S.r (m - 4)) co.center
          ∀ h : ℕ, h + 4 ≤ m → ∀ (xU : Vec d) (LU : ℝ), 10 ^ 4 * Real.sqrt d ≤ LU →
            LU ≤ p.S.bigL h → cube xU (4 * (LU * p.S.r h)) ⊆ cube xQ (4 * R) →
            ∀ M : Finset (Fin d → ℤ), (M.card : ℝ) ≤ LU / (100 * Real.sqrt d) →
            (∀ q, q ∈ M ↔ momMarked p kit run h q ω ∧
              (momCell (p.S.r h) q ∩ cube xU (4 * (LU * p.S.r h))).Nonempty) →
            ∀ HU : Set (Vec d),
              (∀ x ∈ cubeUnion (fun q : Fin d → ℤ => p.S.r h • latticePoint q)
                  (3 * p.S.r h / 4) M,
                compFill (fun q : Fin d → ℤ => p.S.r h • latticePoint q) (3 * p.S.r h / 4) M x ⊆
                  HU) →
            ∀ x ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ momOmega (run.state n ω).labels h,
            ∀ y ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ momOmega (run.state n ω).labels h,
              |Real.log ((run.state (m + 1) ω).fields.rho x) -
                  Real.log ((run.state (m + 1) ω).fields.rho y)| ≤
                CS * (1 + (M.card : ℝ)) +
                  CS * (Real.sqrt (p.S.bigL h) * (p.S.r h ^ p.K.delta1 p.α) ^ 3 *
                    (LU * p.S.r h) *
                    (avgLpNorm (2 * d : ℕ) (cube xU (4 * (LU * p.S.r h)))
                      (fun w => vecEuclideanNorm
                        (ω.b (p.S.m (m + 1)) w - ω.b (p.S.m h) w))).toReal)) :
    ∃ CS CT : ℝ, 1 ≤ CS ∧ 1 ≤ CT ∧ ∀ Cσ : ℝ, 0 < Cσ →
    ForConstructionsK fun p kit Ω _ P X =>
      ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity clauses
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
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
  obtain ⟨CS, CT, hCS, hCT, hrec⟩ := mom9_hit_record_of_run hd h_install h_update h_unit h_sparse
  refine ⟨CS, CT, hCS, hCT, fun Cσ hCσ κ => ?_⟩
  have h1 := hrec κ
  have h2 := mom7_hit_chain (CT := CT) hd hCS hCσ κ
  unfold ForConstructionsK at *
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (eventuallyDim_and h1 h2)
  obtain ⟨h1, h2⟩ := h
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  unfold EventuallyScales at e1 e2 ⊢
  filter_upwards [e1, e2] with mb a1 a2
  filter_upwards [a1, a2] with η b1 b2
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hH3 k
    hk4 hkn z hΓ hEn hF hG
  exact b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run k hk4
    (hrun.restrict (by omega)) (fun i hi => hIH i (by omega)) z hΓ
    (b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hH3 k
      hk4 hkn z hEn hF hG)

end IsotropicDrift.Proofs.Moments9

end
