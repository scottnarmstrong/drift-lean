/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Geometry
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Moments8.Summands
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# e.mom.chain without hypotheses on the drift (Section 14)

`mom7_chain` and `mom7_hit_chain` with their `Γ₁` hypotheses on the drift summands discharged by
`mom8_summands_gamma`: the sizes e.mom.sizes follow from (A1)–(A4) through Lemma `l.drift` and the
tiling of a cube, and the constant `C_σ = C_σ(d, C_S)` does not occur in the conclusions.
-/

public section

open MeasureTheory Filter Set Finset PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Moments8

open IsotropicDrift.Construction IsotropicDrift.Moments7

variable {d : ℕ}

/-- The common step: a statement valid under the `Γ₁` hypotheses of the drift summands, for every
constant `C_σ > 0`, holds without them. -/
private theorem mom8_discharge (hd : 3 ≤ d) {CS CT : ℝ} (hCS : 1 ≤ CS)
    {Ψ : ConstructionParams d → Kit d → ∀ {Ω : Type}, [MeasurableSpace Ω] → Measure Ω →
      (Ω → Realization d) → Run d → ℕ → (Fin d → ℤ) → Prop}
    (h : ∀ Cσ : ℝ, 0 < Cσ → ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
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
      Ψ p kit P X run k z) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ, Ψ p kit P X run k z := by
  obtain ⟨Cσ, hCσ, hsum⟩ := mom8_summands_gamma (d := d) hd hCS
  have hmain := h Cσ hCσ
  intro κ
  specialize hmain κ
  refine eventuallyDim_mono (fun K E hmain α hα hαd => ?_) hmain
  obtain ⟨N, hN⟩ := hsum K α hα CT
  have e1 := hmain α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop N] with m a1 hm
  filter_upwards [a1, self_mem_nhdsWithin] with η b1 (hη : 0 < η)
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2 e3 e4 e5 kit hkit run k hk hrun hIH z
  refine b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2 e3 e4 e5 kit hkit run k hk hrun hIH z
    fun rec => ?_
  obtain ⟨hcell, hbase, hroot⟩ := hN S (hS ▸ hm) η hη Ω P a bs e1' e4
  refine ⟨fun i hi _ U _ => hcell i hi U, fun u _ => hbase u, fun j hj => ?_⟩
  have htop : 2 * rec.1.1.2 + 1 ≤ mom7L S k :=
    ((mom7_mem_topSet (hierarchy_radius_pos S k)).1 rec.1.2).2.2
  exact hroot k _ rec htop j (Finset.mem_Icc.1 hj).1

/-- **e.mom.chain, Steps 7–9** (Section 14), `b = k + 5`, `I = k + 1`, with no
hypothesis on the drift: `mom7_chain` after e.mom.sizes. `C_S ≥ 1` and `C_T` are the constants of
the cost; the base exponent and `η` are chosen after them. -/
theorem mom7_chain_of_tree (hd : 3 ≤ d) {CS CT : ℝ} (hCS : 1 ≤ CS) :
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
      -- Step 7: the weights
      (∑' rec : Mom7Rec p k z, ENNReal.ofReal (mom7Nu rec) ≤
        ENNReal.ofReal ((3 * p.S.r (k + 5)) ^ (d + 1))) ∧
      -- Step 8: the exponential bound
      (∀ rec : Mom7Rec p k z,
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          (2 * mom7A' d (p.K.upsilon p.α) CS * mom7B p kit run X rec ω +
            2 * (p.K.upsilon p.α : ℝ) * mom7F p CS CT X rec ω)) ∂P ≤
          ENNReal.ofReal (Real.exp ((1 + (mom7Count rec : ℝ)) / 100))) ∧
      -- Step 9: measurability and the second moment
      AEMeasurable (mom7Yb p kit run CS CT k z X) P ∧
      (∫⁻ ω, mom7Yb p kit run CS CT k z X ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (p.S.r (k - 4) ^
          ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) ∧
      -- Step 9: the realized record dominates
      (∀ (ω : Ω) (M H : ℝ), 0 < M → 0 < H → ∀ (rec : Mom7Rec p k z)
        (dense : ℕ → (Fin d → ℤ) → Prop)
        (start : ℕ → (Fin d → ℤ) → Fin 2 → Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2)),
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ a, mom7Leg rec i U a ≠ none →
          ¬ dense i U → ∀ i' V e, start i U a = Sum.inr (i', V, e) →
            i < i' ∧ i' ≤ k ∧ V ∈ mom7Cubes rec i' ∧ dense i' V) →
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ U' ∈ mom7Cubes rec i, ∀ a a',
          mom7Leg rec i U a ≠ none → mom7Leg rec i U' a' ≠ none → ¬ dense i U →
            ¬ dense i U' → start i U a = start i U' a' → U = U' ∧ a = a') →
        (∀ i, 1 ≤ i → i ≤ k → ∀ V ∈ mom7Cubes rec i, dense i V →
          (mom7L p.S (i - 1) : ℝ) / (100 * Real.sqrt d) <
            mom7CubeMarks rec (fun h q => momMarked p kit run h q (X ω)) i V) →
        (mom7LegTotal rec : ℝ) ≤
          2 * ((k + 1 : ℕ) : ℝ) + mom7C1 d * mom7B p kit run X rec ω →
        Real.log (M / H) ≤ CS * mom7Count rec + 5 ^ d * CS * mom7B p kit run X rec ω +
          mom7F p CS CT X rec ω →
        ENNReal.ofReal M ^ (p.K.upsilon p.α : ℝ) ≤
          ENNReal.ofReal H ^ (p.K.upsilon p.α : ℝ) * mom7Yb p kit run CS CT k z X ω) :=
  mom8_discharge (CT := CT) hd hCS fun _ hCσ => mom7_chain (CT := CT) hd hCS hCσ

/-- **e.mom.chain** in the form used by the last-hit decomposition of Step 1, with no hypothesis
on the drift: `mom7_hit_chain` after e.mom.sizes. If almost every realization in `E_b` has a
realized record, with the outputs of Steps 5 and 6, then there is a measurable `Y_b` with
`1_{E_b} M_b^Υ ≤ 2^Υ H₀^{Υ N^{core}} Y_b` everywhere and `(E Y_b²)^{1/2} ≤ r_{b-9}^{Υδ₁/8}`. -/
theorem mom7_hit_chain_of_tree (hd : 3 ≤ d) {CS CT : ℝ} (hCS : 1 ≤ CS) :
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
      -- the realized record of Steps 5 and 6 on `E_b`
      (∀ ω, InRealizationSpace p.Lam (X ω) → X ω ∈ coreHitEvent p kit run (k + 5) z →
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
                mom7F p CS CT X rec ω) →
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
            ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) :=
  mom8_discharge (CT := CT) hd hCS fun _ hCσ => mom7_hit_chain (CT := CT) hd hCS hCσ

end IsotropicDrift.Moments8

end
