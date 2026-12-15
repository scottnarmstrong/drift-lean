/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Chain
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.GoodEvent

/-!
# `mom7_hit_chain` along the dates of the last-hit decomposition (Section 14)

`mom_top_chain` composes `mom7_hit_chain` (at `k = b - 5 ≥ 4`) into the form of `hchain` of
`last_hit_density_moment_of_drafts`: for a run to date `n + 1` with the induction hypotheses up to
`n`, and every `b` with `9 ≤ b ≤ n + 1`, a measurable `Y_b` with the pointwise domination
`1_{E_b} M_b^Υ ≤ 2^Υ H₀^{Υ N^{core}} Y_b` and `(E Y_b²)^{1/2} ≤ r_{b-9}^{Υδ₁/8}`.

Since `b ≥ 9` forces `k = b - 5 ≥ 4`, no separate case `k < 4` occurs: the dates `j ≤ 8` carry
`Z_j = 1`, `E_j = ∅` and are handled by the last-hit decomposition itself.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.MomentsTop

open IsotropicDrift.Construction IsotropicDrift.Moments7

variable {d : ℕ}

/-- The Γ₁ bounds and the realized record (Steps 5–6) of `mom7_hit_chain`, for every date
`b = k + 5` with `9 ≤ b ≤ n + 1`, give `hchain` of `last_hit_density_moment_of_drafts`. -/
theorem mom_top_chain (hd : 3 ≤ d) {CS CT : ℝ} (hCS : 1 ≤ CS)
    (hΓ : ∃ Cσ : ℝ, 0 < Cσ ∧
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
              (mom7Sigma p.S Cσ p.η (k + 1)))))
    (hrec : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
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
                mom7F p CS CT X rec ω) :
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ z, ∀ b ∈ Finset.Icc 9 (n + 1), ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
        (∀ᵐ ω ∂P, (X ⁻¹' coreHitEvent p kit run b z).indicator
            (fun ω => Moments1.sup_osc (closure (cube (latticePoint z) 1))
              (fun x => (run.state b (X ω)).fields.rho x) ^ (p.K.upsilon p.α : ℝ)) ω ≤
          (2 : ℝ≥0∞) ^ (p.K.upsilon p.α : ℝ) * ENNReal.ofReal ((2 * p.K.cShell) ^
            ((p.K.upsilon p.α : ℝ) * (contactCores p kit run b z (X ω) : ℝ))) * Y ω) ∧
        (∫⁻ ω, Y ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (p.S.r (b - 9) ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) := by
  obtain ⟨Cσ, hCσ, hΓ⟩ := hΓ
  have h := (hΓ.and hrec).and (mom7_hit_chain (CT := CT) hd hCS hCσ)
  refine h.mono ?_
  intro p kit Ω _ P X ⟨⟨hΓ, hrec⟩, hhit⟩ run n hrun hI z b hb
  obtain ⟨hb9, hbn⟩ := Finset.mem_Icc.mp hb
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 5 := ⟨b - 5, by omega⟩
  have hk : 4 ≤ k := by omega
  have hrun' := hrun.restrict (show k ≤ n + 1 by omega)
  have hI' : ∀ i ≤ k, InductionHypothesis p kit P X run i := fun i hi => hI i (by omega)
  obtain ⟨Y, hY, hdom, hY2⟩ := hhit run k hk hrun' hI' z (hΓ run k hk hrun' hI' z)
    (hrec run k hk hrun' hI' z)
  exact ⟨Y, hY, Filter.Eventually.of_forall hdom, hY2⟩

end IsotropicDrift.MomentsTop

end
