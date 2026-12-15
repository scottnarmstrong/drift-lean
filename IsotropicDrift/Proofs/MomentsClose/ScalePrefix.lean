/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Proofs.Moments1.CoreHitScales
import IsotropicDrift.Proofs.Moments1.ScaleSums
import IsotropicDrift.Proofs.Probability.ContactScales
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Foundations.Params.BaseRows

/-! # The scale inequalities of the last-hit argument under the construction prefix

For a large base exponent: `r_n^{.2τ} ≥ 500` and `r_n^{-2.25τ} < L_n^{-1/4}` (Section 14, `hbase`,
`hhat`); `√d ≤ r_n` (the separation of repair balls, Section 13); `Υ δ₁ ≥ 120` (Appendix A,
`h120`); and `2^{Υ+1} ≤ r_0^{Υδ₁/100}` (Section 14, `hR1`).
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The scale inequalities of Step 1 of the proof of `p.moments`, as a statement under the prefix. -/
theorem forConstructionsK_moment_scales (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ =>
      (∀ n : ℕ, 500 ≤ p.S.r n ^ (0.2 * p.K.tau p.α) ∧
        p.S.r n ^ (-(2.25 * p.K.tau p.α)) < p.S.bigL n ^ (-(1 / 4 : ℝ))) ∧
      (∀ n : ℕ, Real.sqrt d ≤ p.S.r n) ∧
      120 ≤ (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α ∧
      (2 : ℝ) ^ (p.K.upsilon p.α + 1) ≤
        p.S.r 0 ^ ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 100) := by
  refine forConstructionsK_of_hierarchyScales
    (Q := fun K α S => (∀ n : ℕ, 500 ≤ S.r n ^ (0.2 * K.tau α) ∧
        S.r n ^ (-(2.25 * K.tau α)) < S.bigL n ^ (-(1 / 4 : ℝ))) ∧
      (∀ n : ℕ, Real.sqrt d ≤ S.r n) ∧
      120 ≤ (K.upsilon α : ℝ) * K.delta1 α ∧
      (2 : ℝ) ^ (K.upsilon α + 1) ≤ S.r 0 ^ ((K.upsilon α : ℝ) * K.delta1 α / 100))
    (ForHierarchyScales.of_eventually_mBase _ ?_) _ (fun _ h => h)
  intro K α hα
  obtain ⟨M1, h1⟩ := eventually_core_hit_scales (K := K) hα
  obtain ⟨M2, h2⟩ := contact_scale_threshold K hd hα
  obtain ⟨M3, h3⟩ := ScaleParameters.eventually_upsilon_power K hd hα
  refine ⟨max M1 (max M2 M3), fun S hS => ⟨h1 S ((le_max_left _ _).trans hS), ?_,
    upsilon_delta1_ge_120 hd hα, ?_⟩⟩
  · exact (h2 S (((le_max_left _ _).trans (le_max_right _ _)).trans hS)).2.1
  · exact (h3 S (((le_max_right _ _).trans (le_max_right _ _)).trans hS) 0).2

end IsotropicDrift.Construction

end
