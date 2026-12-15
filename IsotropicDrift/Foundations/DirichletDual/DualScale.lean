/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Foundations.DirichletCore.StageScale
import IsotropicDrift.Foundations.DirichletCore.SmallRadius

/-!
# The scale relations of the duality step

The paper, Section 15 (e.end.scales), at the stage
`N = n(m)` of the cube of side `R = 3^m`.
-/

public section

open Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

variable {d : ℕ}

/-- Scale relations at the comparison stage of the cube of side `R = 3^m`:
`22 R^δ u_* < l`, `√d l < ρ_*`, `8 l ≤ R`, and `R^{δ/2} ((1+u_*)/l)^{1/2} ≤ (l/R)^{1/2}`. -/
theorem exists_dual_stage_scales (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hα : 1 < α) :
    ∃ b₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → b₀ ≤ p.S.mBase →
    ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy p.S (p.S.stage m) H →
      ∀ U : Set (Vec d),
      let R : ℝ := (3 : ℝ) ^ m
      let l := p.S.r (p.S.stage m)
      let rs := 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
      let u := uStar H U
      0 ≤ u ∧ 1 ≤ R ∧ 0 < l ∧ 8 * l ≤ R ∧ Real.sqrt d * l < rs ∧ 22 * R ^ (K.delta α) * u < l ∧
        R ^ (K.delta α / 2) * Real.sqrt ((1 + u) / l) ≤ Real.sqrt (l / R) := by
  obtain ⟨b₁, hb₁⟩ := exists_dirichlet_stage_exponents (K := K) hα
  obtain ⟨b₂, hb₂⟩ := exists_dirichlet_constitutive_scales hd hα
  refine ⟨max b₁ b₂, ?_⟩
  rintro ⟨K', E, α', S, η, Λ⟩ hK hA hb
  dsimp only at hK hA
  subst K' α'
  dsimp only at hb
  obtain ⟨R₁, hR₁⟩ := hb₁ S ((le_max_left _ _).trans hb)
  obtain ⟨R₂, hR₂⟩ := exists_dirichlet_cover_scales hd hα S
  refine ⟨max (max R₁ R₂) 1, ?_⟩
  intro m hm H hH U
  have h1 : R₁ ≤ (3 : ℝ) ^ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have h2 : R₂ ≤ (3 : ℝ) ^ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := (le_max_right _ _).trans hm
  obtain ⟨h9, -, hm1, hm2⟩ := hR₁ m h1
  obtain ⟨-, -, h8, hdl⟩ := hR₂ m h2
  have hc := hb₂ ⟨K, E, α, S, η, Λ⟩ rfl rfl ((le_max_right _ _).trans hb) m (S.stage m)
    (by omega) hm1 hm2 H hH U
  dsimp only at hc ⊢
  obtain ⟨hu0, huStar, hStar1, hSmall, hθ⟩ := hc
  have hR0 : 0 ≤ ((3 : ℝ) ^ m) ^ (K.delta α) := Real.rpow_nonneg (by positivity) _
  refine ⟨hu0, h3, by dsimp only [ScaleParameters.r]; positivity, h8, ?_, ?_, hθ⟩
  · have he : ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) = (3 : ℝ) ^ ((1 - K.tau α / 8) * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [he]
    exact hdl
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left huStar (by positivity)) hSmall

end IsotropicDrift.Foundations.DirichletDual
