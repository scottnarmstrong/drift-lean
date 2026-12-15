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
import IsotropicDrift.Foundations.DirichletCore.RadiusEnvelope
import IsotropicDrift.Foundations.MainDeduction.Stage
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The scale relations of the endgame

The paper, Section 15 (e.end.scales), at the stage
`N = n(m)` of the cube of side `R = 3^m`: the bundle used by every step of the proof of
`t.dirichlet`.
-/

public section

open Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- The scale relations at the comparison stage of the cube of side `R = 3^m`. -/
theorem exists_dirichlet_scale_bundle (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hα : 1 < α) :
    ∃ b₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → b₀ ≤ p.S.mBase →
    ∃ R₀ : ℝ, ∀ m : ℕ, R₀ ≤ (3 : ℝ) ^ m →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy p.S (p.S.stage m) H →
      ∀ U : Set (Vec d),
      let R : ℝ := (3 : ℝ) ^ m
      let l := p.S.r (p.S.stage m)
      let rs := 4 * Real.sqrt d * R ^ (1 - K.tau α / 8)
      0 ≤ uStar H U ∧ 1 ≤ R ∧ 0 < l ∧ l ≤ R ^ (1 - K.tau α / 4) ∧ 8 * l ≤ R ∧
        100 * l ≤ rs ∧ rs ≤ R ∧ Real.sqrt d * l < rs ∧ 22 * R ^ (K.delta α) * uStar H U < l ∧
        (∀ β ∈ H, 3.6 * (cRad d * β.radius) ≤ rs / 30) ∧
        (p.S.m (p.S.stage m) : ℝ) ≤ m ∧
        R ^ (K.delta α / 2) * Real.sqrt ((1 + uStar H U) / l) ≤ Real.sqrt (l / R) := by
  obtain ⟨b₁, hb₁⟩ := exists_dirichlet_stage_exponents (K := K) hα
  obtain ⟨b₂, hb₂⟩ := exists_dirichlet_constitutive_scales hd hα
  refine ⟨max b₁ b₂, ?_⟩
  rintro ⟨K', E, α', S, η, Λ⟩ hK hA hb
  dsimp only at hK hA
  subst K' α'
  dsimp only at hb
  obtain ⟨R₁, hR₁⟩ := hb₁ S ((le_max_left _ _).trans hb)
  obtain ⟨R₂, hR₂⟩ := exists_dirichlet_cover_scales hd hα S
  obtain ⟨R₃, hR₃⟩ := MainDeduction.stage_bounds S
  refine ⟨max (max (max R₁ R₂) R₃) 1, ?_⟩
  intro m hm H hH U
  have h1 : R₁ ≤ (3 : ℝ) ^ m :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
  have h2 : R₂ ≤ (3 : ℝ) ^ m :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
  have h3 : R₃ ≤ (3 : ℝ) ^ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have h4 : (1 : ℝ) ≤ (3 : ℝ) ^ m := (le_max_right _ _).trans hm
  obtain ⟨h9, hm0, hm1, hm2⟩ := hR₁ m h1
  obtain ⟨h100, hρR, h8, hdl⟩ := hR₂ m h2
  obtain ⟨-, -, -, hlup⟩ := hR₃ m h3
  have hN1 : 1 ≤ S.stage m := le_trans (by norm_num) h9
  have hc := hb₂ ⟨K, E, α, S, η, Λ⟩ rfl rfl ((le_max_right _ _).trans hb) m (S.stage m)
    hN1 hm1 hm2 H hH U
  have hrad := stage_expanded_radius_le (p := ⟨K, E, α, S, η, Λ⟩) hH hN1 U
  dsimp only at hc hrad ⊢
  obtain ⟨hu0, huStar, hStar1, hSmall, hθ⟩ := hc
  obtain ⟨-, hlab, -⟩ := hrad
  have hδ0 : 0 ≤ K.delta α := by rw [K.delta_eq]; have := K.tau_pos hα; positivity
  have hR0 : (1 : ℝ) ≤ ((3 : ℝ) ^ m) ^ (K.delta α) := Real.one_le_rpow h4 hδ0
  have hrs : 4 * Real.sqrt d * ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) =
      4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * (m : ℝ)) := by
    have he : ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) = (3 : ℝ) ^ ((1 - K.tau α / 8) * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [he]
  have hlup' : S.r (S.stage m) ≤ ((3 : ℝ) ^ m) ^ (1 - K.tau α / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    exact hlup
  have hS' : (S.m (S.stage m) : ℝ) ≤ m := by
    refine hm0.trans ?_
    have := K.tau_pos hα
    nlinarith only [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hlR : 0 < S.r (S.stage m) := by dsimp only [ScaleParameters.r]; positivity
  have h22 : 22 * (S.r (S.stage m - 1) ^ (-(2.25 * K.tau α)) * S.r (S.stage m)) <
      S.r (S.stage m) := by
    have := mul_le_mul_of_nonneg_right hR0 (by linarith only [hStar1] : (0 : ℝ) ≤
      22 * (S.r (S.stage m - 1) ^ (-(2.25 * K.tau α)) * S.r (S.stage m)))
    linarith only [this, hSmall]
  have hρ' : 100 * S.r (S.stage m) ≤ 4 * Real.sqrt d * ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) := by
    rw [hrs]; exact h100
  have hρR' : 4 * Real.sqrt d * ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) ≤ (3 : ℝ) ^ m := by
    rw [hrs]; exact hρR
  have hdl' : Real.sqrt d * S.r (S.stage m) <
      4 * Real.sqrt d * ((3 : ℝ) ^ m) ^ (1 - K.tau α / 8) := by
    rw [hrs]; exact hdl
  refine ⟨hu0, h4, hlR, hlup', h8, hρ', hρR', hdl',
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left huStar (by positivity)) hSmall, ?_, hS', hθ⟩
  intro β hβ
  have := hlab β hβ
  linarith only [this, h22, hρ', hlR]

end IsotropicDrift.Proofs.Dirichlet
