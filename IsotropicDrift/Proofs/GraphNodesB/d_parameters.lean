/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.s_perforated_constants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Proofs.GraphNodes.a_order_dims
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Contrast
import IsotropicDrift.Construction.NonVacuity
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# Graph nodes `A#order-dims`, `d.parameters`, `d.contrast` and `ind#eta0-range`

* Appendix A (`graphNodeB_A_order_dims`): the constants of Section 8 come first,
  with one `R_⋆ ≥ 10^{12}(d+1)^4`, `R_⋆ ≥ 6 C_rad C_attach + 2`; then `R_sep` and
  `c_eff ≤ min{c_⋆, c₂/4, (96 C₁)^{-1/2}}`; then `c₀ ≤ c_eff²/64 < c(d)`; the depth base `C_d`
  after the constants of the estimates it absorbs.  The thresholds `c₂` of `l.rough`(ii), `C₁`
  of the contraction section, the bound on `γ_A` and the constants absorbed by `C_d` are
  arbitrary inputs, quantified before the constants chosen after them.  `C_rad`, `C_attach`,
  `C₀` (`cZero`) and `η_ext` (`etaExt`) are formulas in `d`.
* Appendix A (`graphNodeB_d_parameters`): the whole order of choice, ending with the
  base exponent `m₋₂` and then `η₀`, and `Λ ≤ 1 + c₀`; the tuple exists
  (`graphNodeB_d_parameters_exists`).  The rescaling to `λ = 1`, which does not change `η`, is
  `MainDeduction.environment_normalized`.
* Section 10 (`graphNodeB_d_contrast`): `c_eff ≤ (96 C₁)^{-1/2}` can be required, and
  `c₀ < c(d) := min{c_eff²/4, (32 C₁)⁻¹}`.
* Section 3 (`graphNodeB_ind_eta0_range`): `η₀ ∈ (0, c₀]` is chosen last.
-/

public section

open Filter Set PDE
open scoped Topology

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

/-- **`A#order-dims`** (Appendix A).  There are constants `κ` of Section 8, depending
on `d` only, with `R_⋆ ≥ 10^{12}(d+1)^4` and `R_⋆ ≥ 6 C_rad C_attach + 2`, and an operator kit
for them, such that: after the thresholds `c₂, C₁` and the bound `γ̄` on the contraction
exponent, for the dimensional constants chosen in order,
`R_sep / (2 C_rad C_attach) - 1 ≥ R_⋆`, `R_sep ≥ 10^9 √d C_rad C_attach`,
`c_eff ≤ min{c_⋆, c₂/4, (96 C₁)^{-1/2}}`, `C_d` exceeds any function `Cabs` of the earlier
constants, and `c₀ ≤ c_eff²/64 < min{c_eff²/4, (32 C₁)⁻¹}`, `2 c₀^{1/2} ≤ c_eff/4 ≤ c₂/16`. -/
theorem graphNodeB_A_order_dims (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (kit : Kit d),
      (∀ p : ConstructionParams d, KitSpec κ p kit) ∧
        PoincareSpec κ ∧ HarmonicSpec κ ∧ GradientSpec κ ∧
        10 ^ 12 * ((d : ℝ) + 1) ^ 4 ≤ κ.RStar ∧ 6 * cRad d * cAttach d + 2 ≤ κ.RStar ∧
        ∀ (c₂ C₁ γbar : ℝ), 0 < c₂ → 0 < C₁ → 0 < γbar →
        ∀ Cabs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
          EventuallyDim d fun K E =>
            K.gammaA ≤ γbar ∧
              K.cEff ≤ min κ.cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ))) ∧
              κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 ∧
              10 ^ 9 * Real.sqrt d * cRad d * cAttach d ≤ K.rSep ∧
              Cabs K.gammaA K.cEff K.rSep K.cShell E.cDrift E.cCap ≤ E.cDepth ∧
              K.c0 ≤ K.cEff ^ 2 / 64 ∧
              K.cEff ^ 2 / 64 < min (K.cEff ^ 2 / 4) ((32 * C₁)⁻¹) ∧
              2 * Real.sqrt K.c0 ≤ K.cEff / 4 ∧ K.cEff / 4 ≤ c₂ / 16 := by
  obtain ⟨κ, kit, hkit, hP, hH, hG, h12, h6, -⟩ := graphNodeB_s_perforated_constants hd
  refine ⟨κ, kit, hkit, hP, hH, hG, h12, h6, fun c₂ C₁ γbar h2 h1 hγ Cabs => ?_⟩
  obtain ⟨R', hR, -, -, h⟩ :=
    GraphNodes.graphNode_A_order_dims d κ.cStar_pos h2 h1 hγ κ.RStar Cabs
  refine eventuallyDim_mono (fun K E hK => ?_) h
  obtain ⟨k1, k2, k3, k4⟩ := hK
  exact ⟨k1, k2, hR.trans k3, k4⟩

/-- **`d.contrast`** (Section 10).  With the constant `C₁(d)` of the contraction
section, `c_eff ≤ (96 C₁)^{-1/2}` holds for all dimensional constants chosen in order, and then
`c₀ ≤ c_eff²/64 < c(d) = min{c_eff²/4, (32 C₁)⁻¹}`. -/
theorem graphNodeB_d_contrast (d : ℕ) {C₁ : ℝ} (h₁ : 0 < C₁) :
    EventuallyDim d fun K _ =>
      K.cEff ≤ (96 * C₁) ^ (-1 / 2 : ℝ) ∧ K.c0 ≤ K.cEff ^ 2 / 64 ∧
        K.cEff ^ 2 / 64 < min (K.cEff ^ 2 / 4) ((32 * C₁)⁻¹) := by
  refine eventuallyDim_mono (fun K _ hK => ?_)
    (GraphNodes.graphNode_A_order_dims d (cStar := 1) (c₂ := 1) (γbar := 1) one_pos one_pos h₁
      one_pos 0 (fun _ _ _ _ _ _ => 0)).choose_spec.2.2.2
  obtain ⟨-, h2, -, -, -, h6, h7, -⟩ := hK
  exact ⟨h2.trans ((min_le_right _ _).trans (min_le_right _ _)), h6, h7⟩

/-- **`ind#eta0-range`** (Section 3).  `c₀`, which belongs to the dimensional
constants and so does not depend on `α`, satisfies `c₀ ∈ (0, 10^{-10}]` and `c₀ ≤ c_eff²/64`;
the threshold `η₀` is chosen last: every sufficiently small `η > 0` lies in `(0, c₀]`, and then
`Λ ≤ 1 + η` gives `Λ ≤ 1 + c₀`. -/
theorem graphNodeB_ind_eta0_range (K : DimensionalConstants d) :
    (0 < K.c0 ∧ K.c0 ≤ 1 / 10 ^ 10 ∧ K.c0 ≤ K.cEff ^ 2 / 64) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ K.c0 ∧
        ∀ Lam : ℝ, Lam ≤ 1 + η → Lam ≤ 1 + K.c0 := by
  refine ⟨⟨K.c0_pos, K.c0_le, K.c0_le_cEff⟩, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT K.c0_pos] with η hη
  exact ⟨hη.1, hη.2, fun Lam h => h.trans (add_le_add_right hη.2 1)⟩

/-- **`d.parameters`** (Appendix A): the order of choice.  The constants `κ` of
Section 8 (`c_⋆, R_⋆, g_⋆, v_⋆`) are fixed first; after `c₂`, `C₁` and the bound `γ̄` on the
contraction exponent, the dimensional constants in order satisfy `γ_A ≤ 1/32`,
`c_eff ∈ (0, 1/16]`, `c_eff ≤ c_⋆`, `4 c_eff ≤ c₂`, `c_eff ≤ (96 C₁)^{-1/2}`,
`R_sep / (2 C_rad C_attach) - 1 ≥ R_⋆`, `C_shell ≥ 2`, `c₀ ∈ (0, 10^{-10}]`, `c₀ ≤ c_eff²/64`;
then for every `α ∈ (1, d/2]` the base exponent `m₋₂` is chosen with `r₋₂^{τ/2} ≥ 60`,
`g ≤ g_⋆`, `∑_{k≥9} r_{k-9}^{-dτ/8} ≤ v_⋆` and the further lower bound of Sections 7–8; the
threshold `η₀ ≤ c₀` is chosen last, and `Λ ≤ 1 + η` gives `Λ ≤ 1 + c₀`. -/
theorem graphNodeB_d_parameters (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (kit : Kit d),
      (∀ p : ConstructionParams d, KitSpec κ p kit) ∧
      10 ^ 12 * ((d : ℝ) + 1) ^ 4 ≤ κ.RStar ∧ 6 * cRad d * cAttach d + 2 ≤ κ.RStar ∧
      ∀ (c₂ C₁ γbar : ℝ), 0 < c₂ → 0 < C₁ → 0 < γbar →
        EventuallyDim d fun K E =>
          (K.gammaA ≤ γbar ∧ K.gammaA ≤ 1 / 32) ∧
          (0 < K.cEff ∧ K.cEff ≤ 1 / 16 ∧ K.cEff ≤ κ.cStar ∧ 4 * K.cEff ≤ c₂ ∧
            K.cEff ≤ (96 * C₁) ^ (-1 / 2 : ℝ)) ∧
          κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1 ∧
          2 ≤ K.cShell ∧
          (0 < K.c0 ∧ K.c0 ≤ 1 / 10 ^ 10 ∧ K.c0 ≤ K.cEff ^ 2 / 64) ∧
          ∀ α : ℝ, 1 < α → α ≤ d / 2 →
            EventuallyScales (K := K) (α := α) fun S η =>
              60 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2) ∧
              gHole S ≤ κ.gStar ∧
              ((Summable fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) ∧
                (∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ κ.vStar) ∧
              κ.mThr K α ≤ S.mBase ∧
              (0 < η ∧ η ≤ K.c0) ∧
              ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
                Lam ≤ 1 + K.c0 ∧ κ.Standing ⟨K, E, α, S, η, Lam⟩ := by
  obtain ⟨κ, kit, hkit, -, -, -, h12, h6, hstand⟩ := graphNodeB_s_perforated_constants hd
  refine ⟨κ, kit, hkit, h12, h6, fun c₂ C₁ γbar h2 h1 hγ => ?_⟩
  have h60 : ForHierarchyScales d fun K α S =>
      60 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α / 2) := by
    refine ForHierarchyScales.of_eventually_mBase _ fun K α hα => ?_
    obtain ⟨mbar, H⟩ := ScaleParameters.eventually_sixty_le_bigL K hα
    exact ⟨mbar, fun S hS => (H S hS 0).1⟩
  obtain ⟨R', hR, -, -, hcontrast⟩ := GraphNodes.graphNode_A_order_dims d κ.cStar_pos h2 h1
    hγ κ.RStar (fun _ _ _ _ _ _ => 0)
  unfold ForHierarchyScales at h60 hstand
  refine eventuallyDim_mono (fun K E hK => ?_)
    (eventuallyDim_and hcontrast (eventuallyDim_and h60 hstand))
  obtain ⟨⟨k1, k2, k3, -⟩, k60, kst⟩ := hK
  have h4 : 4 * K.cEff ≤ c₂ := by
    have h := k2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  refine ⟨⟨k1, K.gammaA_le⟩, ⟨K.cEff_pos, K.cEff_le, k2.trans (min_le_left _ _), h4,
    k2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩, hR.trans k3, K.two_le_cShell,
    ⟨K.c0_pos, K.c0_le, K.c0_le_cEff⟩, fun α hα hαd => ?_⟩
  have e60 := k60 α hα hαd
  have est := kst α hα hαd
  unfold EventuallyScales at e60 est ⊢
  filter_upwards [e60, est] with m m60 mst
  filter_upwards [m60, mst, Ioc_mem_nhdsGT K.c0_pos] with η η60 ηst hη S hS
  have hst := ηst S hS E η 1
  refine ⟨η60 S hS, hst.2.2.2.1, ⟨hst.2.2.2.2.1, hst.2.2.2.2.2.1⟩, hst.2.2.2.2.2.2,
    ⟨hη.1, hη.2⟩, fun Lam _ hLam => ⟨hLam.trans (add_le_add_right hη.2 1),
      ηst S hS E η Lam⟩⟩

/-- The tuple of `d.parameters` exists: dimensional constants, then for every `α ∈ (1, d/2]`
scales and a positive `η`, satisfying any property stated in the order of choice. -/
theorem graphNodeB_d_parameters_exists {Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    {Φ : (K : DimensionalConstants d) → ExtraConstants d → (α : ℝ) → ScaleParameters K α →
      ℝ → Prop}
    (h : EventuallyDim d fun K E => Ψ K E ∧ ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun S η => Φ K E α S η) :
    ∃ (K : DimensionalConstants d) (E : ExtraConstants d), Ψ K E ∧
      ∀ α : ℝ, 1 < α → α ≤ d / 2 →
        ∃ (S : ScaleParameters K α) (η : ℝ), 0 < η ∧ Φ K E α S η := by
  obtain ⟨K, E, hΨ, hΦ⟩ := h.exists
  exact ⟨K, E, hΨ, fun α hα hαd => (hΦ α hα hαd).exists hα⟩

end IsotropicDrift.GraphNodesB

end
