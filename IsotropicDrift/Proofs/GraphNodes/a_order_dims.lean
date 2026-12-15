/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.Constants
import IsotropicDrift.Construction.NonVacuity
import IsotropicDrift.Foundations.Params.Contrast
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# Graph node `A#order-dims`

Appendix A, the order of the dimensional constants and the contrast conditions.

First come the constants given by formulas in `d` (`C_rad = cRad d`, `C_attach = cAttach d`,
`C_0` of `p.clearing`, `η_ext` of `p.extension`; the last two precede everything below and enter
no inequality of this paragraph).  Then the thresholds `c_⋆, R_⋆, g_⋆, v_⋆` of
`s.perforated` (here arbitrary inputs), `c_2` of `l.rough`(ii), the bound on `γ_A` of
`t.contraction` and `C_1` of `s.contraction`.  One `R_⋆` meets every lower bound.  Then
`c_eff`, then `R_sep`, then `C_shell`, the constants `C_b, C_cap`, then the depth base `C_d`,
chosen after the constants of the estimates it absorbs (an arbitrary function `Cabs` of the
earlier constants), then `c_0`.  `Construction.EventuallyDim` is this sequential choice.

`graphNode_A_order_dims` states that the choice in this order satisfies the printed
inequalities, and `graphNode_A_order_dims_exists` that such constants exist.
-/

public section

open Filter Set
open scoped Topology

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `c_0 ≤ c_eff²/64 < c(d) = min{c_eff²/4, (32 C_1)⁻¹}`, and
`2 c_0^{1/2} ≤ c_eff/4 ≤ c_2/16`, once `c_eff ≤ min{c_⋆, c_2/4, (96 C_1)^{-1/2}}`. -/
theorem graphNode_contrast_chain (K : DimensionalConstants d) {cStar c₂ C₁ : ℝ} (h₁ : 0 < C₁)
    (he : K.cEff ≤ min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ)))) :
    K.c0 ≤ K.cEff ^ 2 / 64 ∧
      K.cEff ^ 2 / 64 < min (K.cEff ^ 2 / 4) ((32 * C₁)⁻¹) ∧
      2 * Real.sqrt K.c0 ≤ K.cEff / 4 ∧ K.cEff / 4 ≤ c₂ / 16 := by
  have hc := K.cEff_pos
  have hsq : 0 < K.cEff ^ 2 := pow_pos hc 2
  have h96 : 0 < 96 * C₁ := mul_pos (by norm_num) h₁
  have h3 := (he.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsq' : K.cEff ^ 2 ≤ (96 * C₁)⁻¹ := by
    have h := pow_le_pow_left₀ hc.le h3 2
    rwa [← Real.rpow_two ((96 * C₁) ^ (-1 / 2 : ℝ)), ← Real.rpow_mul h96.le,
      show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one] at h
  have hlt : (96 * C₁)⁻¹ < (32 * C₁)⁻¹ :=
    inv_strictAnti₀ (mul_pos (by norm_num) h₁) (by linarith only [h₁])
  have hb := K.contrast_threshold_bounds h₁ he
  refine ⟨K.c0_le_cEff, lt_min (by linarith only [hsq]) ?_, hb.2.1, hb.2.2⟩
  have h64 : K.cEff ^ 2 / 64 ≤ K.cEff ^ 2 := div_le_self hsq.le (by norm_num)
  exact (h64.trans hsq').trans_lt hlt

/-- **`A#order-dims`** (Appendix A).  Given the thresholds `c_⋆, R_⋆, g_⋆, v_⋆`,
`c_2`, `C_1` and the bound `γ̄` on the contraction exponent, there is an `R_⋆' ≥ R_⋆` meeting the
lower bounds of `s.perforated`, such that every sufficiently small or large choice of the
remaining dimensional constants, made in order, satisfies the printed inequalities. -/
theorem graphNode_A_order_dims (d : ℕ) {cStar c₂ C₁ γbar : ℝ} (hStar : 0 < cStar)
    (h₂ : 0 < c₂) (h₁ : 0 < C₁) (hγ : 0 < γbar) (RStar : ℝ)
    (Cabs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    ∃ RStar' : ℝ, RStar ≤ RStar' ∧ 10 ^ 12 * ((d : ℝ) + 1) ^ 4 ≤ RStar' ∧
      6 * cRad d * cAttach d + 2 ≤ RStar' ∧
      EventuallyDim d fun K E =>
        K.gammaA ≤ γbar ∧
        K.cEff ≤ min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ))) ∧
        RStar' ≤ K.rSep / (2 * cRad d * cAttach d) - 1 ∧
        10 ^ 9 * Real.sqrt d * cRad d * cAttach d ≤ K.rSep ∧
        Cabs K.gammaA K.cEff K.rSep K.cShell E.cDrift E.cCap ≤ E.cDepth ∧
        K.c0 ≤ K.cEff ^ 2 / 64 ∧
        K.cEff ^ 2 / 64 < min (K.cEff ^ 2 / 4) ((32 * C₁)⁻¹) ∧
        2 * Real.sqrt K.c0 ≤ K.cEff / 4 ∧ K.cEff / 4 ≤ c₂ / 16 := by
  obtain ⟨R', hR, h12, h6⟩ := DimensionalConstants.exists_separation_threshold d RStar
  refine ⟨R', hR, h12, h6, ?_⟩
  have hD : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos two_pos (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hbar : 0 < min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ))) :=
    lt_min hStar (lt_min (by positivity)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) h₁) _))
  unfold EventuallyDim
  have hγev : ∀ᶠ γA in 𝓝[>] (0 : ℝ), γA ∈ Ioc 0 γbar := Ioc_mem_nhdsGT hγ
  refine hγev.mono fun γA hγA => ?_
  have hcev : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      c ∈ Ioc 0 (min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ)))) := Ioc_mem_nhdsGT hbar
  refine hcev.mono fun cEff hcEff => ?_
  filter_upwards [eventually_ge_atTop ((R' + 1) * (2 * cRad d * cAttach d)),
    eventually_ge_atTop (10 ^ 9 * Real.sqrt d * cRad d * cAttach d)] with rSep hr1 hr2
  refine Eventually.of_forall fun cShell => Eventually.of_forall fun cB =>
    Eventually.of_forall fun cCap => ?_
  filter_upwards [eventually_ge_atTop (Cabs γA cEff rSep cShell cB cCap)] with cDep hdep
  refine Eventually.of_forall fun _ => ?_
  intro K hKγ hKc hKr hKs _ E hEb hEc hEd
  have he : K.cEff ≤ min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ))) :=
    hKc.trans_le hcEff.2
  refine ⟨hKγ.trans_le hγA.2, he, ?_, hr2.trans_eq hKr.symm, ?_,
    graphNode_contrast_chain K h₁ he⟩
  · rw [hKr, le_sub_iff_add_le, le_div_iff₀ hD]
    exact hr1
  · rw [hKγ, hKc, hKr, hKs, hEb, hEc, hEd]
    exact hdep

/-- Dimensional constants satisfying the inequalities of `A#order-dims` exist. -/
theorem graphNode_A_order_dims_exists (d : ℕ) {cStar c₂ C₁ γbar : ℝ} (hStar : 0 < cStar)
    (h₂ : 0 < c₂) (h₁ : 0 < C₁) (hγ : 0 < γbar) (RStar : ℝ)
    (Cabs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    ∃ RStar' : ℝ, RStar ≤ RStar' ∧ 10 ^ 12 * ((d : ℝ) + 1) ^ 4 ≤ RStar' ∧
      6 * cRad d * cAttach d + 2 ≤ RStar' ∧
      ∃ (K : DimensionalConstants d) (E : ExtraConstants d),
        K.gammaA ≤ γbar ∧
        K.cEff ≤ min cStar (min (c₂ / 4) ((96 * C₁) ^ (-1 / 2 : ℝ))) ∧
        RStar' ≤ K.rSep / (2 * cRad d * cAttach d) - 1 ∧
        10 ^ 9 * Real.sqrt d * cRad d * cAttach d ≤ K.rSep ∧
        Cabs K.gammaA K.cEff K.rSep K.cShell E.cDrift E.cCap ≤ E.cDepth ∧
        K.c0 ≤ K.cEff ^ 2 / 64 ∧
        K.cEff ^ 2 / 64 < min (K.cEff ^ 2 / 4) ((32 * C₁)⁻¹) ∧
        2 * Real.sqrt K.c0 ≤ K.cEff / 4 ∧ K.cEff / 4 ≤ c₂ / 16 := by
  obtain ⟨R', hR, h12, h6, h⟩ :=
    graphNode_A_order_dims d hStar h₂ h₁ hγ RStar Cabs
  exact ⟨R', hR, h12, h6, h.exists⟩

end IsotropicDrift.GraphNodes

end
